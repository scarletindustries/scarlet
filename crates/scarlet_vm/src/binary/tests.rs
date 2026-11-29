use super::*;

mod appends;

/// `bits`, each a byte, as a binary has them.
fn packed(bits: &[u8]) -> Vec<u8> {
    let byte = |b: &[u8]| b.iter().zip((0..8).rev()).fold(0, |n, (b, k)| n | b << k);
    bits.chunks(8).map(byte).collect()
}

fn owner(heap: &mut Heap, bytes: &[u8], len: u64) -> Bits {
    let cell = make(heap, bytes, len).expect("room");
    bits(heap, Value::cell(cell)).expect("a binary")
}

fn equal(heap: &Heap, a: Bits, b: Bits) -> bool {
    a.len == b.len && opened(heap, a).same(opened(heap, b))
}

/// The `width` bits of `b` from bit `at`, as an Int.
fn uint(heap: &Heap, b: Bits, at: u64, width: u64) -> BigInt {
    match read_uint(opened(heap, b), at, width) {
        Uint::Word(n) => n.into(),
        Uint::Big(n) => n,
    }
}

fn whole_bytes(heap: &Heap, b: Bits) -> Vec<u8> {
    opened(heap, b).whole().bytes().into_owned()
}

fn starts_with(heap: &Heap, b: Bits, at: u64, prefix: Bits) -> bool {
    has_at(opened(heap, b), at, opened(heap, prefix))
}

fn utf8(heap: &Heap, b: Bits, at: u64) -> Option<(u32, u64)> {
    read_utf8(opened(heap, b), at)
}

#[test]
fn a_binary_shows_its_bytes_and_a_partial_last_one() {
    let mut heap = Heap::default();
    let b = owner(&mut heap, &[1, 2, 3], 24);
    assert_eq!(text(&heap, b), "<<1, 2, 3>>");
    let b = owner(&mut heap, &[0xFF, 0b1011_1111], 11);
    assert_eq!(text(&heap, b), "<<255, 5:size(3)>>");
    let b = owner(&mut heap, &[], 0);
    assert_eq!(text(&heap, b), "<<>>");
}

#[test]
fn from_int_writes_the_low_bits_most_significant_first() {
    assert_eq!(from_int(&1.into(), 4), vec![0b0001_0000]);
    assert_eq!(from_int(&65.into(), 8), vec![65]);
    assert_eq!(from_int(&0x1234.into(), 16), vec![0x12, 0x34]);
    assert_eq!(from_int(&0x1FF.into(), 8), vec![0xFF]);
    assert_eq!(from_int(&(-1).into(), 12), vec![0xFF, 0xF0]);
    assert_eq!(from_int(&7.into(), 0), Vec::<u8>::new());
    let big: BigInt = BigInt::from(1) << 100;
    let wide = from_int(&big, 104);
    assert_eq!(wide.len(), 13);
    assert_eq!(wide[0], 0x10);
}

/// A slice of a slice reads the right bits of the owner, at any offset.
#[test]
fn slices_read_through_to_the_owner() {
    let mut heap = Heap::default();
    let b = owner(&mut heap, &[0b1010_1100, 0b0011_0101, 0xFF], 24);
    let s1 = slice(&mut heap, b, 3, 17).expect("room");
    let s1 = bits(&heap, Value::cell(s1)).expect("a slice");
    let s2 = slice(&mut heap, s1, 2, 9).expect("room");
    let s2 = bits(&heap, Value::cell(s2)).expect("a slice");
    // Bits 5..14 of the owner: 1 0 0 0 0 1 1 0 1.
    assert_eq!(bytes(&heap, s2), vec![0b1000_0110, 0b1000_0000]);
    assert_eq!(uint(&heap, s2, 0, 9), BigInt::from(0b1_0000_1101));
    assert_eq!(uint(&heap, s2, 5, 4), BigInt::from(0b1101));
    let want = owner(&mut heap, &[0b1000_0110, 0b1000_0000], 9);
    assert!(equal(&heap, s2, want));
}

/// Two runs of bits are equal wherever each starts, and are not when one bit differs,
/// whichever it is and whatever is round them.
#[test]
fn the_same_bits_are_equal_from_any_bit_on() {
    const LENS: [u64; 14] = [0, 1, 7, 8, 9, 63, 64, 65, 100, 127, 128, 129, 192, 200];
    let noise: Vec<u8> = (0..25u32).map(|i| (i * 89 + 61) as u8).collect();
    let mut heap = Heap::default();
    let run = owner(&mut heap, &noise, 200);
    // The run behind `at` bits and in front of some more, which are the noise turned over.
    let around: Vec<u8> = noise.iter().map(|b| !b).collect();
    let around = owner(&mut heap, &around, 200);
    let places = [0, 1, 5, 8, 31, 63, 64, 65, 72, 128, 133];
    for len in LENS {
        let part = Bits { len, ..run };
        let copies = places.map(|at| {
            let before = Bits { len: at, ..around };
            // Not the same bits behind each, so that none is read as one of the run's.
            let after = Bits {
                at,
                len: 60,
                ..around
            };
            let all = join(&mut heap, &[before, part, after]).expect("room");
            let all = bits(&heap, Value::cell(all)).expect("a binary");
            Bits { at, len, ..all }
        });
        let want = bytes(&heap, part).into_owned();
        for a in copies {
            assert_eq!(bytes(&heap, a), want);
            let words: Vec<u64> = opened(&heap, a).words().collect();
            assert_eq!(words.len() as u64, len.div_ceil(64));
            let mut padded = want.clone();
            padded.resize(words.len() * 8, 0);
            let words: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            assert_eq!(words, padded);
            for b in copies {
                assert!(equal(&heap, a, b), "{len} bits from {} and {}", a.at, b.at);
            }
        }
        for flip in 0..len {
            let mut other = want.clone();
            other[to_usize(flip / 8)] ^= 0x80 >> (flip % 8);
            let other = owner(&mut heap, &other, len);
            let before = Bits { len: 69, ..around };
            let moved = join(&mut heap, &[before, other, around]).expect("room");
            let moved = bits(&heap, Value::cell(moved)).expect("a binary");
            assert!(starts_with(&heap, moved, 69, other));
            assert!(!starts_with(&heap, moved, 69, part), "bit {flip} of {len}");
            let moved = Bits {
                at: 69,
                len,
                ..moved
            };
            assert_eq!(bytes(&heap, moved), bytes(&heap, other));
            for a in copies {
                assert!(!equal(&heap, a, other), "bit {flip} of {len} from {}", a.at);
                assert!(!equal(&heap, moved, a), "bit {flip} of {len} from {}", a.at);
            }
        }
    }
}

/// Whole words of a slice that starts on none of its owner's are read as its bytes are.
#[test]
fn a_word_is_read_from_any_bit_on() {
    let noise: Vec<u8> = (0..40u32).map(|i| (i * 167 + 89) as u8).collect();
    let mut heap = Heap::default();
    let b = owner(&mut heap, &noise, 320);
    for at in 0..130 {
        let part = Bits {
            at,
            len: 320 - at,
            ..b
        };
        let bytes = bytes(&heap, part);
        for k in 0..6 {
            let want = bytes
                .get(k * 8..k * 8 + 8)
                .filter(|_| (k as u64 + 1) * 64 <= part.len);
            let want = want.map(|w| u64::from_le_bytes(w.try_into().expect("eight")));
            assert_eq!(word(&heap, part, k as u64), want, "word {k} from {at}");
        }
    }
}

#[test]
fn join_packs_at_any_bit() {
    let mut heap = Heap::default();
    let a = owner(&mut heap, &[0b1010_0000], 3);
    let b = owner(&mut heap, &[0xFF, 0b1000_0000], 9);
    let j = join(&mut heap, &[a, b, a]).expect("room");
    let j = bits(&heap, Value::cell(j)).expect("a binary");
    assert_eq!(j.len, 15);
    // 101, then nine 1s, then 101.
    assert_eq!(bytes(&heap, j), vec![0b1011_1111, 0b1111_1010]);
}

#[test]
fn utf8_reads_one_code_point_or_none() {
    let mut heap = Heap::default();
    let b = owner(&mut heap, "é!".as_bytes(), 24);
    assert_eq!(utf8(&heap, b, 0), Some(('é' as u32, 16)));
    assert_eq!(utf8(&heap, b, 16), Some(('!' as u32, 8)));
    assert_eq!(utf8(&heap, b, 8), None);
    assert_eq!(utf8(&heap, b, 24), None);
}

/// Binaries of every shape, as a cell and as a literal, in one heap.
fn both_ways() -> (Heap, Vec<[Value; 2]>) {
    const LONG: &[u8] = &[0xC3; 3000];
    const SOME: &[u8] = b"\x00\xff\xa5\xc3\xa9 GET /\xe6\xbc\xa2\xf0\x9f\x98\x80";
    let shapes: Vec<(&[u8], u64)> = [0, 1, 7, 8, 9, 63, 64, 65, 66, 127, 128, 130]
        .into_iter()
        .map(|len| (SOME, len))
        .chain([(LONG, 24_000), (LONG, 23_997), (&[0x10], 4), (&[0x10], 8)])
        .collect();
    let mut freezing = crate::frozen::Freezing::default();
    let lits: Vec<_> = shapes
        .iter()
        .map(|(b, len)| freezing.binary(b, *len).expect("room"))
        .collect();
    let mut heap = Heap::with_literals(freezing.finish());
    let cells = shapes.iter().map(|(b, len)| make(&mut heap, b, *len));
    let cells: Vec<Cell> = cells.map(|c| c.expect("room")).collect();
    let pairs = cells.into_iter().zip(lits);
    (
        heap,
        pairs
            .map(|(c, l)| [Value::cell(c), Value::frozen(l)])
            .collect(),
    )
}

/// Every reader gives the same of a literal as of a cell with its bits, and of a slice of
/// each from any bit on.
#[test]
fn a_literal_reads_as_a_cell_does() {
    let (mut heap, all) = both_ways();
    for values in all {
        let [cell, lit] = values.map(|v| bits(&heap, v).expect("a binary"));
        for from in [0, 1, 3, 8, 13, 64, 67]
            .into_iter()
            .filter(|f| *f <= cell.len)
        {
            let left = cell.len - from;
            for len in [left, left / 2, left & !7]
                .into_iter()
                .take(if from > 8 { 1 } else { 3 })
            {
                let cut = [cell, lit].map(|b| slice(&mut heap, b, from, len).expect("room"));
                let [a, b] = cut.map(|c| bits(&heap, Value::cell(c)).expect("a slice"));
                same(&mut heap, a, b, [Value::cell(cut[0]), Value::cell(cut[1])]);
                for c in cut {
                    heap.release(c).expect("live");
                }
            }
        }
        same(&mut heap, cell, lit, values);
    }
    // Whatever was cut or joined is gone, and nothing holds what it was of.
    assert_eq!(heap.live(), 16);
}

/// Everything that reads a binary gives the same of `a` as of `b`, which `values` are.
fn same(heap: &mut Heap, a: Bits, b: Bits, values: [Value; 2]) {
    assert_eq!(a.len, b.len);
    let whole = a.len / 8;
    assert!(equal(heap, a, b) && equal(heap, b, a));
    assert_eq!(bytes(heap, a), bytes(heap, b));
    assert_eq!(whole_bytes(heap, a), whole_bytes(heap, b));
    assert_eq!(text(heap, a), text(heap, b));
    let opened = values.map(|v| open(heap, v).expect("a binary"));
    for i in (0..whole.min(40)).chain([whole.wrapping_sub(1), whole, whole + 1]) {
        let [x, y] = opened.map(|o| o.whole_byte(i));
        assert_eq!(x, y, "{i}");
        assert_eq!(x.is_some(), i < whole, "{i}");
    }
    for k in 0..=whole / 8 {
        assert_eq!(word(heap, a, k), word(heap, b, k));
        assert_eq!(word(heap, a, k).is_some(), (k + 1) * 64 <= a.len);
    }
    for from in [0, 1, whole / 2, whole] {
        for n in [0, 1, whole / 2, whole, whole + 1] {
            let [x, y] = [a, b].map(|x| byte_range(heap, x, from, n));
            assert_eq!(x, y);
            assert_eq!(bytes_from(heap, a, from, n), bytes_from(heap, b, from, n));
        }
    }
    for at in [0, 1, 8, 24, 72, a.len] {
        assert_eq!(utf8(heap, a, at), utf8(heap, b, at));
        for width in [0, 1, 8, 50, 51, 64, 65, 70] {
            if at + width <= a.len {
                assert_eq!(uint(heap, a, at, width), uint(heap, b, at, width));
            }
        }
    }
    assert!(starts_with(heap, a, 0, b) && starts_with(heap, b, 0, a));
    assert!(!starts_with(heap, b, 1, a) || a.len == 0);
    let joined = [[a, b, a], [b, a, b]].map(|parts| join(heap, &parts).expect("room"));
    let [x, y] = joined.map(|c| bits(heap, Value::cell(c)).expect("a binary"));
    assert!(equal(heap, x, y));
    for c in joined {
        heap.release(c).expect("live");
    }
}

/// A slice of a literal holds nothing, so making one counts nothing and freeing one gives
/// nothing up, and a slice of that is a slice of the literal.
#[test]
fn a_slice_of_a_literal_holds_no_cell() {
    let mut freezing = crate::frozen::Freezing::default();
    let lit = freezing.binary(&[1, 2, 3, 4], 32).expect("room");
    let mut heap = Heap::with_literals(freezing.finish());
    let whole = bits(&heap, Value::frozen(lit)).expect("a binary");
    let first = slice(&mut heap, whole, 4, 24).expect("room");
    assert_eq!(heap.made(), 1);
    let part = bits(&heap, Value::cell(first)).expect("a slice");
    let second = slice(&mut heap, part, 4, 8).expect("room");
    assert_eq!(heap.unique(first), Ok(true));
    heap.release(first).expect("live");
    let part = bits(&heap, Value::cell(second)).expect("a slice");
    assert_eq!(*bytes(&heap, part), [2]);
    assert!(heap.audit(std::iter::once(Value::cell(second))).is_ok());
    heap.release(second).expect("live");
    assert_eq!(heap.live(), 0);
}

/// A literal that is a string is no binary, nor is one that is not there.
#[test]
fn nothing_else_is_a_binary() {
    let mut freezing = crate::frozen::Freezing::default();
    let string = freezing.string("text").expect("room");
    let mut heap = Heap::with_literals(freezing.finish());
    let gone = [99, 1 << 32 | 99].map(crate::frozen::Lit::from_bits);
    let text = Value::cell(heap.string(b"text").expect("room"));
    let lits = gone.into_iter().chain([string]).map(Value::frozen);
    for v in lits.chain([text, Value::NIL]) {
        assert!(
            bits(&heap, v).is_none() && open(&heap, v).is_none(),
            "{v:?}"
        );
    }
}

/// Nothing that reads a binary reads the spare words behind it.
#[test]
fn spare_words_are_no_part_of_a_binary() {
    let noise: Vec<u8> = (0..2100u32).map(|i| (i * 89 + 61) as u8).collect();
    for len in (440..730).chain([1000, 1025, 16_000, 16_127, 16_128, 16_129]) {
        let mut heap = Heap::default();
        heap.spoil_all_sizes();
        let [x, y] = [(); 2].map(|()| make(&mut heap, &noise, len).expect("room"));
        heap.spoil(&[x]);
        let [vx, vy] = [x, y].map(Value::cell);
        let [a, b] = [vx, vy].map(|v| bits(&heap, v).expect("a binary"));
        let mut want = noise[..to_usize(len.div_ceil(8))].to_vec();
        if len % 8 != 0 {
            *want.last_mut().expect("some") &= !(0xFF >> (len % 8));
        }
        assert_eq!(bytes(&heap, a), want, "{len}");
        assert_eq!(whole_bytes(&heap, a), want[..to_usize(len / 8)], "{len}");
        assert_eq!(*bytes_from(&heap, a, 3, 9000), want[3..to_usize(len / 8)]);
        assert_eq!(byte_range(&heap, a, 0, len / 8 + 1), None, "{len}");
        assert_eq!(text(&heap, a), text(&heap, b), "{len}");
        assert!(crate::eq::equal(&heap, vx, vy) && crate::eq::equal(&heap, vy, vx));
        assert_eq!(crate::hash::hash(&heap, vx), crate::hash::hash(&heap, vy));
        assert_eq!(word(&heap, a, len / 64), None, "{len}");
        assert_eq!(opened(&heap, a).whole_byte(len / 8), None, "{len}");
        assert_eq!(uint(&heap, a, len - 5, 5), uint(&heap, b, len - 5, 5));
        assert_eq!(utf8(&heap, a, len), None);
        let mut held = vec![vx, vy];
        for from in [0, 1, 8, 64, 65, len - 70, len - 64, len - 1, len] {
            let [p, q] = [a, b].map(|of| slice(&mut heap, of, from, len - from).expect("room"));
            let [vp, vq] = [p, q].map(Value::cell);
            assert!(crate::eq::equal(&heap, vp, vq), "{len} from {from}");
            assert_eq!(crate::hash::hash(&heap, vp), crate::hash::hash(&heap, vq));
            let p = bits(&heap, vp).expect("a slice");
            let copy = join(&mut heap, &[p]).expect("room");
            heap.spoil(&[copy]);
            assert!(
                crate::eq::equal(&heap, Value::cell(copy), vq),
                "{len} from {from}"
            );
            assert!(starts_with(&heap, a, from, p), "{len} from {from}");
            held.extend([vp, vq, Value::cell(copy)]);
        }
        heap.audit(held.into_iter()).expect("a whole heap");
    }
}

/// The bits of `b`, each a byte.
fn each_bit(heap: &Heap, b: Bits) -> Vec<u8> {
    let all = bytes(heap, b);
    let bit = |i: u64| all[to_usize(i / 8)] >> (7 - i % 8) & 1;
    (0..b.len).map(bit).collect()
}

/// Noise of which no two parts are alike.
fn noise(n: u32) -> Vec<u8> {
    (0..n).map(|i| (i * 167 + i / 7 * 31 + 89) as u8).collect()
}

/// Parts of any length are put behind any number of bits, wherever they start in their owner,
/// and with junk in all the space that the new one is made in.
#[test]
fn a_join_is_every_bit_of_its_parts() {
    let mut heap = Heap::default();
    heap.spoil_all_sizes();
    let from = owner(&mut heap, &noise(1200), 9600);
    let lens = [0, 1, 7, 8, 9, 63, 64, 65, 72, 127, 128, 129, 200, 1000];
    for before in [0, 1, 8, 13, 63, 64, 65, 128] {
        for at in [0, 1, 8, 24, 61, 64, 67, 72] {
            for len in lens {
                let first = Bits {
                    at: 300,
                    len: before,
                    ..from
                };
                let part = Bits { at, len, ..from };
                let last = Bits {
                    at: 5,
                    len: 70,
                    ..from
                };
                let parts = [first, part, last, part];
                let mut want = Vec::new();
                for p in parts {
                    want.extend(each_bit(&heap, p));
                }
                let got = join(&mut heap, &parts).expect("room");
                heap.spoil(&[got]);
                // Nothing is behind the last bit in its word.
                let words = heap.data(got).to_vec();
                let used = to_usize(words[0].div_ceil(64));
                let last = words[used].swap_bytes();
                let spare = used as u64 * 64 - words[0];
                assert!(spare == 64 || last.trailing_zeros() as u64 >= spare);
                let b = bits(&heap, Value::cell(got)).expect("a binary");
                assert_eq!(each_bit(&heap, b), want, "{before} {at} {len}");
                heap.release(got).expect("live");
            }
        }
    }
}

/// What an array of `parts` is, whose references go to it. The test holds `held`.
fn concat_of(heap: &mut Heap, parts: &[Value], held: Option<Value>) -> Result<Value, Stop> {
    let array = array::from_values(heap, parts).expect("room");
    let stored = array::seq(heap, array).and_then(array::Seq::stored);
    let got = concat(heap, stored.expect("stored"));
    let holds = [array].into_iter().chain(held).chain(got.iter().copied());
    heap.audit(holds).expect("a whole heap");
    heap.release(array.as_cell().expect("an array"))
        .expect("live");
    got
}

#[test]
fn an_array_of_binaries_is_every_bit_of_them() {
    let mut freezing = crate::frozen::Freezing::default();
    let lit = freezing.binary(&[0xA5, 0x5A, 0xF0], 21).expect("room");
    let mut heap = Heap::with_literals(freezing.finish());
    heap.spoil_all_sizes();
    for n in [1, 2, 3, 31, 32, 33, 100] {
        for len in [0, 1, 8, 24, 63, 64, 65, 200, 520, 700] {
            let (mut parts, mut want) = (Vec::new(), Vec::new());
            for i in 0..n {
                let v = match i % 3 {
                    0 => Value::cell(make(&mut heap, &noise(100), len).expect("room")),
                    1 => {
                        let whole = owner(&mut heap, &noise(100), 800);
                        let cut = slice(&mut heap, whole, i % 11, len).expect("room");
                        let cell = whole.owner.as_cell().expect("an owner");
                        heap.release(cell).expect("live");
                        Value::cell(cut)
                    }
                    _ => Value::frozen(lit),
                };
                let b = bits(&heap, v).expect("a binary");
                want.extend(each_bit(&heap, b));
                parts.push(v);
            }
            let got = concat_of(&mut heap, &parts, None).expect("room");
            let b = bits(&heap, got).expect("a binary");
            assert_eq!(each_bit(&heap, b), want, "{n} of {len}");
            match got.as_cell() {
                Some(cell) => {
                    assert!(heap.is(cell, Kind::Binary));
                    heap.release(cell).expect("live");
                }
                // The one part that has any bits.
                None => assert_eq!((len, b.len), (0, if n < 3 { 0 } else { 21 })),
            }
            assert_eq!(heap.live(), 0);
        }
    }
}

/// An array that has its first element in its root, as one that was taken apart may.
#[test]
fn the_first_of_an_array_may_be_in_its_root() {
    let mut heap = Heap::default();
    let whole = owner(&mut heap, &noise(100), 800);
    let cuts: Vec<Value> = (0..40)
        .map(|i| Value::cell(slice(&mut heap, whole, i, 70 + i).expect("room")))
        .collect();
    let array = array::from_values(&mut heap, &cuts).expect("room");
    let cell = array.as_cell().expect("a tree");
    let (first, rest) = array::uncons(&mut heap, cell, true)
        .expect("room")
        .expect("an element");
    let before = cuts.iter().flat_map(|v| {
        let b = bits(&heap, *v).expect("a binary");
        each_bit(&heap, b)
    });
    let want: Vec<u8> = before.collect();
    let front = heap.field(cell, 0).expect("a root");
    assert_eq!(front.bits(), cuts[0].bits(), "the first is in the root");
    for (array, want) in [(array, &want[..]), (rest, &want[70..])] {
        let stored = array::seq(&heap, array).and_then(array::Seq::stored);
        let got = concat(&mut heap, stored.expect("stored")).expect("room");
        let b = bits(&heap, got).expect("a binary");
        assert_eq!(each_bit(&heap, b), want);
        let holds = [whole.owner, first, rest, Value::cell(cell), got];
        heap.audit(holds.into_iter()).expect("a whole heap");
        heap.release(got.as_cell().expect("a cell")).expect("live");
    }
}

/// Where one owner is all of it, it is that one. A slice is copied, and so nothing that is
/// put together holds what it was cut from.
#[test]
fn an_owner_that_is_all_of_it_is_it() {
    let mut freezing = crate::frozen::Freezing::default();
    let lit = Value::frozen(freezing.binary(&[0xA5], 5).expect("room"));
    let none = Value::frozen(freezing.binary(&[], 0).expect("room"));
    let mut heap = Heap::with_literals(freezing.finish());
    let whole = owner(&mut heap, &noise(40), 320).owner;
    for (parts, want) in [
        (vec![whole], whole),
        (vec![none, whole, none], whole),
        (vec![lit], lit),
        (vec![none, lit, none, none], lit),
        (vec![none, none], none),
    ] {
        for v in &parts {
            heap.own(*v).expect("live");
        }
        let got = concat_of(&mut heap, &parts, Some(whole)).map(Value::bits);
        assert_eq!(got, Ok(want.bits()));
        if let Some(cell) = want.as_cell() {
            heap.release(cell).expect("live");
        }
    }
    let of = bits(&heap, whole).expect("a binary");
    for (from, len) in [(0, 320), (8, 64), (3, 100)] {
        let cut = Value::cell(slice(&mut heap, of, from, len).expect("room"));
        let cell = whole.as_cell().expect("an owner");
        let got = concat_of(&mut heap, &[none, cut], Some(whole)).expect("room");
        let copy = got.as_cell().filter(|c| heap.is(*c, Kind::Binary));
        assert!(copy.is_some(), "{from} {len}");
        assert_eq!(heap.held_by(cell), Some(1), "{from} {len}");
        let b = bits(&heap, got).expect("a binary");
        let want = Bits {
            at: from,
            len,
            ..of
        };
        assert_eq!(each_bit(&heap, b), each_bit(&heap, want));
        heap.release(copy.expect("a copy")).expect("live");
    }
}

/// A join with no room, and one of more bits than a binary may have, makes nothing.
#[test]
fn binaries_with_no_room_make_nothing() {
    for n in [1, 2, 40, 300] {
        let mut heap = Heap::default();
        let a = owner(&mut heap, &noise(8 * n), 64 * u64::from(n));
        let b = owner(&mut heap, &[1], 3);
        let parts = [a.owner, b.owner];
        let array = array::from_values(&mut heap, &parts).expect("room");
        let stored = array::seq(&heap, array).and_then(array::Seq::stored);
        let stored = stored.expect("stored");
        let (made, live, used) = (heap.made(), heap.live(), heap.words_used());
        let words = n as usize + 2;
        let mut room = false;
        for more in 0..words + 80 {
            heap.limit_to(used + more);
            match concat(&mut heap, stored) {
                Err(stop) => {
                    assert_eq!(stop, Stop::HeapFull);
                    assert_eq!((heap.made(), heap.live()), (made, live));
                }
                Ok(v) => {
                    assert!(more >= words);
                    heap.release(v.as_cell().expect("a cell")).expect("live");
                    room = true;
                    break;
                }
            }
            heap.audit([array].into_iter()).expect("a whole heap");
        }
        assert!(room, "{n}");
        heap.release(array.as_cell().expect("an array"))
            .expect("live");
    }
    let mut heap = Heap::default();
    let big = owner(&mut heap, &vec![7; 1 << 20], 8 << 20);
    let long = vec![big.owner; 3000];
    let too_long: Vec<Bits> = long.iter().map(|_| big).collect();
    assert_eq!(join(&mut heap, &too_long).err(), Some(Fault::Full));
    heap.own_times(big.owner, 2999).expect("live");
    let got = concat_of(&mut heap, &long, None).map(Value::bits);
    assert_eq!(got, Err(Stop::HeapFull));
    assert_eq!(heap.live(), 0);
}

#[test]
fn only_binaries_are_concatenated() {
    let mut heap = Heap::default();
    let s = Value::cell(heap.string(b"a string").expect("room"));
    let b = owner(&mut heap, &noise(9), 72).owner;
    let freed = owner(&mut heap, &noise(9), 72).owner;
    heap.release(freed.as_cell().expect("an owner"))
        .expect("live");
    for wrong in [Value::NIL, Value::EMPTY_ARRAY, s, freed] {
        for n in [1, 2, 33, 100] {
            for at in [0, n / 2, n - 1] {
                let mut parts = vec![b; n];
                parts[at] = wrong;
                // The references are the array's, and it is never given up.
                let array = array::from_values(&mut heap, &parts).expect("room");
                let stored = array::seq(&heap, array).and_then(array::Seq::stored);
                let made = heap.made();
                let got = concat(&mut heap, stored.expect("stored")).map(Value::bits);
                assert_eq!(got, Err(Stop::broken(Broken::NotBinary(wrong.view()))));
                assert_eq!(heap.made(), made);
            }
        }
    }
}

/// An array with a part that is freed stops the run, and says where.
#[test]
fn a_concat_of_a_freed_part_stops_the_run() {
    let mut heap = Heap::default();
    let b = owner(&mut heap, &noise(9), 72).owner;
    let array = array::from_values(&mut heap, &vec![b; 100]).expect("room");
    let cell = array.as_cell().expect("a tree");
    let tail = heap.field(cell, 3).expect("a tail").as_cell();
    heap.discard(tail.expect("a short array")).expect("live");
    let stored = array::seq(&heap, array).and_then(array::Seq::stored);
    let made = heap.made();
    let got = concat(&mut heap, stored.expect("stored")).map(Value::bits);
    let stop = Stop::broken(Broken::NoArrayElement { index: 96 });
    assert_eq!(got, Err(stop));
    assert_eq!(heap.made(), made);
}

/// A short array that is freed has no elements, so the run stops for the first.
#[test]
fn a_concat_of_a_freed_array_stops_the_run() {
    let mut heap = Heap::default();
    let b = owner(&mut heap, &noise(9), 72).owner;
    let array = array::from_values(&mut heap, &[b, b]).expect("room");
    let stored = array::seq(&heap, array).and_then(array::Seq::stored);
    heap.discard(array.as_cell().expect("an array"))
        .expect("live");
    let got = concat(&mut heap, stored.expect("stored")).map(Value::bits);
    let stop = Stop::broken(Broken::NoArrayElement { index: 0 });
    assert_eq!(got, Err(stop));
}

/// The bits `at` to `at + width` of `bits` as an Int.
fn int_of(bits: &[u8], at: u64, width: u64) -> BigInt {
    let bits = &bits[to_usize(at)..to_usize(at + width)];
    bits.iter().fold(BigInt::from(0), |n, b| n * 2 + *b)
}

/// An Int is read from any bit on, of any width, whether it is done the short way or not.
#[test]
fn an_int_is_read_from_any_bit_on() {
    let mut heap = Heap::default();
    heap.spoil_all_sizes();
    for of in [1, 50, 64, 65, 130, 200, 257] {
        let whole = owner(&mut heap, &noise(40), of);
        heap.spoil(&[whole.owner.as_cell().expect("an owner")]);
        for from in (0..=of).filter(|n| n % 7 < 3 || *n > of - 3) {
            let cut = slice(&mut heap, whole, from, of - from).expect("room");
            let cut = Value::cell(cut);
            let b = bits(&heap, cut).expect("a slice");
            let all = each_bit(&heap, b);
            for at in (0..=b.len).filter(|n| n % 5 < 2 || *n + 66 > b.len) {
                for width in 0..=(b.len - at).min(132) {
                    let want = int_of(&all, at, width);
                    assert_eq!(uint(&heap, b, at, width), want, "{of} {from} {at} {width}");
                    let [a, w] = [at, width].map(|n| Value::int(n as i64).expect("small"));
                    let got = small_uint(&heap, cut, a, w).map(|v| v.small_int());
                    let want = i64::try_from(want).ok();
                    let want = (1..=50).contains(&width).then_some(want);
                    assert_eq!(got, want, "{of} {from} {at} {width}");
                }
                // Past its end it has none.
                for width in [b.len - at + 1, 50, 51, 64] {
                    let [a, w] = [at, width].map(|n| Value::int(n as i64).expect("small"));
                    let short = at + width <= b.len && width <= 50;
                    let got = small_uint(&heap, cut, a, w).is_some();
                    assert_eq!(got, short && width > 0, "{of} {from} {at} {width}");
                }
            }
        }
    }
    let v = owner(&mut heap, &noise(40), 320).owner;
    let n = |n: i64| Value::int(n).expect("small");
    let most = n((1 << 50) - 1);
    let big = Value::cell(heap.big_int(&(BigInt::from(1) << 70)).expect("room"));
    for (at, width) in [
        (n(-1), n(8)),
        (n(8), n(-8)),
        (most, n(8)),
        (n(8), most),
        (most, most),
        (n(320), n(1)),
        (big, n(8)),
        (n(8), big),
        (Value::NIL, n(8)),
        (Value::float(0.0), n(8)),
    ] {
        assert!(
            small_uint(&heap, v, at, width).is_none(),
            "{at:?} {width:?}"
        );
    }
    for v in [big, Value::NIL, n(5)] {
        assert!(small_uint(&heap, v, n(0), n(8)).is_none());
    }
    assert_eq!(
        small_uint(&heap, v, n(0), n(8)).map(Value::small_int),
        Some(Some(89))
    );
}

/// The bytes of a slice from any bit on are the bits, and where they are whole bytes of the
/// owner they are where they lie.
#[test]
fn bytes_are_read_from_any_bit_on() {
    let mut heap = Heap::default();
    let whole = owner(&mut heap, &noise(60), 480);
    for at in 0..=130 {
        for len in 0..=130 {
            let part = Bits { at, len, ..whole };
            let all = each_bit(&heap, part);
            let want = packed(&all);
            let one_by_one: Vec<u8> = (0..len.div_ceil(8))
                .map(|i| {
                    let left = (len - i * 8).min(8);
                    let n = int_of(&all, i * 8, left) << (8 - left);
                    u8::try_from(n).expect("a byte")
                })
                .collect();
            assert_eq!(want, one_by_one);
            let got = bytes(&heap, part);
            assert_eq!(*got, *want, "{at} {len}");
            let lie = matches!(got, Cow::Borrowed(_));
            assert_eq!(lie, at % 8 == 0 && len % 8 == 0, "{at} {len}");
            let n = to_usize(len / 8);
            assert_eq!(whole_bytes(&heap, part), want[..n], "{at} {len}");
            let b = opened(&heap, part);
            for i in 0..=n + 1 {
                let want = want.get(i).copied().filter(|_| i < n);
                assert_eq!(b.whole_byte(i as u64), want, "{at} {len} {i}");
            }
            for (from, some) in [(0, 2), (1, 3), (3, 0), (n, 1), (n + 1, 1), (2, 99)] {
                let cut = want[..n].iter().skip(from).take(some).copied();
                let cut: Vec<u8> = cut.collect();
                let (from, some) = (from as u64, some as u64);
                assert_eq!(
                    *bytes_from(&heap, part, from, some),
                    *cut,
                    "{at} {len} {from}"
                );
                let range = byte_range(&heap, part, from, some);
                let inside = from + some <= n as u64;
                assert_eq!(
                    range.map(Cow::into_owned),
                    inside.then_some(cut),
                    "{at} {len}"
                );
            }
        }
    }
    let far = Bits { len: 80, ..whole };
    for (from, n) in [
        (u64::MAX, 1),
        (1, u64::MAX),
        (1 << 61, 1 << 61),
        (u64::MAX, u64::MAX),
    ] {
        assert!(byte_range(&heap, far, from, n).is_none());
        let want: &[u8] = if from == 1 { &noise(10)[1..] } else { &[] };
        assert_eq!(*bytes_from(&heap, far, from, n), *want);
    }
    for (i, byte) in (0..).zip(noise(60)) {
        assert_eq!(near_byte(&heap, whole.owner, i), Some(byte));
    }
    for i in [i64::MIN, -1, 60, i64::MAX] {
        assert_eq!(near_byte(&heap, whole.owner, i), None);
    }
    assert_eq!(opened(&heap, whole).whole_byte(u64::MAX), None);
}

/// A binary that is no owner, or is no cell, is not read the near way.
#[test]
fn only_an_owner_is_read_the_near_way() {
    let mut freezing = crate::frozen::Freezing::default();
    let lit = Value::frozen(freezing.binary(&[1, 2, 3], 24).expect("room"));
    let mut heap = Heap::with_literals(freezing.finish());
    let text = Value::cell(heap.string(b"abc").expect("room"));
    let of = bits(&heap, lit).expect("a binary");
    let cut = Value::cell(slice(&mut heap, of, 0, 24).expect("room"));
    for v in [lit, text, cut, Value::NIL] {
        assert_eq!(near_byte(&heap, v, 0), None, "{v:?}");
    }
    for len in [0, 7, 8, 9, 15, 16, 16_127, 16_128, 16_129, 20_000] {
        let b = owner(&mut heap, &noise(2500), len);
        heap.spoil(&[b.owner.as_cell().expect("an owner")]);
        let whole = (len / 8) as i64;
        for i in [0, 1, whole - 1, whole, whole + 1] {
            let want = (0..whole).contains(&i).then(|| noise(2500)[i as usize]);
            assert_eq!(near_byte(&heap, b.owner, i), want, "{len} {i}");
        }
    }
}

/// The low bits of an Int of any width are its two's complement, as the long way has them.
#[test]
fn an_int_of_any_width_is_its_low_bits() {
    let mut heap = Heap::default();
    heap.spoil_all_sizes();
    let edges = [
        0,
        1,
        5,
        127,
        255,
        256,
        1 << 31,
        1 << 49,
        (1 << 50) - 1,
        i64::MAX,
    ];
    for n in edges.into_iter().flat_map(|n: i64| [n, -n, !n]) {
        let widths = (0..=200).chain([255, 256, 2000, 16_127, 16_128, 16_129, 30_000]);
        for width in widths {
            let cell = of_int(&mut heap, n, width).expect("room");
            heap.spoil(&[cell]);
            assert!(audit_owner(&heap, cell), "{n} {width}");
            let b = bits(&heap, Value::cell(cell)).expect("a binary");
            assert_eq!(b.len, width);
            assert_eq!(*bytes(&heap, b), from_int(&n.into(), width), "{n} {width}");
            heap.discard(cell).expect("live");
        }
        for more in [0u128, 1 << 64, 1 << 90] {
            let big = BigInt::from(n) + BigInt::from(more);
            for big in [big.clone(), -big] {
                let low = crate::bigint::low_word(&big);
                for width in 1..=64 {
                    let cell = of_int(&mut heap, low, width).expect("room");
                    let b = bits(&heap, Value::cell(cell)).expect("a binary");
                    assert_eq!(*bytes(&heap, b), from_int(&big, width), "{big} {width}");
                    heap.discard(cell).expect("live");
                }
            }
        }
    }
    assert_eq!(of_int(&mut heap, 1, MAX_BITS + 1).err(), Some(Fault::Full));
    assert_eq!(heap.live(), 0);
}

/// A string of the bytes of a binary is made when they are UTF-8, from any bit on and of any
/// length, with junk in all the space it may go to, and a binary of a string's bytes gives
/// them back.
#[test]
fn a_string_and_its_bytes_are_made_of_each_other() {
    let text: String = "aé漢😀".chars().cycle().take(1200).collect();
    let ends: Vec<usize> = text.char_indices().map(|(at, _)| at).collect();
    let mut heap = Heap::default();
    heap.spoil_all_sizes();
    let lens = ends
        .iter()
        .copied()
        .filter(|n| *n < 160 || (2000..2030).contains(n));
    for len in lens {
        let want = &text[..len];
        let s = heap.string(want.as_bytes()).expect("room");
        let made = of_string(&mut heap, Value::cell(s)).expect("room");
        heap.spoil(&[made, s]);
        assert!(audit_owner(&heap, made), "{len}");
        let b = bits(&heap, Value::cell(made)).expect("a binary");
        assert_eq!(*bytes(&heap, b), *want.as_bytes(), "{len}");
        for before in [0, 1, 3, 8, 13, 64, 65] {
            let front = owner(&mut heap, &noise(20), before);
            let back = owner(&mut heap, &[0xFF], 5);
            let all = join(&mut heap, &[front, b, back]).expect("room");
            let of = bits(&heap, Value::cell(all)).expect("a binary");
            let cut = slice(&mut heap, of, before, b.len).expect("room");
            let got = to_string(&mut heap, Value::cell(cut));
            let got = got.expect("a binary").expect("UTF-8");
            heap.spoil(&[got]);
            assert!(heap.string_is(got, want.as_bytes()), "{len} {before}");
            assert!(text::audit(&heap, got), "{len} {before}");
            for c in [got, cut, all] {
                heap.release(c).expect("live");
            }
            for b in [front, back] {
                heap.release(b.owner.as_cell().expect("an owner"))
                    .expect("live");
            }
        }
        heap.release(made).expect("live");
        heap.release(s).expect("live");
    }
    for (bad, len) in [
        (&b"\xff"[..], 8),
        (b"abcdefgh\x80", 72),
        (b"ab\xe6\xbc", 32),
        (b"abc", 23),
        (b"abc", 1),
        (b"\xed\xa0\x80", 24),
        (b"\xc0\x80", 16),
        (&[b'a'; 40], 319),
    ] {
        let b = owner(&mut heap, bad, len);
        let shifted = owner(&mut heap, &[0], 3);
        let all = join(&mut heap, &[shifted, b]).expect("room");
        let of = bits(&heap, Value::cell(all)).expect("a binary");
        let cut = slice(&mut heap, of, 3, len).expect("room");
        let made = heap.made();
        for v in [b.owner, Value::cell(cut)] {
            assert_eq!(to_string(&mut heap, v), Ok(None), "{bad:?}");
        }
        assert_eq!(heap.made(), made);
        for c in [cut, all] {
            heap.release(c).expect("live");
        }
        for b in [b, shifted] {
            heap.release(b.owner.as_cell().expect("an owner"))
                .expect("live");
        }
    }
    assert_eq!(heap.live(), 0);
}

/// What is made of a binary or a string that the heap has no room for is refused, and nothing
/// is made. So is what is made of neither.
#[test]
fn what_is_made_of_a_binary_with_no_room_is_refused() {
    for len in [1, 8, 9, 16, 17, 128, 200, 2017] {
        let mut heap = Heap::default();
        let b = owner(&mut heap, &vec![b'A'; len], len as u64 * 8).owner;
        let s = Value::cell(heap.string(&vec![b'A'; len]).expect("room"));
        let used = heap.words_used();
        heap.limit_to(used);
        let made = heap.made();
        assert_eq!(to_string(&mut heap, b).err(), Some(Stop::HeapFull));
        assert_eq!(of_string(&mut heap, s).err(), Some(Stop::HeapFull));
        assert_eq!(to_ascii_lower(&mut heap, b).err(), Some(Stop::HeapFull));
        assert_eq!(
            of_int(&mut heap, 1, len as u64 * 8).err(),
            Some(Fault::Full)
        );
        assert_eq!((heap.made(), heap.live()), (made, 2), "{len}");
        for v in [s, Value::NIL] {
            let stop = || Some(Stop::broken(Broken::NotBinary(v.view())));
            assert_eq!(to_string(&mut heap, v).err(), stop());
            assert_eq!(to_ascii_lower(&mut heap, v).err(), stop());
        }
        let stop = Stop::broken(Broken::NotString(b.view()));
        assert_eq!(of_string(&mut heap, b).err(), Some(stop));
        heap.audit([b, s].into_iter()).expect("a whole heap");
    }
}

/// The letters of ASCII are made lower case from any bit on, and no other byte is changed. A
/// last byte that is not whole is left out.
#[test]
fn letters_of_ascii_are_made_lower_case() {
    let all: Vec<u8> = (0..=255).chain(0..=255).collect();
    let mut heap = Heap::default();
    heap.spoil_all_sizes();
    let whole = owner(&mut heap, &all, 4096);
    for at in [0, 1, 8, 63, 64, 75] {
        for len in (0..=140).chain([1000, 2048, 4000]) {
            let cut = slice(&mut heap, whole, at, len).expect("room");
            let got = to_ascii_lower(&mut heap, Value::cell(cut)).expect("room");
            heap.spoil(&[got]);
            assert!(audit_owner(&heap, got), "{at} {len}");
            let mut want = whole_bytes(&heap, Bits { at, len, ..whole });
            want.make_ascii_lowercase();
            let b = bits(&heap, Value::cell(got)).expect("a binary");
            assert_eq!(b.len, len / 8 * 8);
            assert_eq!(*bytes(&heap, b), *want, "{at} {len}");
            heap.release(got).expect("live");
            heap.release(cut).expect("live");
        }
    }
}

/// A code point is read from any bit on, and one that is cut off is none.
#[test]
fn utf8_is_read_from_any_bit_on() {
    let mut heap = Heap::default();
    for before in 0..=70 {
        for c in [
            'a',
            '\u{7f}',
            '\u{80}',
            'é',
            '\u{7ff}',
            '\u{800}',
            '漢',
            '\u{ffff}',
            '😀',
            '\u{10ffff}',
        ] {
            let text = c.to_string();
            let front = owner(&mut heap, &noise(20), before);
            let part = owner(&mut heap, text.as_bytes(), text.len() as u64 * 8);
            let all = join(&mut heap, &[front, part]).expect("room");
            let b = bits(&heap, Value::cell(all)).expect("a binary");
            let len = text.len() as u64 * 8;
            assert_eq!(utf8(&heap, b, before), Some((c as u32, len)));
            for cut in 1..=len {
                let short = Bits {
                    len: b.len - cut,
                    ..b
                };
                assert_eq!(utf8(&heap, short, before), None, "{c} {cut}");
            }
        }
    }
    for bad in [
        &b"\x80"[..],
        b"\xc0\x80",
        b"\xe0\x80\x80",
        b"\xed\xa0\x80",
        b"\xf4\x90\x80\x80",
        b"\xff",
        b"\xe6a\x80",
    ] {
        let b = owner(&mut heap, bad, bad.len() as u64 * 8);
        assert_eq!(utf8(&heap, b, 0), None, "{bad:?}");
    }
    let b = owner(&mut heap, b"abc", 24);
    for at in [24, 25, 1 << 40, u64::MAX] {
        assert_eq!(utf8(&heap, b, at), None);
    }
}
