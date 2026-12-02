//! What is put behind an owner in its own cell.

use super::*;
use crate::code::Taken;
use crate::frame::{FIRST, WINDOW, window};

/// `v` in a register that the running instruction takes.
fn given(v: Value) -> Given {
    let mut stack = vec![Value::NIL; WINDOW];
    stack[usize::from(FIRST.0)] = v;
    let win = window(&mut stack, 0).expect("a window");
    win.given(Taken(FIRST))
}

/// How a binary was put behind another.
#[derive(Debug, PartialEq)]
enum How {
    Pushed,
    Appended,
    /// It was seen at once that there is no room.
    Not,
    /// The append found that it cannot be.
    Refused,
}

/// The most bits of an owner in the arena. A longer one is in a box, which can be made longer.
const SHORT: u64 = 2016 * 8;

/// What came of putting `more` behind `first`, as an append does it, unless something else
/// holds `first` or it is no owner.
fn put_behind(heap: &mut Heap, first: Value, more: Value) -> Option<How> {
    Some(match sole(heap, &given(first))?.push(heap, more) {
        Behind::Put => How::Pushed,
        Behind::Not => How::Not,
        Behind::More(sole) => match sole.append(heap, more) {
            true => How::Appended,
            false => How::Refused,
        },
    })
}

/// Put `more` behind an owner of the first `n` bits of `noise`. When it has room or is in a box
/// it is there, and nothing else has changed, and otherwise nothing has.
fn check(heap: &mut Heap, noise: &[u8], n: u64, more: Value) {
    let part = bits(heap, more).expect("a binary");
    let what = format!("{n} and {} from {}", part.len, part.at);
    let part = each_bit(heap, part);
    let first = owner(heap, noise, n);
    let cell = first.owner.as_cell().expect("an owner");
    let mut want = each_bit(heap, first);
    want.extend(&part);
    let behind = heap.string(b"the cell behind").expect("room");
    heap.spoil(&[cell]);
    let before = heap.data(cell).to_vec();
    let room = want.len() <= (before.len() - 1) * 64;
    let fits = room || n > SHORT;
    let how = match fits {
        true if part.len() <= 64 && n <= SHORT => How::Pushed,
        true => How::Appended,
        false => How::Not,
    };
    let made = heap.made();
    let put = put_behind(heap, first.owner, more).expect("nothing else holds it");
    // Nothing is put there for a part with no bits.
    if !part.is_empty() {
        assert_eq!(put, how, "{what}");
    }
    assert_eq!(heap.made(), made);
    if fits {
        let now = bits(heap, first.owner).expect("an owner");
        assert_eq!(each_bit(heap, now), want, "{what}");
        // It is word for word what a new owner of those bits is.
        let fresh = make(heap, &packed(&want), now.len).expect("room");
        let words = |heap: &Heap, cell: Cell| {
            let words = heap.data(cell);
            words[..1 + to_usize(words[0].div_ceil(64))].to_vec()
        };
        assert_eq!(words(heap, cell), words(heap, fresh), "{what}");
        heap.discard(fresh).expect("live");
        let len = match room {
            true => before.len(),
            false => (1 + want.len().div_ceil(64)).next_power_of_two(),
        };
        assert_eq!(heap.data(cell).len(), len, "{what}");
    } else {
        assert_eq!(heap.data(cell), before, "{what}");
    }
    assert!(audit_owner(heap, cell), "{what}");
    assert_eq!(heap.held_by(cell), Some(1));
    assert!(heap.string_is(behind, b"the cell behind"));
    heap.discard(behind).expect("live");
    heap.discard(cell).expect("live");
}

/// The other part goes behind the first in its own cell when it has room, wherever either ends
/// and wherever the other starts, and whatever is in the rest of the cell. So it does when it
/// is a cell, a slice, a literal and a slice of one.
#[test]
fn an_append_writes_in_the_first_cell_when_there_is_room() {
    let noise = noise(6000);
    let mut freezing = crate::frozen::Freezing::default();
    let lit = Value::frozen(freezing.binary(&noise, 9_000).expect("room"));
    let mut heap = Heap::with_literals(freezing.finish());
    heap.spoil_all_sizes();
    let whole = owner(&mut heap, &noise, 9_000);
    let edges = [
        16_000, 16_064, 16_127, 16_128, 16_129, 16_191, 16_192, 40_001,
    ];
    let firsts = (0..=130).chain([447, 448, 449, 512, 640, 1000, 8000]);
    let firsts: Vec<u64> = firsts.chain(edges).collect();
    let lens = [
        0, 1, 2, 3, 7, 8, 9, 31, 32, 33, 55, 56, 57, 63, 64, 65, 66, 72, 100, 127, 128, 129, 200,
        640, 2000,
    ];
    for len in lens {
        for at in [0, 1, 3, 8, 13, 63, 64, 65, 120] {
            let of = [whole.owner, lit].map(|v| bits(&heap, v).expect("a binary"));
            let cuts = of.map(|b| slice(&mut heap, b, at, len).expect("room"));
            for n in &firsts {
                for cut in cuts {
                    check(&mut heap, &noise, *n, Value::cell(cut));
                }
            }
            for cut in cuts {
                heap.release(cut).expect("live");
            }
        }
        let part = owner(&mut heap, &noise[5..], len);
        heap.spoil(&[part.owner.as_cell().expect("an owner")]);
        for n in &firsts {
            check(&mut heap, &noise, *n, part.owner);
        }
        heap.discard(part.owner.as_cell().expect("an owner"))
            .expect("live");
    }
    heap.audit(std::iter::once(whole.owner))
        .expect("a whole heap");
    assert_eq!(heap.live(), 1);
}

/// An owner grows a few bits at a time through all the room of its cell, of every size there
/// is.
#[test]
fn an_owner_fills_its_cell_bit_by_bit() {
    for step in [1, 3, 8] {
        for words in (1..=40u64).chain([127, 251, 252, 253, 260]) {
            let mut freezing = crate::frozen::Freezing::default();
            let lit = Value::frozen(freezing.binary(&[0xB6], step).expect("room"));
            let mut heap = Heap::with_literals(freezing.finish());
            heap.spoil_all_sizes();
            let first = owner(&mut heap, &vec![0xFF; 3000], words * 64 - 61);
            let cell = first.owner.as_cell().expect("an owner");
            heap.spoil(&[cell]);
            let mut want = each_bit(&heap, first);
            let more = each_bit(&heap, bits(&heap, lit).expect("a binary"));
            let room = (heap.data(cell).len() as u64 - 1) * 64;
            let mut now = first.len;
            while now + step <= room {
                let put = put_behind(&mut heap, first.owner, lit);
                let how = match first.len <= SHORT {
                    true => How::Pushed,
                    false => How::Appended,
                };
                assert_eq!(put, Some(how), "{words} {now}");
                now += step;
                want.extend(&more);
                assert!(audit_owner(&heap, cell), "{words} {now}");
            }
            let grown = bits(&heap, first.owner).expect("an owner");
            assert_eq!(each_bit(&heap, grown), want, "{words}");
            let full = heap.data(cell).to_vec();
            let put = put_behind(&mut heap, first.owner, lit);
            if first.len <= SHORT {
                assert_eq!(put, Some(How::Not));
                assert_eq!(heap.data(cell), full);
            } else {
                // Its box is made as long as the next power of two.
                assert_eq!(put, Some(How::Appended));
                assert_eq!(heap.data(cell).len(), if words < 256 { 256 } else { 512 });
                want.extend(&more);
                let longer = bits(&heap, first.owner).expect("an owner");
                assert_eq!(each_bit(&heap, longer), want, "{words}");
                assert!(audit_owner(&heap, cell), "{words}");
            }
        }
    }
}

/// Only an owner in a cell with one holder may be written to. A slice is none, whatever it is
/// of, and neither is what it was cut from for as long as it is there.
#[test]
fn nothing_but_an_owner_alone_is_sole() {
    let mut freezing = crate::frozen::Freezing::default();
    let lit = Value::frozen(freezing.binary(&[1, 2], 16).expect("room"));
    let mut heap = Heap::with_literals(freezing.finish());
    let big = heap
        .big_int(&(BigInt::from(1u64 << 62) << 64))
        .expect("room");
    let text = heap.string(b"ab").expect("room");
    let of_lit = bits(&heap, lit).expect("a binary");
    let of_lit = slice(&mut heap, of_lit, 0, 8).expect("room");
    let others = [lit, Value::NIL, Value::EMPTY_ARRAY, Value::MINUS_ONE];
    let cells = [big, text, of_lit].map(Value::cell);
    for v in others.into_iter().chain(cells) {
        assert!(sole(&heap, &given(v)).is_none(), "{v:?}");
    }
    for len in [0, 3, 8, 800, 16_128, 24_000] {
        let b = owner(&mut heap, &[0xFF; 3000], len);
        let (v, cell) = (b.owner, b.owner.as_cell().expect("an owner"));
        assert!(sole(&heap, &given(v)).is_some());
        // Another holder.
        heap.share(cell).expect("live");
        assert!(sole(&heap, &given(v)).is_none());
        heap.release(cell).expect("live");
        assert!(sole(&heap, &given(v)).is_some());
        // A slice of it, and a slice of that when the first has gone.
        let cut = slice(&mut heap, b, 0, len).expect("room");
        assert!(sole(&heap, &given(v)).is_none());
        assert!(sole(&heap, &given(Value::cell(cut))).is_none());
        let of = bits(&heap, Value::cell(cut)).expect("a slice");
        let again = slice(&mut heap, of, 0, len / 2).expect("room");
        heap.release(cut).expect("live");
        assert!(sole(&heap, &given(v)).is_none());
        // A slice that holds the only reference to it may not be written to either.
        heap.release(cell).expect("live");
        assert!(sole(&heap, &given(Value::cell(again))).is_none());
        heap.share(cell).expect("live");
        heap.release(again).expect("live");
        assert!(sole(&heap, &given(v)).is_some());
        // A count that went past what one can be stays where it is.
        heap.own_times(v, i32::MAX as usize).expect("live");
        assert!(sole(&heap, &given(v)).is_none());
        let gone = owner(&mut heap, &[7; 3000], len).owner;
        heap.release(gone.as_cell().expect("an owner"))
            .expect("live");
        assert!(sole(&heap, &given(gone)).is_none());
    }
}

/// To put behind an owner what is no binary changes nothing, whichever door it comes to, and
/// nor does a binary with no bits.
#[test]
fn an_append_of_what_is_no_binary_changes_nothing() {
    for len in [8, 16_129] {
        let mut freezing = crate::frozen::Freezing::default();
        let lit = Value::frozen(freezing.binary(&[0xFF; 3000], 24_000).expect("room"));
        let mut heap = Heap::with_literals(freezing.finish());
        let b = owner(&mut heap, &[0xA5; 3000], len);
        let cell = b.owner.as_cell().expect("an owner");
        let gone = owner(&mut heap, &[1], 8).owner;
        heap.release(gone.as_cell().expect("an owner"))
            .expect("live");
        let text = Value::cell(heap.string(b"a").expect("room"));
        let before = heap.data(cell).to_vec();
        for v in [gone, text, Value::NIL, Value::MINUS_ONE] {
            assert_eq!(put_behind(&mut heap, b.owner, v), Some(How::Not), "{v:?}");
            let there = sole_in_box(&heap, &given(b.owner));
            assert_eq!(there.is_some(), len > SHORT);
            let extended = there.map(|there| there.extend(&mut heap, [v].into_iter()));
            assert!(matches!(extended, None | Some(Ok(false))), "{v:?}");
            let sole = sole(&heap, &given(b.owner)).expect("alone");
            assert!(!sole.append(&mut heap, v), "{v:?}");
            assert_eq!(heap.data(cell), before);
        }
        let none = owner(&mut heap, &[], 0).owner;
        let sole = sole(&heap, &given(b.owner)).expect("alone");
        assert!(sole.append(&mut heap, none));
        assert_eq!(heap.data(cell), before);
        // Nor does itself, which only a fault of the loader's would bring about.
        let sole = super::sole(&heap, &given(b.owner)).expect("alone");
        assert!(!sole.append(&mut heap, b.owner));
        assert_eq!(heap.data(cell), before);
        for parts in [&[b.owner][..], &[none, b.owner], &[lit, b.owner, none]] {
            let there = sole_in_box(&heap, &given(b.owner));
            let extended = there.map(|there| there.extend(&mut heap, parts.iter().copied()));
            assert!(matches!(extended, None | Some(Ok(false))));
            assert_eq!(heap.data(cell), before);
        }
    }
}

/// Parts of every length and from every place in a word go behind an owner in a box, however
/// many there are, as if they had been joined. One in the arena takes none.
#[test]
fn several_parts_go_behind_an_owner_in_a_box() {
    let noise = noise(6000);
    let mut freezing = crate::frozen::Freezing::default();
    let lit = Value::frozen(freezing.binary(&noise[7..], 1_003).expect("room"));
    let mut heap = Heap::with_literals(freezing.finish());
    heap.spoil_all_sizes();
    let whole = owner(&mut heap, &noise, 9_000);
    let mut cuts: Vec<Value> = Vec::new();
    for (at, len) in [
        (0, 0),
        (3, 1),
        (8, 64),
        (13, 65),
        (64, 640),
        (120, 3_000),
        (1, 7),
    ] {
        let cut = slice(&mut heap, whole, at, len).expect("room");
        cuts.push(Value::cell(cut));
    }
    cuts.extend([lit, whole.owner]);
    heap.share(whole.owner.as_cell().expect("an owner"))
        .expect("live");
    for n in [
        16_129, 16_135, 16_191, 16_192, 16_193, 32_704, 32_705, 40_001,
    ] {
        for from in 0..cuts.len() {
            for len in 0..=cuts.len() {
                let parts: Vec<Value> = cuts.iter().cycle().skip(from).take(len).copied().collect();
                let first = owner(&mut heap, &noise, n);
                let cell = first.owner.as_cell().expect("an owner");
                let mut want = each_bit(&heap, first);
                let made = heap.made();
                for _ in 0..2 {
                    for part in &parts {
                        want.extend(each_bit(&heap, bits(&heap, *part).expect("a binary")));
                    }
                    let sole = sole_in_box(&heap, &given(first.owner)).expect("alone in a box");
                    assert_eq!(sole.extend(&mut heap, parts.iter().copied()), Ok(true));
                    // What is behind its last word may be anything.
                    heap.spoil(&[cell]);
                }
                assert_eq!(heap.made(), made);
                let now = bits(&heap, first.owner).expect("an owner");
                assert_eq!(each_bit(&heap, now), want, "{n} {from} {len}");
                let roots = cuts.iter().copied().chain([first.owner, whole.owner]);
                assert_eq!(heap.audit(roots.filter(|v| v.as_cell().is_some())), Ok(()));
                heap.discard(cell).expect("live");
            }
        }
    }
    for n in [0, 8, 16_128] {
        let first = owner(&mut heap, &noise, n).owner;
        assert!(sole_in_box(&heap, &given(first)).is_none());
    }
}

/// Where the heap has no room for a longer box, nothing has changed. A box that has room already
/// is asked for none.
#[test]
fn an_append_with_no_room_for_a_longer_box_changes_nothing() {
    let mut heap = Heap::default();
    let first = owner(&mut heap, &[0xA5; 3000], 24_000);
    let cell = first.owner.as_cell().expect("an owner");
    let more = owner(&mut heap, &[0xFF; 8], 64).owner;
    let before = heap.data(cell).to_vec();
    let used = heap.words_used();
    // 376 words are to be 512.
    heap.limit_to(used + 135);
    assert_eq!(put_behind(&mut heap, first.owner, more), Some(How::Refused));
    let sole = sole_in_box(&heap, &given(first.owner)).expect("alone in a box");
    assert_eq!(sole.extend(&mut heap, [more, more].into_iter()), Ok(false));
    assert_eq!((heap.data(cell), heap.words_used()), (&before[..], used));
    heap.limit_to(used + 136);
    assert_eq!(
        put_behind(&mut heap, first.owner, more),
        Some(How::Appended)
    );
    assert_eq!(
        (heap.data(cell).len(), heap.words_used()),
        (512, used + 136)
    );
    heap.limit_to(0);
    assert_eq!(
        put_behind(&mut heap, first.owner, more),
        Some(How::Appended)
    );
    let now = bits(&heap, first.owner).expect("an owner");
    assert_eq!(now.len, 24_128);
}
