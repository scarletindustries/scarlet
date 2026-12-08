//! A byte read by its place, and an append that takes its first binary and puts the other
//! behind it in its cell when it may.

use super::*;
use crate::binary;

/// The byte of what `r0` holds at what `r1` does.
fn byte_at(dst: u8) -> Ins<Reg> {
    Ins::ByteAt {
        dst: Dst(r(dst)).into(),
        bin: Src(r(0)),
        index: Src(r(1)).into(),
    }
}

/// The literal that has the three bits `101`.
fn literal() -> Value {
    let (_, [_, binary, _]) = literals();
    Value::frozen(binary)
}

/// What is in a binary of `n` bytes.
fn text(n: usize) -> Vec<u8> {
    b"abcdefg".iter().copied().cycle().take(n).collect()
}

/// A byte is read of an owner, short and long, of a slice, whether that starts on a byte or
/// not, and of a literal. Where there is no such whole byte it is -1. The binary is left as it
/// was.
#[test]
fn a_byte_is_read_where_there_is_one() {
    type Made = fn(&mut Heap) -> (Value, Vec<u8>);
    static CUT: fn(&mut Heap, u64, u64) -> (Value, Vec<u8>) = |heap, from, len| {
        let v = Value::cell(binary::from_bytes(heap, &text(300)).expect("room"));
        let b = binary::bits(heap, v).expect("a binary");
        let cut = binary::slice(heap, b, from, len).expect("room");
        heap.release(v.as_cell().expect("an owner")).expect("live");
        let bytes = binary::bits(heap, Value::cell(cut)).expect("a slice");
        let bytes = binary::bytes(heap, bytes)[..(len / 8) as usize].to_vec();
        (Value::cell(cut), bytes)
    };
    let whole: Made = |heap| {
        let cell = binary::from_bytes(heap, &text(20)).expect("room");
        (Value::cell(cell), text(20))
    };
    let long: Made = |heap| {
        let cell = binary::from_bytes(heap, &text(3000)).expect("room");
        (Value::cell(cell), text(3000))
    };
    let part: Made = |heap| {
        let cell = binary::make(heap, &text(3), 23).expect("room");
        (Value::cell(cell), text(2))
    };
    let empty: Made = |heap| (Value::cell(heap.owner(1, 0)), Vec::new());
    let of_bytes: Made = |heap| CUT(heap, 16, 161);
    let of_bits: Made = |heap| CUT(heap, 3, 161);
    let lit: Made = |_| (literal(), Vec::new());
    for made in [whole, long, part, empty, of_bytes, of_bits, lit] {
        let places = [
            0,
            1,
            2,
            3,
            7,
            8,
            19,
            20,
            21,
            2999,
            3000,
            -1,
            i64::MIN >> 13,
            1 << 49,
        ];
        for at in places {
            for dst in [0, 1, 2] {
                let want = std::cell::Cell::new(-1);
                let body = vec![int(1, at), byte_at(dst), Ins::Audit, ret(dst)];
                let given = |heap: &mut Heap| {
                    let (v, bytes) = made(heap);
                    let at = usize::try_from(at).ok();
                    let byte = at.and_then(|at| bytes.get(at));
                    want.set(byte.map_or(-1, |b| i64::from(*b)));
                    Some(v)
                };
                after_given(5, body, given, |m, got| {
                    let got = got.expect("it returns");
                    assert_eq!(got.small_int(), Some(want.get()), "{at} {dst}");
                    assert!(ended_on(&m.stack));
                    assert_eq!(m.rest.heap.live(), 0);
                });
            }
        }
    }
}

/// There is no byte where a big Int says, and what is no Int and what is no binary stop the
/// run.
#[test]
fn a_byte_is_not_read_of_what_is_no_binary() {
    let call = |v: fn(&mut Heap) -> Value, at: fn(&mut Heap) -> Value| {
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let code = function(2, 5, vec![byte_at(2), ret(2)]);
        let mut m = Machine::new(code, &mut host);
        let args = [v(&mut m.rest.heap), at(&mut m.rest.heap)];
        let got = m.calls(&code.toplevels[0], &args);
        (got, args)
    };
    let owner = |heap: &mut Heap| Value::cell(binary::from_bytes(heap, b"ab").expect("room"));
    let string = |heap: &mut Heap| Value::cell(heap.string(b"ab").expect("room"));
    let big = |heap: &mut Heap| bigint::value(heap, BigInt::from(1) << 80).expect("room");
    let low = |heap: &mut Heap| bigint::value(heap, BigInt::from(-1i64 << 60)).expect("room");
    let zero = |_: &mut Heap| Value::int(0).expect("small");
    let nil = |_: &mut Heap| Value::NIL;
    for at in [big, low] {
        assert_eq!(call(owner, at).0.map(Value::small_int), Ok(Some(-1)));
    }
    for v in [string, big, zero, nil] {
        let (got, args) = call(v, zero);
        let stop = Stop::broken(Broken::NotBinary(args[0].view()));
        assert_eq!(got.err(), Some(stop));
    }
    for at in [string, nil] {
        let (got, args) = call(owner, at);
        let stop = Stop::broken(Broken::IntOperation(args[1].view()));
        assert_eq!(got.err(), Some(stop));
    }
}

fn append(dst: u8, args: Joins<Reg, 8>) -> Ins<Reg> {
    Ins::Bits {
        dst: Dst(r(dst)).into(),
        op: BitsOp::Append,
        args,
    }
}

/// An append of `regs` in `dst` that takes the first.
fn taking(dst: u8, regs: [u8; 2]) -> Ins<Reg> {
    append(dst, Joins::taking(&regs.map(r)).expect("two"))
}

/// An append of `regs` in `dst` that looks at both.
fn looking(dst: u8, regs: [u8; 2]) -> Ins<Reg> {
    append(dst, Joins::looking(&regs.map(r)).expect("two"))
}

/// What a function makes of the binary of the first `len` bits of some text in `r0`, which
/// nothing else holds.
fn over(
    len: u64,
    body: Vec<Ins<Reg>>,
    check: impl FnOnce(&mut Machine<'_, '_>, Result<Value, Stop>),
) {
    let bytes = text(len.div_ceil(8) as usize);
    let given = |heap: &mut Heap| {
        let cell = binary::make(heap, &bytes, len).expect("room");
        Some(Value::cell(cell))
    };
    after_given(5, body, given, check);
}

/// `body`, with an audit behind each instruction.
fn audited(body: Vec<Ins<Reg>>) -> Vec<Ins<Reg>> {
    let mut out = Vec::new();
    for ins in body {
        out.extend([ins, Ins::Audit]);
    }
    out
}

/// The first `len` bits of `bytes`.
fn first_bits(bytes: &[u8], len: u64) -> Vec<bool> {
    let bit = |i: u64| bytes[(i / 8) as usize] >> (7 - i % 8) & 1 == 1;
    (0..len).map(bit).collect()
}

/// The result is an owner of the bits `want`, the frame holds nothing more, and `made` cells
/// were made.
fn ends_as(m: &mut Machine<'_, '_>, got: Result<Value, Stop>, want: &[bool], made: usize) {
    let v = *got.as_ref().expect("it returns");
    let heap = &m.rest.heap;
    assert!(heap.is(v.as_cell().expect("a cell"), Kind::Binary));
    let b = binary::bits(heap, v).expect("a binary");
    assert_eq!(b.len, want.len() as u64);
    assert_eq!(first_bits(&binary::bytes(heap, b), b.len), want);
    assert_eq!(heap.made(), made);
    the_only_cell_left(m, got);
}

/// The result goes where it is to go, over the first binary, over the other or over neither,
/// and the first's register is empty. That is so of a part with room behind the first and of
/// one with none, and of one that is a cell and one that is a literal.
#[test]
fn an_append_puts_the_other_binary_behind_the_first() {
    for len in [0, 1, 3, 8, 40, 60, 61, 62, 64, 100, 125, 126, 128, 8000] {
        // A cell has room to the end of its words, which the long one has spare ones of.
        let room = |n: u64| len > 0 && (len % 64 + n <= 64 && len % 64 > 0 || len == 8000);
        for dst in [0, 1, 2] {
            let mut want = first_bits(&text(len.div_ceil(8) as usize), len);
            let first = want.clone();
            want.extend([true, false, true]);
            let body = vec![
                constant(1, literal()),
                constant(2, Value::NIL),
                taking(dst, [0, 1]),
                ret(dst),
            ];
            let made = if room(3) { 1 } else { 2 };
            over(len, audited(body), |m, got| ends_as(m, got, &want, made));
            // The other is a cell. It is still there behind the append, unless the append goes
            // over it.
            let mut body = vec![
                constant(3, literal()),
                looking(1, [3, 3]),
                taking(dst, [0, 1]),
            ];
            if dst != 1 {
                body.push(drop_of(1));
            }
            body.push(ret(dst));
            let mut want = first;
            want.extend([true, false, true, true, false, true]);
            let made = if room(6) { 2 } else { 3 };
            over(len, audited(body), |m, got| ends_as(m, got, &want, made));
        }
    }
}

/// An Int goes behind a binary as a binary of its bits does, whatever it is and however many those are,
/// when the binary is taken and when it is only looked at. Where it goes in the binary's cell, no cell is
/// made.
#[test]
fn an_int_goes_behind_a_binary() {
    let put = |dst: u8, args| Ins::Bits {
        dst: Dst(r(dst)).into(),
        op: BitsOp::AppendInt,
        args,
    };
    let regs = [0, 1, 2].map(r);
    let takes = || Joins::taking(&regs).expect("three");
    let looks = || Joins::looking(&regs).expect("three");
    for len in [0u64, 1, 3, 8, 56, 57, 60, 64, 100, 127, 128, 8000, 16_200] {
        for n in [0i64, 1, -1, 0x5A, 300, -77, 0x0123_4567_89AB, -(1 << 49)] {
            for width in [0i64, 1, 3, 7, 8, 9, 16, 50, 63, 64, 65, 130, -4] {
                let more = u64::try_from(width).unwrap_or(0);
                let mut want = first_bits(&text(len.div_ceil(8) as usize), len);
                want.extend((0..more).rev().map(|i| n >> i.min(63) & 1 == 1));
                // A cell has room to the end of its words, which the long one has spare ones of.
                let room = len > 0 && (len % 64 + more <= 64 && len % 64 > 0 || len >= 8000);
                let fast = room && (1..=64).contains(&more);
                for dst in [0, 3] {
                    let body = vec![int(1, n), int(2, width), put(dst, takes()), ret(dst)];
                    // A binary of them is made first otherwise, which one in a box takes.
                    let made = match fast {
                        true => 1,
                        false if len == 16_200 || more == 0 => 2,
                        false => 3,
                    };
                    over(len, audited(body), |m, got| ends_as(m, got, &want, made));
                }
                let body = vec![
                    int(1, n),
                    int(2, width),
                    put(3, looks()),
                    drop_of(0),
                    ret(3),
                ];
                over(len, audited(body), |m, got| ends_as(m, got, &want, 3));
            }
        }
    }
}

/// What is no Int and what is no binary stop the run.
#[test]
fn only_an_int_goes_behind_only_a_binary() {
    let call = |args: [fn(&mut Heap) -> Value; 3]| {
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let put = Ins::Bits {
            dst: Dst(r(3)).into(),
            op: BitsOp::AppendInt,
            args: Joins::taking(&[0, 1, 2].map(r)).expect("three"),
        };
        let code = function(3, 6, vec![put, ret(3)]);
        let mut m = Machine::new(code, &mut host);
        let args = args.map(|of| of(&mut m.rest.heap));
        (m.calls(&code.toplevels[0], &args).err(), args)
    };
    let owner = |heap: &mut Heap| Value::cell(binary::from_bytes(heap, b"ab").expect("room"));
    let string = |heap: &mut Heap| Value::cell(heap.string(b"ab").expect("room"));
    let eight = |_: &mut Heap| Value::int(8).expect("small");
    let nil = |_: &mut Heap| Value::NIL;
    for first in [string, eight, nil] {
        let (stop, args) = call([first, eight, eight]);
        let why = Broken::NotBinary(args[0].view());
        assert_eq!(stop, Some(Stop::broken(why)));
    }
    for wrong in [string, nil] {
        let (stop, args) = call([owner, wrong, eight]);
        let why = Broken::IntOperation(args[1].view());
        assert_eq!(stop, Some(Stop::broken(why)));
        let (stop, args) = call([owner, eight, wrong]);
        let why = Broken::IntOperation(args[2].view());
        assert_eq!(stop, Some(Stop::broken(why)));
    }
}

/// The first's register is empty behind the append, whether a new binary was made or not, and
/// the one that the append was not put in is given up.
#[test]
fn an_append_takes_the_register() {
    for len in [32, 64, 24_000] {
        let body = vec![
            constant(1, literal()),
            taking(2, [0, 1]),
            drop_of(2),
            Ins::Audit,
            ret(1),
        ];
        over(len, body, |m, got| {
            assert_eq!(got.map(Value::bits), Ok(literal().bits()), "{len}");
            assert_eq!(m.rest.heap.live(), 0);
        });
    }
}

/// A first that something else holds is left as it was, and so is one that a slice was cut
/// from, for as long as there is a slice.
#[test]
fn a_first_with_two_holders_is_not_written_to() {
    let bits = first_bits(&text(2), 16);
    let mut longer = bits.clone();
    longer.extend([true, false, true]);
    for dst in [0, 1, 2] {
        let body = |kept| {
            vec![
                constant(1, literal()),
                mv(3, 0, false),
                taking(dst, [0, 1]),
                ret(if kept { 3 } else { dst }),
            ]
        };
        over(16, audited(body(true)), |m, got| ends_as(m, got, &bits, 2));
        over(16, audited(body(false)), |m, got| {
            ends_as(m, got, &longer, 2)
        });
        // The other holder is a slice, which is the other part too.
        for (from, len) in [(0, 16), (3, 8)] {
            let view = Ins::Bits {
                dst: Dst(r(3)).into(),
                op: BitsOp::View,
                args: Joins::looking(&[r(0), r(1), r(2)]).expect("three"),
            };
            let body = vec![
                int(1, from),
                int(2, len),
                view,
                taking(dst, [0, 3]),
                drop_of(3),
                ret(dst),
            ];
            let mut want = bits.clone();
            want.extend_from_slice(&bits[from as usize..(from + len) as usize]);
            over(16, audited(body), |m, got| ends_as(m, got, &want, 3));
        }
    }
    // The other holder may be the other part.
    let mut twice = bits.clone();
    twice.extend_from_slice(&bits);
    let body = vec![mv(3, 0, false), taking(1, [0, 3]), drop_of(3), ret(1)];
    over(16, audited(body), |m, got| ends_as(m, got, &twice, 2));
    // Once the other has given it up it is.
    let body = vec![
        constant(1, literal()),
        mv(3, 0, false),
        drop_of(3),
        taking(1, [0, 1]),
        ret(1),
    ];
    over(16, audited(body), |m, got| ends_as(m, got, &longer, 1));
}

/// A first that is a slice or a literal is copied, whatever room there is behind it.
#[test]
fn a_first_that_is_no_owner_is_not_written_to() {
    let lit = [true, false, true];
    for dst in [0, 1, 2] {
        let body = vec![
            constant(0, literal()),
            constant(1, literal()),
            taking(dst, [0, 1]),
            ret(dst),
        ];
        after(5, audited(body), |m, got| {
            ends_as(m, got, &[lit, lit].concat(), 1);
        });
        // A slice that holds the only reference to what it is of.
        let given = |heap: &mut Heap| {
            let v = Value::cell(binary::from_bytes(heap, b"abc").expect("room"));
            let b = binary::bits(heap, v).expect("a binary");
            let cut = binary::slice(heap, b, 0, 17).expect("room");
            heap.release(v.as_cell().expect("an owner")).expect("live");
            Some(Value::cell(cut))
        };
        let mut want = first_bits(b"abc", 17);
        want.extend(lit);
        let body = vec![constant(1, literal()), taking(dst, [0, 1]), ret(dst)];
        after_given(5, audited(body), given, |m, got| ends_as(m, got, &want, 3));
    }
}

/// A part of more than a word goes behind the first too, when that has room for it, and so
/// does any part behind a binary in a box, which is made longer. At the end of the arena's
/// longest cell there is a new one.
#[test]
fn a_long_append_is_in_place_while_there_is_room() {
    // A cell of 560 bits has room for 640, and one of 11,200 for 12,160.
    for (len, part, fits) in [
        (560, 80, true),
        (560, 81, false),
        (557, 83, true),
        (512, 72, false),
        (11_200, 960, true),
        (11_200, 961, false),
        (11_203, 957, true),
        (16_127, 1, true),
        (16_128, 1, false),
        (16_129, 63, true),
        (16_129, 64, true),
        (24_008, 56, true),
        (24_000, 1, true),
        (24_000, 20_000, true),
        (24_000, 0, true),
    ] {
        for dst in [0, 1, 2] {
            let [a, b] = [len, part].map(|n: u64| text(n.div_ceil(8) as usize));
            let mut want = first_bits(&a, len);
            want.extend(first_bits(&b, part));
            let body = audited(vec![taking(dst, [0, 1]), ret(dst)]);
            let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
            let code = function(2, 5, body);
            let mut m = Machine::new(code, &mut host);
            let args = [(a, len), (b, part)].map(|(bytes, len)| {
                let cell = binary::make(&mut m.rest.heap, &bytes, len);
                Value::cell(cell.expect("room"))
            });
            let got = m.calls(&code.toplevels[0], &args);
            ends_as(&mut m, got, &want, if fits { 2 } else { 3 });
        }
    }
}

/// An append of `regs` in `dst` that takes the first, of any number.
fn taking_many(dst: u8, regs: &[u8]) -> Ins<Reg> {
    let regs: Vec<Reg> = regs.iter().map(|n| r(*n)).collect();
    append(dst, Joins::taking(&regs).expect("a few"))
}

/// Several parts go behind a binary in a box and behind no other, wherever the result goes.
/// Those that a binary looks at are joined as they were.
#[test]
fn several_parts_go_behind_a_binary_in_a_box() {
    let lit = [true, false, true];
    for (len, in_box) in [
        (0u64, false),
        (3, false),
        (4000, false),
        (16_128, false),
        (16_129, true),
        (16_192, true),
        (40_001, true),
    ] {
        for dst in [0, 1, 2] {
            let mut want = first_bits(&text(len.div_ceil(8) as usize), len);
            want.extend([lit, lit, lit].concat());
            let body = vec![
                constant(1, literal()),
                constant(2, literal()),
                taking_many(dst, &[0, 1, 2, 1]),
                ret(dst),
            ];
            let made = if in_box { 1 } else { 2 };
            over(len, audited(body), |m, got| ends_as(m, got, &want, made));
            let looks = Joins::looking(&[r(0), r(1), r(1), r(1)]).expect("a few");
            let body = vec![constant(1, literal()), append(2, looks), drop_of(0), ret(2)];
            over(len, audited(body), |m, got| ends_as(m, got, &want, 2));
        }
    }
}

/// A binary in a box that something else holds, a slice among others, is left as it was.
#[test]
fn a_first_in_a_box_with_two_holders_is_not_written_to() {
    let bits = first_bits(&text(3000), 24_000);
    for parts in [&[0u8, 1][..], &[0, 1, 1], &[0, 3], &[0, 1, 3]] {
        for kept in [false, true] {
            let body = vec![
                constant(1, literal()),
                mv(3, 0, false),
                taking_many(2, parts),
                drop_of(if kept { 2 } else { 3 }),
                ret(if kept { 3 } else { 2 }),
            ];
            let mut want = bits.clone();
            for part in &parts[1..] {
                match part {
                    _ if kept => {}
                    1 => want.extend([true, false, true]),
                    _ => want.extend(&bits),
                }
            }
            over(24_000, audited(body), |m, got| ends_as(m, got, &want, 2));
        }
        let view = Ins::Bits {
            dst: Dst(r(3)).into(),
            op: BitsOp::View,
            args: Joins::looking(&[r(0), r(1), r(2)]).expect("three"),
        };
        let body = vec![
            int(1, 8),
            int(2, 16),
            view,
            constant(1, literal()),
            taking_many(2, parts),
            drop_of(3),
            ret(2),
        ];
        let mut want = bits.clone();
        for part in &parts[1..] {
            match part {
                1 => want.extend([true, false, true]),
                _ => want.extend_from_slice(&bits[8..24]),
            }
        }
        over(24_000, audited(body), |m, got| ends_as(m, got, &want, 3));
    }
}

/// A part that is no binary stops the run, and the binary in a box is as it was.
#[test]
fn a_part_that_is_no_binary_behind_a_box_stops_the_run() {
    let (_, [string, _, _]) = literals();
    let string = Value::frozen(string);
    for regs in [&[0u8, 1, 2][..], &[0, 2, 1], &[0, 2, 2, 1]] {
        let body = vec![
            constant(1, string),
            constant(2, literal()),
            taking_many(0, regs),
            ret(0),
        ];
        over(24_000, body, |m, got| {
            let stop = Stop::broken(Broken::NotBinary(string.view()));
            assert_eq!(got.err(), Some(stop));
            assert_eq!(m.rest.heap.made(), 1);
            let held = m.stack.iter().find(|v| v.as_cell().is_some());
            let held = *held.expect("the frame holds its part");
            let b = binary::bits(&m.rest.heap, held).expect("a binary");
            let bytes = binary::bytes(&m.rest.heap, b);
            assert_eq!(first_bits(&bytes, b.len), first_bits(&text(3000), 24_000));
            let cell = held.as_cell().expect("a cell");
            assert_eq!(m.rest.heap.held_by(cell), Some(1));
        });
    }
}

/// An append that the heap has no room for has made and taken nothing, and has made no box
/// longer. One that needs no room is still made.
#[test]
fn an_append_with_no_room_leaves_its_first() {
    let given = |len: u64| {
        move |heap: &mut Heap| {
            let bytes = text(len.div_ceil(8) as usize);
            let part = binary::make(heap, &bytes, len).expect("room");
            heap.limit_to(0);
            Some(Value::cell(part))
        }
    };
    for dst in [0, 1] {
        for (len, regs) in [
            (62, &[0u8, 2][..]),
            (512, &[0, 2]),
            (16_128, &[0, 2]),
            (24_000, &[0, 2]),
            (24_000, &[0, 2, 2]),
        ] {
            let body = vec![constant(2, literal()), taking_many(dst, regs), ret(dst)];
            after_given(5, body, given(len), |m, got| {
                assert_eq!(got.err(), Some(Stop::HeapFull));
                assert_eq!((m.rest.heap.made(), m.rest.heap.live()), (1, 1));
                let held = m.stack.iter().find(|v| v.as_cell().is_some());
                let held = *held.expect("the frame holds its part");
                let cell = held.as_cell().expect("a cell");
                assert_eq!(m.rest.heap.held_by(cell), Some(1));
                let b = binary::bits(&m.rest.heap, held).expect("a binary");
                assert_eq!(b.len, len);
            });
        }
        let body = vec![constant(2, literal()), taking(dst, [0, 2]), ret(dst)];
        let mut want = first_bits(&text(8), 61);
        want.extend([true, false, true]);
        after_given(5, body, given(61), |m, got| ends_as(m, got, &want, 1));
    }
}

/// A part that is no binary stops the run, and so does a first that was freed. Nothing is
/// made, and the first is as it was.
#[test]
fn a_part_that_is_no_binary_stops_the_run() {
    let (_, [string, _, _]) = literals();
    let string = Value::frozen(string);
    for dst in [0, 1, 2] {
        for len in [16, 24_000] {
            let body = vec![constant(1, string), taking(dst, [0, 1]), ret(dst)];
            over(len, body, |m, got| {
                let stop = Stop::broken(Broken::NotBinary(string.view()));
                assert_eq!(got.err(), Some(stop));
                assert_eq!(m.rest.heap.made(), 1);
                let held = m.stack.iter().find(|v| v.as_cell().is_some());
                let held = *held.expect("the frame holds its part");
                let b = binary::bits(&m.rest.heap, held).expect("a binary");
                assert_eq!(b.len, len);
            });
        }
        let body = vec![constant(1, literal()), taking(dst, [0, 1]), ret(dst)];
        let freed = |heap: &mut Heap| {
            let part = binary::from_bytes(heap, b"ab").expect("room");
            heap.release(part).expect("live");
            Some(Value::cell(part))
        };
        after_given(5, body, freed, |m, got| {
            assert!(got.is_err(), "{got:?}");
            assert_eq!(m.rest.heap.made(), 1);
        });
    }
}

/// A binary operation of `regs` in `dst`.
fn op(dst: u8, op: BitsOp, regs: &[u8]) -> Ins<Reg> {
    let regs: Vec<Reg> = regs.iter().map(|n| r(*n)).collect();
    Ins::Bits {
        dst: Dst(r(dst)).into(),
        op,
        args: Joins::looking(&regs).expect("a few"),
    }
}

/// A pattern never reads past a binary's end, and one that would stops the run.
#[test]
fn a_read_past_the_end_stops_the_run() {
    for (at, len, inside) in [
        (0, 40, true),
        (0, 41, false),
        (33, 8, false),
        (40, 1, false),
        (41, 0, false),
        (40, 0, true),
        (1 << 49, 1 << 49, false),
    ] {
        for what in [BitsOp::ReadInt, BitsOp::View] {
            let body = vec![int(1, at), int(2, len), op(3, what, &[0, 1, 2]), ret(3)];
            over(40, body, |m, got| {
                let (at, len) = (at as u64, len as u64);
                let stop = Stop::broken(Broken::ReadPastEnd { at, len, bits: 40 });
                assert_eq!(got.is_ok(), inside, "{at} {len}");
                if !inside {
                    assert_eq!(got.err(), Some(stop), "{at} {len}");
                    assert_eq!(m.rest.heap.made(), 1);
                }
            });
        }
    }
}

/// A big Int is written as its low bits at every width, whichever way it is done.
#[test]
fn a_big_int_is_written_at_any_width() {
    for n in [
        1 << 51,
        1 << 63,
        (1 << 64) - 1,
        1 << 64,
        (3 << 64) + 5,
        1i128 << 100,
    ] {
        for n in [n, -n] {
            let big = BigInt::from(n);
            for width in [0, 1, 8, 51, 63, 64, 65, 66, 127, 128, 130] {
                let want = first_bits(&binary::from_int(&big, width as u64), width as u64);
                let given = |heap: &mut Heap| bigint::value(heap, big.clone()).ok();
                let body = vec![int(1, width), op(2, BitsOp::FromInt, &[0, 1]), ret(2)];
                after_given(5, audited(body), given, |m, got| ends_as(m, got, &want, 2));
            }
        }
    }
}
