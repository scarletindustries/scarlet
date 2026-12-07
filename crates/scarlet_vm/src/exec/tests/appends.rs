//! A join that takes its first part, and puts the other behind it in its cell when it may.

use super::*;

/// A join of `regs` in `dst` that takes the first. One of two strings is an append.
fn taking(dst: u8, regs: &[u8]) -> Ins<Reg> {
    match regs {
        [first, more] => Ins::Append {
            dst: Dst(r(dst)).into(),
            first: Taken(r(*first)),
            more: Src(r(*more)),
        },
        _ => together(dst, regs),
    }
}

/// The same of any parts.
fn together(dst: u8, regs: &[u8]) -> Ins<Reg> {
    let regs: Vec<Reg> = regs.iter().map(|n| r(*n)).collect();
    Ins::Concat {
        dst: Dst(r(dst)).into(),
        parts: Joins::taking(&regs).expect("a few"),
    }
}

type Join = fn(u8, &[u8]) -> Ins<Reg>;

/// The ways to take the first of two.
const JOINS: [Join; 2] = [taking, together];

/// A join of `regs` in `dst` that looks at them all.
fn looking(dst: u8, regs: &[u8]) -> Ins<Reg> {
    let regs: Vec<Reg> = regs.iter().map(|n| r(*n)).collect();
    Ins::Concat {
        dst: Dst(r(dst)).into(),
        parts: Joins::looking(&regs).expect("a few"),
    }
}

/// The literal `"new"`, or `"newt"`.
fn literal(longer: bool) -> Value {
    let (_, [short, _, long]) = literals();
    Value::frozen(if longer { long } else { short })
}

/// What is in a string of `n` bytes.
fn text(n: usize) -> Vec<u8> {
    b"abcdefg".iter().copied().cycle().take(n).collect()
}

/// What a function makes of the string of `len` bytes in `r0`, which nothing else holds.
fn over(
    len: usize,
    body: Vec<Ins<Reg>>,
    check: impl FnOnce(&mut Machine<'_, '_>, Result<Value, Stop>),
) {
    let given = |heap: &mut Heap| Some(Value::cell(heap.string(&text(len)).expect("room")));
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

/// The result is the string `want`, the frame holds nothing more, `made` cells were made and
/// `grown` strings made longer.
fn ends_as(
    m: &mut Machine<'_, '_>,
    got: Result<Value, Stop>,
    want: &[u8],
    made: usize,
    grown: usize,
) {
    let cell = got.as_ref().expect("it returns").as_cell().expect("a cell");
    assert!(m.rest.heap.string_is(cell, want));
    assert!(text::audit(&m.rest.heap, cell));
    assert_eq!((m.rest.heap.made(), m.rest.heap.grown()), (made, grown));
    the_only_cell_left(m, got);
}

/// The result goes where it is to go, over the first part, over another or over neither, and
/// the first part's register is empty. That is so of a part with room behind the first and of
/// one with none, and of one that is a cell and one that is a literal.
#[test]
fn a_join_puts_the_other_part_behind_the_first() {
    JOINS
        .into_iter()
        .for_each(a_join_puts_the_other_part_behind_the_first_by);
}

fn a_join_puts_the_other_part_behind_the_first_by(taking: Join) {
    for (len, fits) in [
        (1, true),
        (4, true),
        (5, true),
        (6, false),
        (8, false),
        (0, true),
    ] {
        // In the cell of an empty string there is no room for anything.
        let fits = fits && len > 0;
        for dst in [0, 1, 2] {
            let mut want = text(len);
            want.extend(b"new");
            let body = vec![
                constant(1, literal(false)),
                constant(2, Value::NIL),
                taking(dst, &[0, 1]),
                ret(dst),
            ];
            over(len, audited(body), |m, got| match len {
                // The literal is all of it.
                0 => {
                    assert_eq!(got.map(Value::bits), Ok(literal(false).bits()));
                    assert_eq!((m.rest.heap.live(), m.rest.heap.grown()), (0, 0));
                }
                _ => {
                    let (made, grown) = if fits { (1, 1) } else { (2, 0) };
                    ends_as(m, got, &want, made, grown);
                }
            });
            // The other part is a cell. It is still there behind the join, unless the join
            // goes over it.
            let mut body = vec![int(3, 12), looking(1, &[3, 3]), taking(dst, &[0, 1])];
            if dst != 1 {
                body.push(drop_of(1));
            }
            body.push(ret(dst));
            let mut want = text(len);
            want.extend(b"1212");
            over(len, audited(body), |m, got| {
                let fits = fits && len <= 4;
                let (made, grown) = if fits { (2, 1) } else { (3, 0) };
                let made = if len == 0 { 2 } else { made };
                ends_as(m, got, &want, made, grown);
            });
        }
    }
}

/// The first part's register is empty behind the join, whether a new string was made or not,
/// and the string that the join was not put in is given up.
#[test]
fn a_join_takes_the_register() {
    for (len, rest) in [
        (4, &[0u8, 1][..]),
        (8, &[0, 1]),
        (3000, &[0, 1]),
        (4, &[0, 1, 1]),
    ] {
        let body = vec![
            constant(1, literal(false)),
            taking(2, rest),
            drop_of(2),
            Ins::Audit,
            ret(1),
        ];
        over(len, body, |m, got| {
            assert_eq!(got.map(Value::bits), Ok(literal(false).bits()), "{len}");
            assert_eq!(m.rest.heap.live(), 0);
        });
    }
}

/// A first part that something else holds is left as it was.
#[test]
fn a_first_part_with_two_holders_is_not_written_to() {
    JOINS
        .into_iter()
        .for_each(a_first_part_with_two_holders_is_not_written_to_by);
}

fn a_first_part_with_two_holders_is_not_written_to_by(taking: Join) {
    for dst in [0, 1, 2] {
        let body = |kept| {
            vec![
                constant(1, literal(false)),
                mv(3, 0, false),
                taking(dst, &[0, 1]),
                ret(if kept { 3 } else { dst }),
            ]
        };
        over(2, audited(body(true)), |m, got| {
            ends_as(m, got, b"ab", 2, 0)
        });
        over(2, audited(body(false)), |m, got| {
            ends_as(m, got, b"abnew", 2, 0);
        });
    }
    // The other holder may be the other part.
    let body = vec![mv(3, 0, false), taking(1, &[0, 3]), drop_of(3), ret(1)];
    over(2, audited(body), |m, got| ends_as(m, got, b"abab", 2, 0));
    // Once the other has given it up it is.
    let body = vec![
        constant(1, literal(false)),
        mv(3, 0, false),
        drop_of(3),
        taking(1, &[0, 1]),
        ret(1),
    ];
    over(2, audited(body), |m, got| ends_as(m, got, b"abnew", 1, 1));
}

/// A first part that is no cell of a string's is joined as any is: a literal, a number, and a
/// big Int, whose cell has room behind its digits.
#[test]
fn a_first_part_that_is_no_string_cell_is_not_written_to() {
    JOINS
        .into_iter()
        .for_each(a_first_part_that_is_no_string_cell_is_not_written_to_by);
}

fn a_first_part_that_is_no_string_cell_is_not_written_to_by(taking: Join) {
    for dst in [0, 1, 2] {
        let body = vec![
            constant(0, literal(true)),
            constant(1, literal(false)),
            taking(dst, &[0, 1]),
            ret(dst),
        ];
        after(5, audited(body), |m, got| ends_as(m, got, b"newtnew", 1, 0));
        let body = vec![
            int(0, 7),
            constant(1, literal(false)),
            taking(dst, &[0, 1]),
            ret(dst),
        ];
        after(5, audited(body), |m, got| ends_as(m, got, b"7new", 1, 0));
        let big: BigInt = BigInt::from(1u64 << 63) << 7;
        let want = format!("{big}new");
        let body = vec![constant(1, literal(false)), taking(dst, &[0, 1]), ret(dst)];
        let given = |heap: &mut Heap| bigint::value(heap, big.clone()).ok();
        after_given(5, audited(body), given, |m, got| {
            ends_as(m, got, want.as_bytes(), 2, 0);
        });
        // A number does not go behind a string in its cell.
        let body = vec![int(1, 7), taking(dst, &[0, 1]), ret(dst)];
        over(2, audited(body), |m, got| ends_as(m, got, b"ab7", 2, 0));
    }
}

/// A part with no bytes leaves the first as it is, and it is the result.
#[test]
fn an_empty_part_leaves_the_first_where_it_is() {
    JOINS
        .into_iter()
        .for_each(an_empty_part_leaves_the_first_where_it_is_by);
}

fn an_empty_part_leaves_the_first_where_it_is_by(taking: Join) {
    for dst in [0, 1, 2] {
        let body = vec![
            constant(1, literal(false)),
            mv(3, 0, true),
            looking(0, &[]),
            taking(dst, &[3, 0]),
            ret(dst),
        ];
        over(8, audited(body), |m, got| {
            ends_as(m, got, &text(8), 2, 0);
        });
    }
}

/// A part of more than a word goes behind the first too, when that has room for it, and so
/// does any part behind a string in a box, which is made longer. At the end of the arena's
/// longest cell there is a new one.
#[test]
fn a_long_append_is_in_place_while_there_is_room() {
    JOINS
        .into_iter()
        .for_each(a_long_append_is_in_place_while_there_is_room_by);
}

fn a_long_append_is_in_place_while_there_is_room_by(taking: Join) {
    // A cell of 70 bytes has room for 80, and one of 1,400 for 1,520.
    for (len, part, fits) in [
        (70, 10, true),
        (70, 11, false),
        (64, 9, false),
        (1400, 120, true),
        (1400, 121, false),
        (2015, 1, true),
        (2016, 1, false),
        (2017, 7, true),
        (2017, 8, true),
        (3001, 7, true),
        (3000, 1, true),
        (3000, 2500, true),
        (3000, 0, true),
    ] {
        for dst in [0, 1, 2] {
            let mut want = text(len);
            want.extend(text(part));
            let body = audited(vec![taking(dst, &[0, 1]), ret(dst)]);
            let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
            let code = function(2, 5, body);
            let mut m = Machine::new(code, &mut host);
            let args = [len, part].map(|n| m.rest.heap.string(&text(n)).expect("room"));
            let got = m.calls(&code.toplevels[0], &args.map(Value::cell));
            let (made, grown) = if fits {
                (2, usize::from(part > 0))
            } else {
                (3, 0)
            };
            ends_as(&mut m, got, &want, made, grown);
        }
    }
}

/// So do several parts, and numbers, behind a string in a box and behind no other, wherever the
/// result goes.
#[test]
fn several_parts_go_behind_a_string_in_a_box() {
    for (len, in_box) in [
        (1, false),
        (500, false),
        (2016, false),
        (2017, true),
        (4000, true),
    ] {
        for dst in [0, 1, 2, 3] {
            let body = vec![
                constant(1, literal(false)),
                int(2, -70),
                constant(3, Value::float(0.5)),
                taking(dst, &[0, 1, 2, 3, 1]),
                ret(dst),
            ];
            let mut want = text(len);
            want.extend(b"new-700.5new");
            let (made, grown) = if in_box { (1, 1) } else { (2, 0) };
            over(len, audited(body), |m, got| {
                ends_as(m, got, &want, made, grown);
            });
            // A number behind it is no string, and goes there too.
            let body = vec![int(1, 12345), taking(dst, &[0, 1]), ret(dst)];
            let mut want = text(len);
            want.extend(b"12345");
            over(len, audited(body), |m, got| {
                ends_as(m, got, &want, made, grown);
            });
        }
        // A part that is a cell is as it was.
        let body = vec![
            int(3, 12),
            looking(1, &[3, 3]),
            taking(0, &[0, 1, 3, 1]),
            drop_of(1),
            ret(0),
        ];
        let mut want = text(len);
        want.extend(b"1212121212");
        let (made, grown) = if in_box { (2, 1) } else { (3, 0) };
        over(len, audited(body), |m, got| {
            ends_as(m, got, &want, made, grown);
        });
    }
}

/// A string in a box that something else holds is left as it was, with two parts and with more.
#[test]
fn a_first_part_in_a_box_with_two_holders_is_not_written_to() {
    for parts in [&[0u8, 1][..], &[0, 1, 1], &[0, 3], &[0, 1, 3]] {
        for kept in [false, true] {
            let body = vec![
                constant(1, literal(false)),
                mv(3, 0, false),
                taking(2, parts),
                drop_of(if kept { 2 } else { 3 }),
                ret(if kept { 3 } else { 2 }),
            ];
            let mut want = text(3000);
            for part in &parts[1..] {
                match part {
                    _ if kept => {}
                    1 => want.extend(b"new"),
                    _ => want.extend(text(3000)),
                }
            }
            over(3000, audited(body), |m, got| ends_as(m, got, &want, 2, 0));
        }
    }
}

/// A join of one part, or of three, that takes its first makes the string that one that takes
/// nothing does, and gives the first up.
#[test]
fn a_join_of_one_part_or_three_gives_up_its_first() {
    for dst in [0, 1, 2] {
        let body = vec![
            constant(1, literal(false)),
            taking(dst, &[0, 1, 1]),
            ret(dst),
        ];
        over(1, audited(body), |m, got| ends_as(m, got, b"anewnew", 2, 0));
        let body = vec![taking(dst, &[0]), ret(dst)];
        over(1, audited(body), |m, got| ends_as(m, got, b"a", 1, 0));
    }
}

/// A join that the heap has no room for has made and taken nothing, and has made no box longer.
/// One that needs no room is still made.
#[test]
fn a_join_with_no_room_leaves_its_first_part() {
    JOINS
        .into_iter()
        .for_each(a_join_with_no_room_leaves_its_first_part_by);
}

fn a_join_with_no_room_leaves_its_first_part_by(taking: Join) {
    let given = |len: usize| {
        move |heap: &mut Heap| {
            let part = heap.string(&text(len)).expect("room");
            heap.limit_to(0);
            Some(Value::cell(part))
        }
    };
    for dst in [0, 1] {
        for (len, regs) in [
            (7, &[0u8, 2][..]),
            (64, &[0, 2]),
            (2016, &[0, 2]),
            (3000, &[0, 2]),
            (3000, &[0, 2, 2]),
        ] {
            let body = vec![constant(2, literal(false)), taking(dst, regs), ret(dst)];
            after_given(5, body, given(len), |m, got| {
                assert_eq!(got.err(), Some(Stop::HeapFull));
                assert_eq!((m.rest.heap.made(), m.rest.heap.live()), (1, 1));
                let held = m.stack.iter().find_map(|v| v.as_cell());
                let held = held.expect("the frame holds its part");
                assert_eq!(m.rest.heap.held_by(held), Some(1));
                assert!(m.rest.heap.string_is(held, &text(len)));
            });
        }
        let body = vec![constant(2, literal(false)), taking(dst, &[0, 2]), ret(dst)];
        after_given(5, body, given(5), |m, got| {
            ends_as(m, got, b"abcdenew", 1, 1);
        });
    }
}

/// The room that a box has already is used where the heap has none.
#[test]
fn a_longer_box_is_filled_when_the_heap_is_full() {
    let given = |heap: &mut Heap| {
        let cell = heap.string(&text(3000)).expect("room");
        assert!(heap.make_room(cell, 512));
        heap.limit_to(0);
        Some(Value::cell(cell))
    };
    for regs in [&[0u8, 2][..], &[0, 2, 2], &[0, 1], &[0, 1, 2]] {
        let body = vec![
            int(1, 9),
            constant(2, literal(false)),
            taking(0, regs),
            ret(0),
        ];
        let mut want = text(3000);
        for part in &regs[1..] {
            want.extend(if *part == 1 { &b"9"[..] } else { b"new" });
        }
        after_given(5, body, given, |m, got| ends_as(m, got, &want, 1, 1));
    }
}

/// A part that is none stops the run behind a string in a box too, which is as it was.
#[test]
fn a_part_that_is_none_behind_a_box_stops_the_run() {
    let (_, [_, binary, _]) = literals();
    let bits = Value::frozen(binary);
    for regs in [&[0u8, 1][..], &[0, 1, 2], &[0, 2, 1], &[0, 2, 2, 1]] {
        let body = vec![
            constant(1, bits),
            constant(2, literal(false)),
            taking(0, regs),
            ret(0),
        ];
        over(3000, body, |m, got| {
            let stop = Stop::missing(Missing::Join(bits.view()));
            assert_eq!(got.err(), Some(stop), "{regs:?}");
            assert_eq!((m.rest.heap.made(), m.rest.heap.grown()), (1, 0));
            let held = m.stack.iter().find_map(|v| v.as_cell());
            let held = held.expect("the frame holds its part");
            assert!(m.rest.heap.string_is(held, &text(3000)));
            assert_eq!(m.rest.heap.held_by(held), Some(1));
        });
    }
}

/// A part that is no part stops the run, and so does a first part that was freed. Nothing is
/// made, and the first part is as it was.
#[test]
fn a_part_that_is_none_stops_the_run() {
    JOINS
        .into_iter()
        .for_each(a_part_that_is_none_stops_the_run_by);
}

fn a_part_that_is_none_stops_the_run_by(taking: Join) {
    let (_, [_, binary, _]) = literals();
    let bits = Value::frozen(binary);
    for dst in [0, 1, 2] {
        let body = vec![constant(1, bits), taking(dst, &[0, 1]), ret(dst)];
        over(2, body, |m, got| {
            let stop = Stop::missing(Missing::Join(bits.view()));
            assert_eq!(got.err(), Some(stop));
            assert_eq!((m.rest.heap.made(), m.rest.heap.grown()), (1, 0));
            let held = m.stack.iter().find_map(|v| v.as_cell());
            let held = held.expect("the frame holds its part");
            assert!(m.rest.heap.string_is(held, b"ab"));
            assert_eq!(m.rest.heap.held_by(held), Some(1));
        });
        let body = vec![constant(1, literal(false)), taking(dst, &[0, 1]), ret(dst)];
        let freed = |heap: &mut Heap| {
            let part = heap.string(b"ab").expect("room");
            heap.release(part).expect("live");
            Some(Value::cell(part))
        };
        after_given(5, body, freed, |m, got| {
            assert!(got.is_err(), "{got:?}");
            assert_eq!((m.rest.heap.made(), m.rest.heap.grown()), (1, 0));
        });
    }
}

/// An append may be put over what ends there, which is most often its other part. That is given up,
/// whoever else holds it, and whatever it holds.
#[test]
fn an_append_gives_up_what_it_is_put_over() {
    // What is over, as it is in `r1`, what it leaves live beside the result, and how many cells
    // are made in all.
    let over = |first: u8, more: u8| Ins::Append {
        dst: AnyDst {
            reg: r(1),
            over: true,
        },
        first: Taken(r(first)),
        more: Src(r(more)),
    };
    for (len, made, grown) in [(2, 0, 1), (7, 1, 0), (9, 0, 1), (16, 1, 0), (3000, 0, 1)] {
        let mut want = text(len);
        // The other part, in a cell that nothing else holds.
        want.extend(b"12");
        let body = vec![
            int(3, 1),
            int(4, 2),
            looking(1, &[3, 4]),
            over(0, 1),
            ret(1),
        ];
        super::appends::over(len, audited(body), |m, got| {
            ends_as(m, got, &want, 2 + made, grown);
        });
        // The same, when something else holds that too.
        let body = vec![
            int(3, 1),
            int(4, 2),
            looking(1, &[3, 4]),
            mv(2, 1, false),
            over(0, 1),
            drop_of(2),
            ret(1),
        ];
        super::appends::over(len, audited(body), |m, got| {
            ends_as(m, got, &want, 2 + made, grown);
        });
        // A cell that holds another, of which neither is a part.
        let body = vec![
            int(3, 1),
            int(4, 2),
            looking(2, &[3, 4]),
            mv(3, 2, false),
            Ins::Tuple2 {
                dst: Dst(r(1)),
                elements: [Taken(r(3)), Taken(r(4))],
            },
            over(0, 2),
            drop_of(2),
            ret(1),
        ];
        super::appends::over(len, audited(body), |m, got| {
            ends_as(m, got, &want, 3 + made, grown);
        });
    }
    // The cell of a join of nothing has room.
    let body = vec![
        looking(0, &[]),
        int(3, 1),
        int(4, 2),
        looking(1, &[3, 4]),
        over(0, 1),
        ret(1),
    ];
    after(5, audited(body), |m, got| ends_as(m, got, b"12", 2, 1));
}
