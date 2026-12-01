//! The built-ins that put strings and binaries together, and those that read an Int.

use super::probes::{Of, all_given_up, array_of_kind, counted, registers, small};
use super::*;
use crate::binary;
use crate::code::CtorOf;
use crate::frozen::LitKind;

const REGS: [Reg; 3] = [Reg(FIRST.0), Reg(FIRST.0 + 1), Reg(FIRST.0 + 2)];

/// What `i` gives for the values that the first globals hold.
fn builtin(m: &mut Machine<'_, '_>, i: Intrinsic, args: &[Value]) -> Result<Value, Stop> {
    let held: Vec<(Reg, Value)> = REGS.into_iter().zip(args.iter().copied()).collect();
    let frame: [Value; WINDOW] = registers(&held).try_into().expect("a window");
    m.rest.builtin(i, &frame, &REGS[..args.len()])
}

/// What is put together of no parts is a literal that every program has, and no cell.
#[test]
fn a_join_of_nothing_makes_no_cell() {
    on_a_machine(|m| {
        let made = m.rest.heap.made();
        let none = Value::EMPTY_ARRAY;
        for (i, args, kind) in [
            (Intrinsic::StringJoin, &[none, none][..], LitKind::String),
            (Intrinsic::StringConcat, &[none], LitKind::String),
            (Intrinsic::BinaryConcat, &[none], LitKind::Binary),
        ] {
            let got = builtin(m, i, args).expect("room");
            let lit = got.as_frozen().expect("a literal");
            assert_eq!(lit.kind(), kind);
            let len = match kind {
                LitKind::String => text::of(&m.rest.heap, got).map(|t| t.len() as u64),
                LitKind::Binary => binary::bits(&m.rest.heap, got).map(|b| b.len),
            };
            assert_eq!(len, Some(0));
        }
        assert_eq!(m.rest.heap.made(), made);
    });
}

/// What is no array stops the run, and a range is none of strings or binaries.
#[test]
fn only_an_array_is_put_together() {
    on_a_machine(|m| {
        let heap = &mut m.rest.heap;
        let between = Value::cell(heap.string(b", ").expect("room"));
        let range = array::range(heap, 1, 4).expect("room");
        let (freed, _) = array_of_kind(heap, Of::Both(40));
        heap.release(freed.as_cell().expect("an array"))
            .expect("live");
        let (made, live) = (heap.made(), heap.live());
        for wrong in [freed, between, range, small(7), Value::NIL] {
            for (i, args) in [
                (Intrinsic::StringJoin, &[wrong, between][..]),
                (Intrinsic::StringConcat, &[wrong]),
                (Intrinsic::BinaryConcat, &[wrong]),
            ] {
                let got = builtin(m, i, args).map(Value::bits);
                let want = Stop::broken(Broken::NotAnArray(wrong.view()));
                assert_eq!(got, Err(want), "{i:?}");
            }
        }
        assert_eq!((m.rest.heap.made(), m.rest.heap.live()), (made, live));
    });
}

/// The run stops where there is no room for the Int or for its `Ok`, and then neither is
/// there.
#[test]
fn an_int_with_no_room_is_given_up() {
    let long = "9".repeat(400);
    for (digits, big) in [
        ("7", false),
        ("1125899906842623", false),
        ("1125899906842624", true),
        ("9223372036854775808", true),
        (long.as_str(), true),
        ("x", false),
    ] {
        let refused = (0..).find(|more| int_in(digits, big, *more));
        let least = if big { 3 } else { 1 };
        assert!(refused.is_some_and(|n| n > least), "{digits}: {refused:?}");
    }
}

/// Whether there was room.
fn int_in(digits: &str, big: bool, more: usize) -> bool {
    let what = format!("{digits} in {more}");
    let mut room = false;
    on_a_machine(|m| {
        let src = "pub fn main() {\n\tprintln(Ok(Err(1)))\n}\n";
        static CODE: std::sync::OnceLock<&'static Checked> = std::sync::OnceLock::new();
        m.rest.runs(CODE.get_or_init(|| loaded(src, Audit::Never)));
        let abi = m.rest.code.abi;
        m.rest.heap = Heap::new(m.rest.code.ctors.clone(), Frozen::default());
        m.rest.globals = Vec::new();
        let heap = &mut m.rest.heap;
        let text = Value::cell(heap.string(digits.as_bytes()).expect("room"));
        m.rest.globals = vec![text];
        let limit = m.rest.heap.words_used() + more;
        m.rest.heap.limit_to(limit);
        let (made, live) = (m.rest.heap.made(), m.rest.heap.live());
        match builtin(m, Intrinsic::IntFromString, &[text]) {
            Ok(got) => {
                room = true;
                let cell = got.as_cell().expect("a cell");
                let ok: CtorOf<1> = if digits == "x" { abi.err } else { abi.ok };
                assert_eq!(m.rest.heap.ctor_of(cell), Some(ok.ctor()), "{what}");
                assert_eq!(m.rest.heap.made(), made + 1 + usize::from(big), "{what}");
                m.rest.globals.push(got);
            }
            Err(stop) => {
                assert_eq!(stop, Stop::HeapFull, "{what}");
                assert_eq!(m.rest.heap.live(), live, "{what}");
            }
        }
        counted(m, &what);
        all_given_up(m, &what);
    });
    room
}
