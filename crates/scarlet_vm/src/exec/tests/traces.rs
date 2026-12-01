//! Where a program that stops says that it was.

use scarlet_core::compile;

use super::*;

/// Keeps a function that names it from being put in its caller's place.
const NEVER: &str = "fn never(f b) a { never(f) }\n";

/// The heap's limit at which a run of `main` stops in a function `here`, with what the run says of
/// where it was, for every limit up to one that it runs under.
fn stops(src: &str, most: usize) -> Vec<Stopped> {
    let code = loaded(src, Audit::Never);
    let mut all = Vec::new();
    for room in 0..most {
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let mut m = Machine::new(code, &mut host);
        m.rest.heap.limit_to(room);
        match m.run() {
            Ok(_) => return all,
            Err(stopped) => all.push(stopped),
        }
    }
    panic!("it needs more than {most} words: {src}");
}

/// `src` as an entry of the REPL, whose statements are its toplevel.
fn entry(src: &str) -> &'static Checked {
    let options = compile::Options {
        role: scarlet_core::check::Role::Script,
        unused: scarlet_core::check::UnusedBindings::Ignore,
        run: false,
        ..compile::Options::program(None)
    };
    let parsed = scarlet_core::build::parse(src);
    let mut build = scarlet_core::build::Build::new(None);
    let mut sources = scarlet_core::sources::DiskSources::new();
    let result = compile::compile(&mut build, &mut sources, src, parsed, &options);
    assert!(result.success(), "{src}: {:?}", result.diagnostics());
    let program = result.into_runnable().expect("a clean compile is runnable");
    let verified = crate::checked(&program).expect("its counts balance");
    let code = crate::code::load(verified, Audit::Never);
    Box::leak(Box::new(code.expect("the program loads")))
}

/// What is done with `xs`, what makes that, of which type, and the instruction that then needs
/// room which there may not be.
const FORMS: &[(&str, &str, &str, &str)] = &[
    (
        "{ at(xs, 1) + at(xs, 2) + at(xs, 3) + at(xs, 4) + at(xs, 5) } % 7",
        "1125899906842625..1125899906842634",
        "Array(Int)",
        "ArrayGet",
    ),
    (
        "match xs[3..7] {\nOk(v) -> array::length(v)\nErr(_) -> 0\n}",
        "0..9",
        "Array(Int)",
        "ArraySlice",
    ),
    (
        "match xs[3..7] {\nOk(v) -> array::length(v) + array::length(xs)\nErr(_) -> 0\n}",
        "[1, 2, 3, 4, 5, 6, 7, 8]",
        "Array(Int)",
        "ArraySlice",
    ),
    (
        "match array::set(xs, 3, 5) {\nOk(ys) -> array::length(ys)\nErr(_) -> 0\n}",
        "0..100",
        "Array(Int)",
        "ArraySet",
    ),
    (
        "match array::set(xs, 1, 5) {\nOk(ys) -> array::length(ys) + array::length(xs)\nErr(_) -> 0\n}",
        "[1, 2, 3]",
        "Array(Int)",
        "ArraySet",
    ),
    (
        "match xs {\n[a, b, c, d, ..] -> { a + b + c + d } % 7\n_ -> 0\n}",
        "1125899906842625..1125899906842634",
        "Array(Int)",
        "ArraySplit",
    ),
    (
        "match xs {\n[a, ..rest] -> array::length(rest) + a % 5 + array::length(xs)\n_ -> 0\n}",
        "1125899906842625..1125899906842634",
        "Array(Int)",
        "ArrayUncons",
    ),
    (
        "match xs {\n[a, b, c, d, e, f, ..rest] -> { a + b + c + d + e + f } % 7 + array::length(rest)\n_ -> 0\n}",
        "1125899906842625..1125899906842634",
        "Array(Int)",
        "ArraySplitWide",
    ),
    (
        "array::length([..xs, 4])",
        "0..100",
        "Array(Int)",
        "ArrayPush",
    ),
    (
        "array::length([..xs, 4, 5])",
        "0..100",
        "Array(Int)",
        "ArrayExtend",
    ),
    (
        "array::length([..xs, ..xs])",
        "0..100",
        "Array(Int)",
        "ArrayJoin",
    ),
    ("xs + 1152921504606846976 - xs", "1", "Int", "IntAdd"),
    ("{ xs * 1125899906842623 } % 5", "999", "Int", "IntMulK"),
    (
        "string::length(\"${xs} of it\")",
        "12345678",
        "Int",
        "Concat",
    ),
    (
        "string::length(int::to_string(xs))",
        "12345678",
        "Int",
        "Builtin",
    ),
    ("match kept(R(xs, xs)) { R(a, _) -> a }", "4", "Int", "Ctor"),
    ("kept((xs, xs)).0", "4", "Int", "Tuple"),
    ("kept(fn() xs)()", "4", "Int", "Closure"),
    ("array::length(kept([xs, xs]))", "4", "Int", "Array"),
    (
        "map::size(map::set(map::new(), xs, 3))",
        "4",
        "Int",
        "MapSet",
    ),
    ("binary::bit_size(<<xs:size(24)>>)", "4", "Int", "Bits"),
];

/// Every instruction that may ask for more heap than there is says where that was, whichever of
/// them it is.
#[test]
fn a_full_heap_says_where_it_was() {
    for (form, make, ty, op) in FORMS {
        let src = format!(
            "import scarlet/array\nimport scarlet/binary\nimport scarlet/int\n\
             import scarlet/map\nimport scarlet/string\n\
             type R {{\n\tR(a Int, b Int)\n}}\n{NEVER}\
             fn big(n Int) Int {{ if 1 == 2 {{ never(big) }} else {{ n * 2251799813685248 }} }}\n\
             fn at(xs Array(Int), n Int) Int {{ match xs[n] {{\nSome(v) -> v\nNone -> 0\n}} }}\n\
             fn kept(x a) a {{ if 1 == 2 {{ never(kept) }} else {{ x }} }}\n\
             fn here(xs {ty}) Int {{ if 1 == 2 {{ never(here) }} else {{ {form} }} }}\n\
             fn calls(n Int) Int {{ if 1 == 2 {{ never(calls) }} else {{ here({make}) + n }} }}\n\
             pub fn main() {{\n\tprintln(calls(1))\n}}\n"
        );
        let code = loaded(&src, Audit::Never);
        let mut funcs = (&code.funcs).into_iter();
        let here = funcs.find(|e| e.name == "main.here").expect("it is called");
        let mut ops = code.ins[here.pc.index()..here.end.index()].iter();
        assert!(
            ops.any(|ins| ins.op().name().starts_with(op)),
            "{op} in {src}"
        );
        let all = stops(&src, 20_000);
        let mut seen = false;
        let traces: Vec<_> = all.iter().map(|s| s.trace.to_string()).collect();
        for stopped in all {
            assert_eq!(stopped.stop, Stop::HeapFull);
            let names: Vec<&str> = stopped.trace.names.iter().map(String::as_str).collect();
            assert_eq!(stopped.trace.more, 0);
            // What the stdlib's own toplevels need is no function's.
            if names.is_empty() {
                continue;
            }
            let Some(("main.main", below)) = names.split_last().map(|(l, rest)| (*l, rest)) else {
                panic!("{names:?}: {form}");
            };
            seen |= below == ["main.here", "main.calls"];
        }
        assert!(seen, "it never stops there: {form} {traces:?}");
    }
}

/// A full stack says so too. The functions past the first twenty are counted, and the toplevel
/// that none of them is, is not.
#[test]
fn a_full_stack_says_where_it_was() {
    let src = format!(
        "{NEVER}fn down(n Int) Int {{ if n == 0 {{ 0 }} else {{ 1 + down(n - 1) }} }}\n\
         fn calls(n Int) Int {{ if 1 == 2 {{ never(calls) }} else {{ down(n) + 1 }} }}\n\
         pub fn main() {{\n\tprintln(calls(100000))\n}}\n"
    );
    let code = loaded(&src, Audit::Never);
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(code, &mut host);
    m.stack_limit = 2000;
    let stopped = m.run().map(|_| ()).expect_err("it is too deep");
    assert_eq!(stopped.stop, Stop::StackFull);
    assert_eq!(
        stopped.trace.names,
        vec!["main.down".to_string(); Trace::SHOWN]
    );
    let down = (&code.funcs).into_iter().find(|e| e.name == "main.down");
    let frames = stopped.trace.more + Trace::SHOWN;
    // The last window is past the limit, so the frames end a little more than one short of it.
    let room = down.expect("a function").own.len();
    assert!(
        frames * room + WINDOW + 2 * room > 1900 && frames * room < 2000,
        "{frames}"
    );
}

/// What a toplevel calls stops in that, and the toplevel is no function. Twenty frames and the
/// toplevel under them leave none to count.
#[test]
fn a_toplevel_is_not_in_a_trace() {
    for (deep, more) in [(1, 0), (18, 0), (19, 0), (20, 1), (40, 21)] {
        let src = format!(
            "import scarlet/process\n{NEVER}\
             fn stops(n Int) Int {{ if 1 == 2 {{ never(stops) }} else {{ _ = process::self()\n n }} }}\n\
             fn down(n Int) Int {{ if n < 2 {{ stops(n) + 1 }} else {{ 1 + down(n - 1) }} }}\n\
             _ = down({deep})\n"
        );
        let code = entry(&src);
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let stopped = Machine::new(code, &mut host).run().map(|_| ());
        let trace = stopped.expect_err("it stops").trace;
        assert_eq!(trace.names.len(), (deep + 1).min(Trace::SHOWN), "{deep}");
        assert!(
            trace.names.iter().skip(1).all(|name| name == "main.down"),
            "{trace:?}"
        );
        assert_eq!((trace.names[0].as_str(), trace.more), ("main.stops", more));
    }
}

/// A mistake of the compiler or the VM says what it is and not where, and output that is closed
/// is nothing to say anything of.
#[test]
fn a_mistake_has_no_trace() {
    on_a_machine(|m| {
        for (why, traced) in [
            (Stop::broken(Broken::NoArm), false),
            (Stop::HeapFull, true),
            (Stop::StackFull, true),
            (Stop::OutputClosed, false),
            (Stop::missing(Missing::Printing), true),
        ] {
            let after = At { pc: 2, base: 0 };
            assert_eq!(Halted::at(after, why).after.is_some(), traced);
        }
        let found = m.stopped(Halted::from(DeadCell));
        assert_eq!(found, Stop::broken(Broken::DeadCell).into());
    });
}
