//! Records that are taken apart in front of a branch. Each program prints what it should with its heap checked at
//! each instruction.

use scarlet_ir::core_ir::Program;
use scarlet_vm::{Audit, Counts, OsHost};

fn compiled(src: &str) -> Program {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{src}\n{:?}", result.diagnostics());
    result.into_runnable().expect("a clean compile is runnable")
}

/// What `src` prints, with the same when its heap is audited at each instruction, and its counts.
fn run(src: &str) -> (String, Counts) {
    let program = compiled(src);
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    scarlet_vm::run(&program, &mut host, Audit::EachInstruction).expect("it runs");
    let audited = std::mem::take(host.out());
    let counts = scarlet_vm::run_counted(&program, &mut host, Audit::AtEnd).expect("it runs");
    let out = String::from_utf8(std::mem::take(host.out())).expect("UTF-8");
    assert_eq!(audited, out.as_bytes(), "{src}");
    (out, counts)
}

/// How often an instruction of kind `op` ran.
fn ran(counts: &Counts, op: &str) -> u64 {
    let of = counts.ops.iter().find(|(name, _)| *name == op);
    of.map_or(0, |(_, n)| *n)
}

/// A queue in a record is cut where it is, with one new record for each element and no new array. The record has too
/// many fields for the loop to be handed them.
#[test]
fn a_queue_in_a_record_is_cut_in_place() {
    let src = "type S {\n\tq Array(Int)\n\tn Int\n\tm Int\n\ta Int\n\tb Int\n}\n\
               fn go(s S) Int {\n\tmatch s.q {\n\t\t[] -> s.n * s.m\n\t\t[x, ..rest] -> go(S(..s, q: rest, n: s.n + x))\n\t}\n}\n\
               fn up(n Int, xs Array(Int)) Array(Int) {\n\tif n == 0 { xs } else { up(n - 1, [..xs, n]) }\n}\n\
               pub fn main() { println(go(S(up(200, []), 0, 2, 3, 4))) }\n";
    let (out, counts) = run(src);
    assert_eq!(out, "40200\n");
    assert_eq!(ran(&counts, "Ctor5"), 201);
    assert_eq!(ran(&counts, "Open5"), 201);
    assert_eq!(ran(&counts, "Field"), 0);
    // It was one more for each element.
    assert!(counts.cells_made < 230, "{}", counts.cells_made);
}

/// A stack in a record is popped, and the record is taken apart once for each, in front of the question whether there
/// is something on the stack.
#[test]
fn a_stack_in_a_record_is_popped() {
    let src = "type L {\n\tE\n\tC(v Int, rest L)\n}\n\
               type S {\n\ttop L\n\tn Int\n\tbad Int\n\tname String\n\tmore Int\n}\n\
               fn pop(s S) S {\n\tmatch s.top {\n\t\tE -> S(..s, bad: s.bad + 1)\n\t\tC(v, rest) -> S(..s, top: rest, n: s.n + v)\n\t}\n}\n\
               fn pops(s S, k Int) S {\n\tif k == 0 { s } else { pops(pop(s), k - 1) }\n}\n\
               fn pile(k Int, l L) L {\n\tif k == 0 { l } else { pile(k - 1, C(k, l)) }\n}\n\
               pub fn main() {\n\ts = S(pile(100, E), 0, 0, \"s\", 0)\n\tt = pops(s, 105)\n\tprintln(\"${t.n} ${t.bad} ${t.name}\")\n\tprintln(\"${s.n} ${s.bad} ${s.name}\")\n}\n";
    let (out, counts) = run(src);
    assert_eq!(out, "5050 5 s\n0 0 s\n");
    assert_eq!(ran(&counts, "Open5"), 105);
    assert_eq!(ran(&counts, "Update1"), 0);
    // The record was read once for each in front of the branch.
    assert!(ran(&counts, "Field") < 10, "{:?}", counts.ops);
}

/// Every way that a record can be over, when something else holds it and when nothing does.
#[test]
fn a_record_is_over_on_each_way() {
    let types = "type L {\n\tE\n\tC(v Int, rest L)\n}\n\
                 type S {\n\tl L\n\tq Array(Int)\n\tn Int\n\tt String\n}\n\
                 fn say(s S) String { \"${s.l} ${s.q} ${s.n} ${s.t}\" }\n\
                 fn big(n Int) Int { n * 9007199254740993 }\n";
    let cell = [
        ("S(..s, l: rest)", "E [4, 5] 7 a"),
        ("S(..s, l: rest, n: s.n + v)", "E [4, 5] 9 a"),
        (
            "S(..s, l: C(big(v), rest))",
            "C(18014398509481986, E) [4, 5] 7 a",
        ),
        ("S(..s, l: C(v + 1, rest), q: [])", "C(3, E) [] 7 a"),
        ("S(C(v, rest), s.q, s.n, s.t)", "C(2, E) [4, 5] 7 a"),
        ("S(rest, [v], 0, \"z\")", "E [2] 0 z"),
        ("S(..s, l: s.l, n: v)", "C(2, E) [4, 5] 2 a"),
        ("S(..s, l: C(0, s.l))", "C(\n  0,\n  C(2, E)\n) [4, 5] 7 a"),
    ];
    let other = [
        "S(..s, n: s.n + 1)",
        "S(..s, n: s.n + string::length(s.t), t: \"b\")",
        "S(E, [], s.n, s.t)",
        "S(E, [], 0, \"gone\")",
        "s",
    ];
    for (cell, want) in cell {
        for other in other {
            let rest = if cell.contains("rest") { "rest" } else { "_" };
            let v = if cell.contains('v') { "v" } else { "_" };
            let src = format!(
                "import scarlet/string\n{types}\
                 fn step(s S, k Int) S {{\n\tif k > 99 {{\n\t\tstep(s, k - 1)\n\t}} else {{\n\t\tmatch s.l {{\n\t\t\tE -> {other}\n\t\t\tC({v}, {rest}) -> {cell}\n\t\t}}\n\t}}\n}}\n\
                 pub fn main() {{\n\ta = S(C(2, E), [4, 5], 7, \"a\")\n\tprintln(say(step(a, 1)))\n\tprintln(say(a))\n\tprintln(say(step(S(C(2, E), [4, 5], 7, \"a\"), 2)))\n\tprintln(string::length(say(step(S(E, [4], 7, \"a\"), 3))) > 3)\n}}\n"
            );
            let src = match src.matches("string::").count() {
                0 => src.replace("import scarlet/string\n", ""),
                _ => src,
            };
            let (out, _) = run(&src);
            let whole = "C(2, E) [4, 5] 7 a";
            assert_eq!(out, format!("{want}\n{whole}\n{want}\nTrue\n"), "{src}");
        }
    }
}
