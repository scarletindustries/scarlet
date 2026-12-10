//! Records that are taken apart in front of a branch, and those whose fields a loop is handed. Each program prints what
//! it should with its heap checked at each instruction.

use scarlet_ir::core_ir::{LoweredFn, Origin, Program};
use scarlet_vm::{Audit, Counts, OsHost, Stop};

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

const R: &str = "type R {\n\ta Int\n\tb Int\n\tc String\n}\n";

/// A loop that makes a record for each turn makes one, to give it back.
#[test]
fn a_loop_is_handed_the_fields_of_its_record() {
    let src = format!(
        "{R}fn go(s R, k Int) R {{\n\tif k == 0 {{\n\t\ts\n\t}} else if k % 3 == 0 {{\n\t\tgo(s, k - 1)\n\t}} else {{\n\t\tgo(R(..s, a: s.a + k, b: s.b + 1), k - 1)\n\t}}\n}}\n\
         pub fn main() {{\n\tr = go(R(0, 0, \"x\"), 100)\n\tprintln(\"${{r.a}} ${{r.b}} ${{r.c}}\")\n}}\n"
    );
    let (out, counts) = run(&src);
    assert_eq!(out, "3367 67 x\n");
    let made: u64 = ["Ctor3", "Update1", "Update2"]
        .iter()
        .map(|op| ran(&counts, op))
        .sum();
    assert!(made < 4, "{:?}", counts.ops);
}

/// The names of the functions of `src` that are handed the fields of a record.
fn handed(src: &str) -> Vec<String> {
    let program = compiled(src);
    let all = (&program.fns).into_iter();
    let all = all.filter(|f| matches!(f.origin, Origin::Handed(_)));
    all.map(|f| f.name.clone()).collect()
}

/// Functions that call each other are handed them too, and may go on behind the call with what they were handed. One
/// that goes on with more is not, as its frame would be wider.
#[test]
fn a_recursion_is_handed_the_fields_of_its_record() {
    let src = format!(
        "{R}fn ping(s R, k Int) Int {{\n\tif k == 0 {{\n\t\ts.a * 1000 + s.b\n\t}} else {{\n\t\tpong(R(..s, a: s.a + k), k - 1)\n\t}}\n}}\n\
         fn pong(s R, k Int) Int {{\n\tif k == 0 {{\n\t\ts.a + s.b\n\t}} else {{\n\t\tk + ping(R(..s, b: s.b + k), k - 1)\n\t}}\n}}\n\
         fn deep(s R, k Int) R {{\n\tif k == 0 {{\n\t\ts\n\t}} else {{\n\t\tr = deep(R(..s, a: s.b, b: s.a + k), k - 1)\n\t\tR(..r, c: r.c + \"y\")\n\t}}\n}}\n\
         pub fn main() {{\n\tprintln(ping(R(0, 0, \"x\"), 10))\n\tprintln(pong(R(0, 0, \"x\"), 9))\n\tr = deep(R(0, 0, \"x\"), 6)\n\tprintln(\"${{r.a}} ${{r.b}} ${{r.c}}\")\n}}\n"
    );
    let (out, _) = run(&src);
    assert_eq!(out, "30050\n20050\n12 9 xyyyyyy\n");
    assert_eq!(handed(&src), ["ping", "pong"]);
}

/// A record that something else holds is handed on as it is, though it would be made if it were not there.
#[test]
fn a_record_in_an_array_is_handed_on() {
    let walk = |turn: &str| {
        format!(
            "{R}fn go(xs Array(R), n Int, s R) Int {{\n\tif n == 0 {{\n\t\ts.b\n\t}} else {{\n\t\tgo(xs, n - 1, {turn})\n\t}}\n}}\n\
             pub fn main() {{\n\txs = [R(1, 5, \"x\"), R(2, 6, \"y\"), R(0, 7, \"z\")]\n\tprintln(go(xs, 100, R(0, 0, \"\")))\n}}\n"
        )
    };
    let shared = walk("xs[s.a] or R(0, 0, \"\")");
    let (out, counts) = run(&shared);
    assert_eq!(out, "5\n");
    assert_eq!(handed(&shared), [""; 0]);
    let taken: u64 = ["Open3", "OpenSome3"]
        .iter()
        .map(|op| ran(&counts, op))
        .sum();
    assert!(taken < 3, "{:?}", counts.ops);
    let made = walk("R(s.b, s.a + n % 2, s.c)");
    assert_eq!(handed(&made), ["go"]);
}

/// A record that goes from call to call is updated in place, and makes no cell for each of them.
#[test]
fn a_record_that_comes_back_is_updated_in_place() {
    let src = format!(
        "import scarlet/internal\n{R}type T {{\n\tLeaf\n\tNode(l T, v Int, r T)\n}}\n\
         fn grow(n Int) T {{\n\tif n == 0 {{ Leaf }} else {{ Node(grow(n - 1), n, grow(n - 1)) }}\n}}\n\
         fn walk(t T, s R) R {{\n\tmatch t {{\n\t\tLeaf -> s\n\t\tNode(l, v, r) -> walk(r, walk(l, R(..s, a: s.a + v)))\n\t}}\n}}\n\
         fn count(n Int, s R) R {{\n\tif n == 0 {{ R(..s, a: s.a + 1) }} else {{ count(n - 1, R(..count(n - 1, s), b: n)) }}\n}}\n\
         pub fn main() {{\n\tt = grow(8)\n\tmade = internal::cells_made()\n\tr = walk(t, R(0, 0, \"x\"))\n\tc = count(8, R(0, 0, \"x\"))\n\tprintln(\"${{r.a}} ${{c.a}} ${{c.b}}\")\n\tprintln(internal::cells_made() - made < 20)\n}}\n"
    );
    let (out, _) = run(&src);
    assert_eq!(out, "502 256 1\nTrue\n");
    assert_eq!(handed(&src), [""; 0]);
}

/// A stop in a function that is handed the fields of a record says where it was as it did.
#[test]
fn a_stop_in_a_function_that_is_handed_fields_says_where_it_was() {
    let src = format!(
        "import scarlet/process\n{R}fn stops(n Int) Int {{\n\t_ = process::self()\n\tn\n}}\n\
         fn ping(s R, k Int) Int {{\n\tif k == 0 {{\n\t\tstops(s.a + s.b) * 3\n\t}} else {{\n\t\tpong(R(..s, a: s.a + k), k - 1)\n\t}}\n}}\n\
         fn pong(s R, k Int) Int {{\n\tif k == 0 {{\n\t\ts.b\n\t}} else {{\n\t\tk + ping(R(..s, b: s.b + k), k - 1)\n\t}}\n}}\n\
         pub fn main() {{ println(ping(R(0, 0, \"x\"), 6)) }}\n"
    );
    assert_eq!(handed(&src), ["ping", "pong"]);
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let stopped = scarlet_vm::run(&compiled(&src), &mut host, Audit::Never);
    let stopped = stopped.expect_err("it stops");
    assert!(matches!(stopped.stop, Stop::NotBuiltYet(_)), "{stopped:?}");
    let turns = "\n  in main.pong".repeat(3);
    let want = format!("\n  in main.stops\n  in main.ping{turns}\n  in main.main");
    assert_eq!(stopped.trace.to_string(), want);
}

/// The function is still there to be a value, and is as deep in its calls as it was.
#[test]
fn a_function_that_is_handed_fields_is_still_a_value() {
    let src = format!(
        "import scarlet/array\nimport scarlet/internal\n{R}fn go(s R, k Int) Int {{\n\tif k == 0 {{\n\t\ts.a * 100 + internal::stack_depth()\n\t}} else {{\n\t\t0 + go(R(..s, a: s.a + 1), k - 1)\n\t}}\n}}\n\
         fn with(f fn(R, Int) Int, k Int) Int {{ f(R(k, 0, \"x\"), 3) }}\n\
         pub fn main() {{\n\tprintln(go(R(0, 0, \"x\"), 5))\n\tprintln(array::map([1, 2], fn(k) with(go, k)))\n}}\n"
    );
    let (out, _) = run(&src);
    assert_eq!(out, "507\n[406, 506]\n");
}

/// A function that would have too many locals for it to be handed to calls itself as it did, though it can be
/// handed the fields by others.
#[test]
fn a_function_of_many_locals_calls_itself() {
    let of = |n: usize| {
        let lines = (1..n).map(|i| format!("\t\tx{i} = x{} * k + {i}\n", i - 1));
        let lines: String = lines.collect();
        let src = format!(
            "{R}fn go(s R, k Int) R {{\n\tif k == 0 {{\n\t\ts\n\t}} else {{\n\t\tx0 = s.a\n{lines}\t\tgo(R(..s, a: x{}, b: s.b + 1), k - 1)\n\t}}\n}}\n\
             pub fn main() {{ println(go(R(0, 0, \"x\"), 3).b) }}\n",
            n - 1
        );
        assert_eq!(run(&src).0, "3\n");
        let program = compiled(&src);
        let calls = |f: &LoweredFn| f.core.to_string().contains("tail call self(");
        let mut all = (&program.fns).into_iter().filter(|f| f.name == "go");
        let own = all.find(|f| f.origin == Origin::Source).map(calls);
        let worker = all.any(|f| matches!(f.origin, Origin::Handed(_)));
        (own, worker)
    };
    assert_eq!(of(4), (Some(false), true));
    let all: Vec<(Option<bool>, bool)> = (40..72).step_by(4).map(of).collect();
    assert!(all.contains(&(Some(true), true)), "{all:?}");
}

/// A worker updates no record that it makes. It makes the record as it is to be.
#[test]
fn a_worker_makes_no_record_to_update_it() {
    let src = include_str!("../../../benches/permute/permute.sca");
    let program = compiled(src);
    let workers = (&program.fns).into_iter();
    let workers = workers.filter(|f| matches!(f.origin, Origin::Handed(_)));
    let workers: Vec<String> = workers.map(|f| f.core.to_string()).collect();
    assert_eq!(workers.len(), 2);
    for worker in workers {
        assert!(!worker.contains("= update"), "{worker}");
    }
}
