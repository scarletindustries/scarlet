//! What a jump goes to is in its place. Each program prints what it should with its heap checked at each
//! instruction, and runs fewer jumps than it has ways that come together.

use scarlet_vm::{Audit, Counts, OsHost};

/// What `src` prints, with the same when its heap is audited at each instruction, and its counts.
fn run(src: &str) -> (String, Counts) {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{src}\n{:?}", result.diagnostics());
    let program = result.into_runnable().expect("a clean compile is runnable");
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

/// The leaves of a tree are counted. What a branch gives is added to what the other gives, and a
/// constant is in that addition.
#[test]
fn a_sum_behind_a_branch_holds_its_constant() {
    let src = "type T {\n\tLeaf\n\tNode(l T, r T)\n}\n\
               fn make(n Int) T { if n == 0 { Leaf } else { Node(make(n - 1), make(n - 1)) } }\n\
               fn count(t T) Int {\n\tmatch t {\n\t\tLeaf -> 1\n\t\tNode(l, r) -> 1 + count(l) + count(r)\n\t}\n}\n\
               pub fn main() { println(count(make(8))) }\n";
    let (out, counts) = run(src);
    assert_eq!(out, "511\n");
    // Half of the leaves are added so, and half of the jumps are gone.
    let all = ["IntAdd", "IntAddK", "Jump"].map(|op| ran(&counts, op));
    assert_eq!(all, [127, 383, 256], "{:?}", counts.ops);
}

/// What two ways go on with, whatever it is.
#[test]
fn ways_that_come_together_go_on() {
    let colour =
        "match x {\n\t\tRed -> s + \"r\"\n\t\tBlue -> s + \"b\"\n\t\tOther(k) -> \"${s}${k}\"\n\t}";
    let first = "match x {\n\t\t[] -> s\n\t\t[k, ..] -> \"${s}${k}\"\n\t}";
    for (yes, no, rest, want) in [
        ("1", "n", "\"${s}${x + n}\"", "147108442\n"),
        ("n - 1", "5", "\"${s}${x - n}\"", "-2-101-134\n"),
        (
            "\"a\"",
            "\"b${n}\"",
            "if x == \"a\" { x + s } else { s + x }",
            "aab7b5b4b2b1\n",
        ),
        ("[n]", "[]", first, "63\n"),
        (
            "Red",
            "if n > 4 { Blue } else { Other(n) }",
            colour,
            "brb4r21\n",
        ),
        (
            "n > 4",
            "n < 3",
            "if x { s + \"y\" } else { s + \"n\" }",
            "nynnnyy\n",
        ),
        (
            "(n, s)",
            "(0, \"z\" + s)",
            "\"${x.1}${x.0}\"",
            "zzzzz0600300\n",
        ),
    ] {
        let src = format!(
            "type C {{\n\tRed\n\tBlue\n\tOther(n Int)\n}}\n\
             fn step(n Int, s String) String {{\n\
             \tx = if n % 3 == 0 {{ {yes} }} else {{ {no} }}\n\t{rest}\n}}\n\
             fn go(n Int, s String) String {{ if n == 0 {{ s }} else {{ go(n - 1, step(n, s)) }} }}\n\
             pub fn main() {{ println(go(7, \"\")) }}\n"
        );
        assert_eq!(run(&src).0, want, "{src}");
    }
}

/// A constant that one way gives a sum is in a register where another way leaves a string, which the return
/// behind both gives up.
#[test]
fn a_string_is_given_up_where_another_way_has_a_constant() {
    for (op, sum, want) in [
        ('+', "acc + p", "4 39 54 315\n"),
        ('+', "p + acc", "4 39 54 315\n"),
        ('-', "acc - p", "4 -15 -6 245\n"),
        ('-', "p - acc", "4 15 6 -245\n"),
        ('+', "p + p", "4 54 60 70\n"),
    ] {
        let src = format!(
            "import scarlet/string\n\
             fn mk(n Int) String {{ if n > 100 {{ mk(n - 7) }} else {{ \"a${{n}}\" }} }}\n\
             fn f(n Int, acc Int) Int {{\n\
             \ty = if n > 2 {{\n\
             \t\tp = if n > 5 {{ 5 }} else {{ n * n }}\n\
             \t\t{sum}\n\
             \t}} else {{\n\
             \t\ts = mk(n)\n\
             \t\tif acc > 10 {{ acc * string::length(s) }} else {{ acc * 2 }}\n\
             \t}}\n\
             \ty * n\n}}\n\
             pub fn main() {{ println(\"${{f(1, 2)}} ${{f(3, 4)}} ${{f(6, 4)}} ${{f(7, 40)}}\") }}\n"
        );
        assert_eq!(run(&src).0, want, "{op} {src}");
    }
}

/// A constant that each turn of a loop makes behind ways that come together is still made once.
#[test]
fn a_loop_makes_its_constant_once() {
    // How many are made in all, with the ones that only some turns make.
    for (other, next, put, most) in [("k", "n - 1", "at", 20), ("2", "n - at", "n", 520)] {
        let src = format!(
            "import scarlet/array\n\
             fn go(n Int, k Int, xs Array(String), s String) Array(String) {{\n\
             \tif n <= 0 {{ [s, ..xs] }} else {{\n\
             \t\tat = if n < k {{ n }} else {{ {other} }}\n\
             \t\tgo({next}, k, array::put(xs, {put}, \"x\"), s)\n\t}}\n}}\n\
             pub fn main() {{ println(go(1000, 1, [\"a\", \"b\"], \"s\") |> array::length) }}\n"
        );
        let (out, counts) = run(&src);
        assert_eq!(out, "3\n");
        let made = ran(&counts, "Const");
        assert!(made < most, "{made} {src}");
    }
}
