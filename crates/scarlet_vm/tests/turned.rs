//! Loops that end in the test that they start with. Each goes round as often as it should, and runs
//! one jump where it ends and none where it goes round.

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

const OPS: [&str; 6] = ["==", "!=", "<", "<=", ">", ">="];

fn holds(op: &str, a: i128, b: i128) -> bool {
    match op {
        "==" => a == b,
        "!=" => a != b,
        "<" => a < b,
        "<=" => a <= b,
        ">" => a > b,
        _ => a >= b,
    }
}

/// How often a loop goes round that starts at `from`, takes `step` each time and goes on for as
/// long as `op` and `end` say, or until they do. It stops at 40.
fn turns(op: &str, from: i128, step: i128, end: i128, on: bool) -> i128 {
    let mut n = 0;
    while n < 40 && holds(op, from + n * step, end) == on {
        n += 1;
    }
    n
}

/// Every comparison of two Ints, small and big and on either side of where those meet, with an Int
/// that the program spells and one that it does not, and with the loop on either side of the test.
#[test]
fn a_loop_goes_round_as_often_as_its_test_says() {
    const EDGE: i128 = 1 << 50;
    let starts = [-3, 0, 5, EDGE - 3, EDGE, -EDGE - 2, -EDGE + 2, 1 << 61];
    let mut calls = String::new();
    let mut want = String::new();
    let mut fns = String::new();
    for (i, op) in OPS.into_iter().enumerate() {
        for on in [true, false] {
            let side = if on { "a" } else { "b" };
            let (yes, no) = match on {
                true => (
                    format!("go{i}{side}(x + step, step, end, n + 1)"),
                    "n".to_string(),
                ),
                false => (
                    "n".to_string(),
                    format!("go{i}{side}(x + step, step, end, n + 1)"),
                ),
            };
            fns += &format!(
                "fn go{i}{side}(x Int, step Int, end Int, n Int) Int {{\n\
                 \tif x {op} end {{ {yes} }} else {{ {no} }}\n}}\n"
            );
            for from in starts {
                for (step, end) in [
                    (1, from + 4),
                    (-1, from - 4),
                    (2, from),
                    (1, from),
                    (1, from - 1),
                ] {
                    let n = turns(op, from, step, end, on);
                    if n < 40 {
                        calls += &format!("\tprintln(go{i}{side}({from}, {step}, {end}, 0))\n");
                        want += &format!("{n}\n");
                    }
                }
            }
            // With the end spelt.
            for (j, end) in [7, EDGE - 1, -EDGE, EDGE + 5].into_iter().enumerate() {
                let (yes, no) = match on {
                    true => (
                        format!("at{i}{side}{j}(x + step, step, n + 1)"),
                        "n".to_string(),
                    ),
                    false => (
                        "n".to_string(),
                        format!("at{i}{side}{j}(x + step, step, n + 1)"),
                    ),
                };
                fns += &format!(
                    "fn at{i}{side}{j}(x Int, step Int, n Int) Int {{\n\
                     \tif x {op} {end} {{ {yes} }} else {{ {no} }}\n}}\n"
                );
                for (from, step) in [(end - 3, 1), (end + 3, -1), (end, 1), (end - 4, 2)] {
                    let n = turns(op, from, step, end, on);
                    if n < 40 {
                        calls += &format!("\tprintln(at{i}{side}{j}({from}, {step}, 0))\n");
                        want += &format!("{n}\n");
                    }
                }
            }
        }
    }
    let src = format!("{fns}pub fn main() {{\n{calls}}}\n");
    let (out, _) = run(&src);
    assert_eq!(out, want);
    assert!(want.lines().count() > 300, "{}", want.lines().count());
}

/// The same of Floats, with the two zeros.
#[test]
fn a_loop_of_floats_goes_round_as_often_as_its_test_says() {
    let mut src = String::new();
    let mut calls = String::new();
    let mut want = String::new();
    for (i, op) in OPS.into_iter().enumerate().skip(2) {
        src += &format!(
            "fn on{i}(x Float, step Float, end Float, n Int) Int {{\n\
             \tif x {op} end {{ on{i}(x + step, step, end, n + 1) }} else {{ n }}\n}}\n\
             fn until{i}(x Float, step Float, end Float, n Int) Int {{\n\
             \tif x {op} end {{ n }} else {{ until{i}(x + step, step, end, n + 1) }}\n}}\n\
             fn half{i}(x Float, step Float, n Int) Int {{\n\
             \tif x {op} 0.5 {{ half{i}(x + step, step, n + 1) }} else {{ n }}\n}}\n"
        );
        for (from, step) in [(-2, 1), (2, -1), (0, 1), (0, -1)] {
            for end in [0, 1, -1] {
                for (name, on) in [("on", true), ("until", false)] {
                    let n = turns(op, from, step, end, on);
                    if n < 40 {
                        calls += &format!("\tprintln({name}{i}({from}.0, {step}.0, {end}.0, 0))\n");
                        calls += &format!(
                            "\tprintln({name}{i}({from}.0, {step}.0, {end}.0 * -1.0 * -1.0, 0))\n"
                        );
                        want += &format!("{n}\n{n}\n");
                    }
                }
            }
            // Twice as much, so that a half is an Int.
            let n = turns(op, from * 2, step * 2, 1, true);
            if n < 40 {
                calls += &format!("\tprintln(half{i}({from}.0, {step}.0, 0))\n");
                want += &format!("{n}\n");
            }
        }
    }
    let (out, _) = run(&format!("{src}pub fn main() {{\n{calls}}}\n"));
    assert_eq!(out, want);
    assert!(want.lines().count() > 60, "{}", want.lines().count());
}

/// A list that is walked, with either of its constructors asked for first, a tree that is gone down
/// on one side, a match on a text, on a Bool and on numbers, and a loop in a loop.
#[test]
fn a_loop_goes_round_over_what_it_is_given() {
    let src = "import scarlet/array\n\
        type L {\n\tE\n\tC(h String, t L)\n}\n\
        type T {\n\tLeaf\n\tTwo(l T, v Int, r T)\n\tOne(of T)\n}\n\
        fn made(n Int, l L) L { if n == 0 { l } else { made(n - 1, C(\"s${n}\", l)) } }\n\
        fn full(l L, a String) String { match l {\n\tC(h, t) -> full(t, a + h)\n\tE -> a\n} }\n\
        fn none(l L, a Int) Int { match l {\n\tE -> a\n\tC(_, t) -> none(t, a + 1)\n} }\n\
        fn last(l L, a String) String { match l {\n\
        \tC(h, t) -> if h == \"s2\" { a } else { last(t, h) }\n\tE -> \"end\"\n} }\n\
        fn tree(n Int) T { if n == 0 { Leaf } else { if n % 3 == 0 { One(tree(n - 1)) } else { Two(tree(n - 1), n, Leaf) } } }\n\
        fn left(t T, a Int) Int { match t {\n\
        \tTwo(l, v, _) -> left(l, a * 10 + v)\n\tOne(of) -> left(of, a * 10)\n\tLeaf -> a\n} }\n\
        fn word(s String, n Int) Int { match s {\n\t\"\" -> n\n\t\"a\" -> word(\"b\", n + 1)\n\
        \t\"b\" -> word(\"cc\", n + 1)\n\t_ -> word(\"\", n + 1)\n} }\n\
        fn flip(b Bool, n Int) Int { if b { n } else { flip(n > 4, n + 1) } }\n\
        fn flop(b Bool, n Int) Int { if b { flop(n < 4, n + 1) } else { n } }\n\
        fn digits(n Int, a Int) Int { match n {\n\t0 -> a\n\t1 -> digits(0, a + 1)\n\t2 -> digits(1, a + 2)\n\
        \t3 -> digits(2, a + 3)\n\t_ -> digits(n - 1, a + 10)\n} }\n\
        fn find(xs Array(Int), k Int, i Int) Int { match xs[i] {\n\
        \tSome(x) -> if x == k { i } else { find(xs, k, i + 1) }\n\tNone -> 0 - 1\n} }\n\
        fn inner(i Int, j Int, a Int) Int { if j < i { inner(i, j + 1, a + i * j) } else { a } }\n\
        fn outer(i Int, n Int, a Int) Int { if i < n { outer(i + 1, n, inner(i, 0, a)) } else { a } }\n\
        fn early(n Int, a Int) Int {\n\
        \tif n <= 0 { a } else { if n % 7 == 3 { a * 100 } else { if n % 2 == 0 { early(n - 1, a + n) } else { early(n - 2, a - 1) } } }\n}\n\
        fn kept(l L, all Array(L)) Int { match l {\n\tC(_, t) -> kept(t, [..all, l])\n\tE -> array::length(all)\n} }\n\
        pub fn main() {\n\
        \tl = made(5, E)\n\
        \tprintln(full(l, \"\"))\n\tprintln(full(E, \"-\"))\n\tprintln(none(l, 0))\n\tprintln(last(l, \"\"))\n\
        \tprintln(left(tree(5), 0))\n\tprintln(word(\"a\", 0))\n\tprintln(flip(False, 0))\n\tprintln(flop(True, 0))\n\
        \tprintln(digits(6, 0))\n\tprintln(find([4, 5, 6], 6, 0))\n\tprintln(find([4, 5, 6], 7, 0))\n\
        \tprintln(outer(0, 6, 0))\n\tprintln(early(20, 0))\n\tprintln(early(9, 0))\n\tprintln(kept(l, []))\n}\n";
    let (out, counts) = run(src);
    let want = "s1s2s3s4s5\n-\n5\ns1\n54021\n3\n6\n5\n36\n2\n-1\n85\n1900\n-300\n5\n";
    assert_eq!(out, want);
    assert_eq!(counts.cells_live, 0);
    assert!(ran(&counts, "JumpIfTag") >= 10);
}

/// A loop of so many turns runs a jump for its end, and none for a turn.
#[test]
fn a_turn_runs_no_jump() {
    for test in [
        "if n == 0 { s } else { go(n - 1, s + n) }",
        "if n > 0 { go(n - 1, s + n) } else { s }",
    ] {
        let src = format!(
            "fn go(n Int, s Int) Int {{ {test} }}\npub fn main() {{ println(go(1000, 0)) }}\n"
        );
        let (out, counts) = run(&src);
        assert_eq!(out, "500500\n");
        assert!(ran(&counts, "Jump") <= 1, "{}", ran(&counts, "Jump"));
        let tests: u64 = counts
            .ops
            .iter()
            .filter(|(op, _)| op.starts_with("JumpUnless"))
            .map(|(_, n)| *n)
            .sum();
        assert_eq!(tests, 1001);
    }
}

/// A big Int that a loop counts with ends in each turn, whichever way its test goes.
#[test]
fn a_big_int_ends_in_each_turn() {
    for (op, step, on) in [
        ("<", "+", true),
        (">=", "+", false),
        (">", "-", true),
        ("<=", "-", false),
    ] {
        let end = if step == "+" {
            "1125899906842700"
        } else {
            "-1125899906842700"
        };
        let from = if step == "+" {
            "1125899906842600"
        } else {
            "-1125899906842600"
        };
        let round = format!("go(x {step} 1, end, n + 1)");
        let (yes, no) = if on {
            (round.as_str(), "n")
        } else {
            ("n", round.as_str())
        };
        let src = format!(
            "fn go(x Int, end Int, n Int) Int {{ if x {op} end {{ {yes} }} else {{ {no} }} }}\n\
             pub fn main() {{ println(go({from}, {end}, 0)) }}\n"
        );
        let (out, counts) = run(&src);
        // The one that is left is the big Int that the program spells.
        assert_eq!((out.as_str(), counts.cells_live), ("100\n", 1), "{src}");
        assert!(counts.heap_words < 60, "{}", counts.heap_words);
    }
}

/// A walk over an array, short and long, of Ints, of cells and a range, with nothing else that holds
/// it and with something that does, whose elements are read or not, that is left early, that keeps
/// what is left, that goes round from several places, and that asks for more than one element.
#[test]
fn a_walk_goes_round_for_each_element() {
    let src = "import scarlet/array\n\
        fn sum(xs Array(Int), a Int) Int { match xs {\n\t[x, ..t] -> sum(t, a * 3 % 1000003 + x)\n\t[] -> a\n} }\n\
        fn count(xs Array(a), n Int) Int { match xs {\n\t[] -> n\n\t[_, ..t] -> count(t, n + 1)\n} }\n\
        fn text(xs Array(String), a String) String { match xs {\n\t[x, ..t] -> text(t, a + x)\n\t[] -> a\n} }\n\
        fn find(xs Array(Int), k Int, n Int) Array(Int) { match xs {\n\
        \t[x, ..t] -> if x == k { [n, ..t] } else { find(t, k, n + 1) }\n\t[] -> [0 - n]\n} }\n\
        fn split(xs Array(Int), a Array(Int), b Array(Int)) (Array(Int), Array(Int)) { match xs {\n\
        \t[x, ..t] -> if x % 2 == 0 { split(t, [..a, x], b) } else { split(t, a, [..b, x]) }\n\t[] -> (a, b)\n} }\n\
        fn pairs(xs Array(Int), a Int) Int { match xs {\n\t[x, y, ..t] -> pairs(t, a + x * y)\n\t[x] -> a + x\n\t[] -> a\n} }\n\
        fn rests(xs Array(Int), a Int) Int { match xs {\n\t[_, ..t] -> rests(t, a + sum(t, 0) + array::length(xs))\n\t[] -> a\n} }\n\
        fn again(xs Array(Int), n Int) Int { match xs {\n\t[] -> if n == 0 { 7 } else { again([n], n - 1) }\n\t[_, ..t] -> again(t, n)\n} }\n\
        fn empty(xs Array(Int), n Int) Int { match xs {\n\t[] -> if n == 0 { 9 } else { empty(xs, n - 1) }\n\t[x, ..] -> x\n} }\n\
        pub fn main() {\n\
        \tshort = [5, 1, 4]\n\tlong = array::map(0..200, fn(x) { x * 7 % 50 })\n\
        \tprintln(sum(short, 0))\n\tprintln(sum(long, 0))\n\tprintln(sum(long, 1))\n\tprintln(sum(0..70, 0))\n\tprintln(sum([], 3))\n\
        \tprintln(sum([2000000000000000, 1], 0))\n\
        \tprintln(count(short, 0))\n\tprintln(count([\"a${short[0]}\", \"b\"], 0))\n\tprintln(count(0..33, 0))\n\
        \tprintln(text(array::map(short, fn(x) { \"<${x}>\" }), \"\"))\n\
        \tprintln(find(short, 1, 0))\n\tprintln(find(short, 9, 0))\n\tprintln(array::length(find(long, 49, 0)))\n\
        \t(a, b) = split(0..9, [], [])\n\tprintln(a)\n\tprintln(b)\n\
        \tprintln(pairs([1, 2, 3, 4, 5], 0))\n\tprintln(rests(short, 0))\n\tprintln(again([1, 2], 3))\n\tprintln(empty([], 4))\n\
        \tprintln(short)\n}\n";
    let (out, counts) = run(src);
    let want: Vec<i64> = vec![5, 1, 4];
    let sum = |xs: &[i64], a: i64| xs.iter().fold(a, |a, x| a * 3 % 1_000_003 + x);
    let long: Vec<i64> = (0..200).map(|x| x * 7 % 50).collect();
    let range: Vec<i64> = (0..70).collect();
    let at = long.iter().position(|x| *x == 49).expect("it is there");
    let lines = [
        sum(&want, 0).to_string(),
        sum(&long, 0).to_string(),
        sum(&long, 1).to_string(),
        sum(&range, 0).to_string(),
        "3".to_string(),
        sum(&[2_000_000_000_000_000, 1], 0).to_string(),
        "3\n2\n33\n<5><1><4>".to_string(),
        "[1, 4]\n[-3]".to_string(),
        (long.len() - at).to_string(),
        "[0, 2, 4, 6, 8]\n[1, 3, 5, 7]".to_string(),
        (2 + 12 + 5).to_string(),
        (sum(&[1, 4], 0) + 4 + 6).to_string(),
        "7\n9\n[5, 1, 4]".to_string(),
    ];
    let lines: Vec<&str> = lines.iter().flat_map(|l| l.lines()).collect();
    assert_eq!(out.lines().collect::<Vec<_>>(), lines);
    // The big Int that the program spells is kept.
    assert_eq!(counts.cells_live, 1);
    assert!(ran(&counts, "ArrayNext") > 700, "{counts:?}");
}

/// A walk runs one instruction for the array in each turn, and no jump.
#[test]
fn a_walk_runs_no_jump() {
    let src = "import scarlet/array\n\
        fn sum(xs Array(Int), a Int) Int { match xs {\n\t[x, ..t] -> sum(t, a + x)\n\t[] -> a\n} }\n\
        pub fn main() {\n\txs = array::map(0..1000, fn(x) { x + 1 })\n\tprintln(sum(xs, 0))\n}\n";
    let (out, counts) = run(src);
    assert_eq!(out, "500500\n");
    assert!(ran(&counts, "Jump") <= 4, "{counts:?}");
    assert!(ran(&counts, "ArrayNext") >= 1000, "{counts:?}");
}

/// How many constants a loop of 100 turns makes whose turn is `turn`, less what the same program makes when the
/// loop has none.
fn constants_made(ty: &str, turn: &str, want: &str) -> i64 {
    let made = |n: u32| {
        let src = format!(
            "import scarlet/array\ntype Shade {{\n\tDark\n\tLight\n}}\n\
             fn calls(n Int) Int {{ if n < 2 {{ n }} else {{ calls(n / 2) + calls(n / 3) }} }}\n\
             fn go(n Int, all Array({ty})) Array({ty}) {{\n\
             \tif n == 0 {{ all }} else {{ {turn} }}\n}}\n\
             fn same(xs Array({ty})) Int {{ match xs {{\n\t[x, ..t] -> {{ if x == {want} {{ 1 }} else {{ 0 }} }} + same(t)\n\t[] -> 0\n}} }}\n\
             pub fn main() {{\n\tall = go({n}, [])\n\tprintln(array::length(all))\n\tprintln(same(array::take(all, 10)) > {})\n}}\n",
            if n == 0 { -1 } else { 1 }
        );
        let (out, counts) = run(&src);
        assert_eq!(out, format!("{n}\nTrue\n"), "{src}");
        assert!(ran(&counts, "ArrayPush") >= u64::from(n), "{src}");
        i64::try_from(ran(&counts, "Const")).expect("a few")
    };
    // The ten that `same` looks at make it 20 more at the most.
    made(100) - made(0)
}

/// A loop that makes a constant in each turn makes it once, whatever it is and whatever is done with it.
#[test]
fn a_loop_makes_its_constants_once() {
    for (item, ty) in [
        ("7", "Int"),
        ("-1.5", "Float"),
        ("True", "Bool"),
        ("\"é and more\"", "String"),
        ("[]", "Array(Int)"),
        ("None", "Option(Int)"),
        ("Light", "Shade"),
        ("Nil", "Nil"),
    ] {
        let made = constants_made(ty, &format!("go(n - 1, [..all, {item}])"), item);
        assert!((1..=21).contains(&made), "{item}: {made}");
    }
}

/// A constant that a turn may be without, and one of a loop that calls, is made where it was.
#[test]
fn a_constant_of_some_turns_is_made_in_those() {
    let some = "if n % 2 == 0 { go(n - 1, [..all, True]) } else { go(n - 1, [..all, n > 50]) }";
    let made = constants_made("Bool", some, "True");
    assert!(made >= 50, "{made}");
    let calls = "go(n - 1, [..all, { if calls(n) > 0 { 7 } else { 7 } }])";
    let made = constants_made("Int", calls, "7");
    assert!(made >= 100, "{made}");
}

/// Loops whose constants have other things done to them, or are in the way of other values.
#[test]
fn a_constant_is_the_same_in_each_turn() {
    let src = "import scarlet/array\nimport scarlet/map\n\
        fn sets(n Int, xs Array(Int)) Array(Int) { if n < 0 { xs } else { sets(n - 1, array::put(xs, n, 4)) } }\n\
        fn two(n Int, xs Array(Int), ys Array(String)) (Array(Int), Array(String)) {\n\
        \tif n == 0 { (xs, ys) } else { two(n - 1, [..xs, 1, 2], [\"b\", ..ys]) }\n}\n\
        fn keys(n Int, m map::Map(String, Int)) map::Map(String, Int) {\n\
        \tif n == 0 { m } else { keys(n - 1, map::set(m, \"k\", { map::get(m, \"k\") or 0 } + n)) }\n}\n\
        fn either(n Int, xs Array(Int)) Array(Int) {\n\
        \tif n == 0 { xs } else { if n % 2 == 0 { either(n - 1, [..xs, 7]) } else { either(n - 1, [..xs, 8]) } }\n}\n\
        fn picks(n Int, last Int, xs Array(Int)) Array(Int) {\n\
        \tif n == 0 { [..xs, last] } else {\n\t\tx = if n % 3 == 0 { 5 } else { n }\n\t\tpicks(n - 1, 9, [..xs, x, last])\n\t}\n}\n\
        fn swaps(n Int, a Int, b Int) (Int, Int) { if n == 0 { (a, b) } else { swaps(n - 1, b, 3) } }\n\
        fn round(n Int, a Array(Int)) Array(Int) { match a {\n\
        \t[x, ..t] -> if x == 6 { round(n, t) } else { if n == 0 { a } else { round(n - 1, [..t, 6]) } }\n\t[] -> if n == 0 { a } else { round(n - 1, [6, n]) }\n} }\n\
        fn text(n Int, s String) String { if n == 0 { s } else { text(n - 1, s + \"ab\" + \"${n}\") } }\n\
        fn ends(n Int, xs Array(Int)) Array(Int) { if n == 0 { [..xs, 1] } else { if n == 50 { array::reverse(xs) } else { ends(n - 1, [..xs, 2]) } } }\n\
        fn closed(k Int) Int {\n\tf = fn(n, xs) { if n == 0 { array::length(xs) + k } else { f(n - 1, [..xs, 4]) } }\n\tf(10, [])\n}\n\
        pub fn main() {\n\
        \tprintln(sets(3, [0, 0, 0, 0, 0]))\n\tprintln(two(2, [], []))\n\tprintln(keys(4, map::new()))\n\
        \tprintln(either(3, []))\n\tprintln(picks(4, 0, []))\n\tprintln(swaps(1, 1, 2))\n\tprintln(swaps(5, 1, 2))\n\
        \tprintln(round(4, [1, 6, 2]))\n\tprintln(text(2, \"\"))\n\tprintln(ends(2, []))\n\tprintln(ends(0, []))\n\tprintln(array::length(ends(52, [])))\n\tprintln(closed(5))\n}\n";
    let (out, _) = run(src);
    let out: String = out.split_whitespace().collect();
    let want = "[4,4,4,4,0]([1,2,1,2],[b,b]){k:10}[8,7,8][4,0,5,9,2,9,1,9,9](2,3)(3,3)[]ab2ab1[2,2,1][1]215";
    assert_eq!(out, want);
}
