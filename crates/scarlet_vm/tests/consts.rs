//! Consts. One that is a literal is spelt where it is read, and any other is lent to what only looks at
//! it.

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

/// A const of every kind, read in a function, in a loop, in a lambda, in another const and by a
/// function that another const calls.
#[test]
fn a_const_is_what_it_is_wherever_it_is_read() {
    let src = "import scarlet/array\nimport scarlet/map\n\
        type Point {\n\tx Int\n\ty String\n}\n\
        type Shade {\n\tDark\n\tOther(n Int)\n}\n\
        const after = early() + 1\n\
        fn early() Int { small + big % 10 }\n\
        const small = -3\n\
        const big = 9000000000000000001\n\
        const less = -9000000000000000001\n\
        const half = -0.5\n\
        const zero = -0.0\n\
        const word = \"é\"\n\
        const yes = True\n\
        const dark = Dark\n\
        const none = None\n\
        const same = small\n\
        const xs = [word, \"b\", \"${small}\"]\n\
        const at = Point(big, word)\n\
        const pair = (xs, at)\n\
        const known = map::from_list([(word, xs)])\n\
        const make = Other\n\
        const add = fn(x) { x + small }\n\
        fn round(n Int, a Int) Int { if n == 0 { a } else { round(n - 1, a * small % 1000 + same) } }\n\
        fn walk(n Int, a String) String { if n == 0 { a } else { walk(n - 1, a + { xs[n % 3] or word }) } }\n\
        fn opt(s Shade) Option(Shade) { if s == dark { none } else { Some(dark) } }\n\
        pub fn main() {\n\
        \tprintln((after, small, big, less, half, zero, word, yes, dark, same))\n\
        \tprintln((xs, at, pair.1.y, pair.0[0], map::get(known, word) or [], make(2), add(1)))\n\
        \tprintln((round(5, 1), walk(7, \"\"), opt(dark), opt(make(1))))\n\
        \tprintln(array::map(xs, fn(x) { x + word + at.y + \"${big + 1}\" }))\n\
        \tprintln((big * big, less + big, half * 2.0, { if yes { word } else { \"no\" } }))\n\
        \tprintln([..xs, word])\n\tprintln(Point(..at, y: \"z\"))\n\tprintln((xs, at))\n}\n";
    let (out, counts) = run(src);
    let printed: String = out.split_whitespace().collect();
    let want = [
        "(-1,-3,9000000000000000001,-9000000000000000001,-0.5,-0.0,é,True,Dark,-3)",
        "([é,b,-3],Point{x:9000000000000000001,y:é},é,Some(é),[é,b,-3],Other(2),-2)",
        "(-426,bé-3bé-3b,None,Some(Dark))",
        "[ééé9000000000000000002,béé9000000000000000002,-3éé9000000000000000002]",
        "(81000000000000000018000000000000000001,0,-1.0,é)",
        "[é,b,-3,é]",
        "Point{x:9000000000000000001,y:z}",
        "([é,b,-3],Point{x:9000000000000000001,y:é})",
    ];
    assert_eq!(printed, want.concat());
    assert!(ran(&counts, "GetGlobalLent") > 5, "{counts:?}");
}

/// A loop that looks at a const makes no reference to it, so it has none to give up, and one that keeps it makes
/// one.
#[test]
fn a_const_is_lent_to_what_looks_at_it() {
    let ops = |turn: &str| {
        let src = format!(
            "const xs = [\"a\", \"b\"]\nconst n = 3\n\
             fn go(k Int, a Array(String)) Array(String) {{ if k == n {{ a }} else {{ go(k + 1, {turn}) }} }}\n\
             pub fn main() {{ println(go(-97, [\"c\"])) }}\n"
        );
        let (_, counts) = run(&src);
        ["GetGlobal", "GetGlobalLent", "Drop"].map(|op| ran(&counts, op))
    };
    assert_eq!(
        ops("match xs[k] {\nSome(x) -> [x]\nNone -> a\n}"),
        [0, 100, 0]
    );
    assert_eq!(ops("xs"), [100, 0, 100]);
}
