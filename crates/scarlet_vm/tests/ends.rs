//! Where values end: at an operand of an instruction, and where one value is several of them. Each
//! program runs with its heap checked before every instruction, and prints what it prints with a
//! value of its own for each operand.

use scarlet_vm::{Audit, OsHost, Stop};

mod common;

use common::apart;

const MAKE: &str = "import scarlet/array\n\
    import scarlet/map\n\
    import scarlet/string\n\
    type R {\n\tR(a Int, s String)\n}\n\
    type Two(a) {\n\tTwo(x a, y a)\n}\n\
    fn big(n Int) Int { n * 1152921504606846976 * 64 }\n\
    fn text(n Int) String { \"a text of ${n}\" }\n\
    fn list(n Int) Array(Int) { [big(n), n, big(n + 1)] }\n\
    fn record(n Int) R { R(big(n), text(n)) }\n\
    fn first(x a, y a) a { three(x, y, x).0 }\n\
    fn second(x a, y a) a { three(x, x, y).2 }\n\
    fn three(x a, y a, z a) (a, a, a) { (x, y, z) }\n\
    fn again(x a, y a, n Int) (a, a) { if n == 0 { (x, y) } else { again(y, x, n - 1) } }\n\
    fn thunk(f fn() b) b { f() }\n\
    fn late(x a, n Int) Array(a) { if n == 0 { [x] } else { [..late(x, n - 1), x] } }\n";

/// What makes a value, and each thing done with two of them, `$a` and `$b`.
const FORMS: &[(&str, &[&str])] = &[
    (
        "big",
        &[
            "$a + $b",
            "$a - $b",
            "$a * $b",
            "$a / $b",
            "$a % $b",
            "0 - $a",
            "$a == $b",
            "$a < $b",
            "if $a < $b { 1 } else { 2 }",
            "if $a <= $b { $a } else { $b + 1 }",
            "if $a < 5 { $b } else { 3 }",
            "if $a != $b { $a } else { 0 - $b }",
            "$a * $a + $b * $b - $a",
            "map::get(map::set(map::new(), $a, $b), $a)",
            "R(..record(3), a: $a + $b)",
        ],
    ),
    (
        "text",
        &[
            "$a + $b",
            "\"${$a}${$b}\"",
            "$a == $b",
            "string::contains($a, $b)",
            "string::length($a + $b)",
            "map::get(map::set(map::new(), $a, $b), $a)",
            "R(..record(3), s: $a + $b)",
        ],
    ),
    (
        "list",
        &[
            "[..$a, ..$b]",
            "[..$a, 4]",
            "[4, ..$a]",
            "$a == $b",
            "array::length($a)",
            "array::put($a, 1, array::length($b))",
            "array::map($a, fn(n) n + array::length($b))",
            "match $a {\n[h, ..t] -> [..t, h, ..$b]\n[] -> $b\n}",
        ],
    ),
    (
        "record",
        &[
            "$a == $b",
            "R(..$a, a: $b.a)",
            "R(..$a, s: $b.s, a: 4)",
            "$a.a + $b.a",
        ],
    ),
];

/// What is done with two values of any type.
const ANY: &[&str] = &[
    "[$a, $b]",
    "($a, $b)",
    "($a, $b, $a)",
    "Two($a, $b)",
    "Two(..Two($a, $b), y: $b)",
    "first($a, $b)",
    "second($a, $b)",
    "three($a, $b, $a)",
    "again($a, $b, 3)",
    "late($a, 3)",
    "thunk(fn() ($a, $b))",
    "[$a, ..[$b, $a]]",
    "match [$a, $b] {\n[v, ..t] -> (v, t)\n[] -> ($a, [])\n}",
];

fn run(src: &str, audit: Audit) -> Result<String, Stop> {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{src}\n{:?}", result.diagnostics());
    let program = result.into_runnable().expect("a clean compile is runnable");
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    scarlet_vm::run(&program, &mut host, audit)?;
    Ok(String::from_utf8(std::mem::take(host.out())).expect("println writes UTF-8"))
}

/// A program that does `form` with values of `make`. The operands are one value when it is `one`,
/// which is read again when `kept`, and the whole is done in a loop.
fn doing(make: &str, form: &str, one: bool, kept: bool) -> String {
    let (other, b) = match one || !form.contains("$b") {
        true => (String::new(), "x"),
        false => (format!("\tz = {make}(n)\n"), "z"),
    };
    let form = form.replace("$a", "x").replace("$b", b);
    let keep = match kept {
        true => "\tprintln(\"kept ${x}\")\n",
        false => "",
    };
    format!(
        "{MAKE}fn does(n Int) Int {{\n\tx = {make}(n)\n{other}\ty = {{ {form} }}\n\
         \tprintln(\"${{y}}\")\n{keep}\tn\n}}\n\
         fn turns(n Int) Int {{ if n == 0 {{ 0 }} else {{ turns(does(n) - 1) }} }}\n\
         pub fn main() {{\n\tprintln(turns(3))\n}}\n"
    )
}

#[test]
fn one_value_may_be_each_operand() {
    let mut done = 0;
    for (make, forms) in FORMS {
        for form in forms.iter().chain(ANY) {
            for kept in [false, true] {
                let apart_want = run(&doing(make, form, false, kept), Audit::Never);
                let want = apart_want.unwrap_or_else(|why| panic!("{form}: {why:?}"));
                for one in [false, true] {
                    let src = doing(make, form, one, kept);
                    for src in [&src, &apart(&src)] {
                        let got = run(src, Audit::EachInstruction);
                        assert_eq!(got.as_deref(), Ok(&*want), "{src}");
                    }
                    done += 1;
                }
            }
        }
    }
    assert!(done > 300, "{done}");
}

/// How many cells are live while a function runs that has worked out big Ints, none of which it
/// reads again.
#[test]
fn a_big_int_is_given_up_where_it_ends() {
    for form in ["x * x", "x - x", "x / 3", "0 - x", "x + 1", "x % 1000"] {
        let src = format!(
            "{MAKE}fn down(n Int) Int {{\n\
             \tif n == 0 {{ 0 }} else {{\n\t\tx = big(n)\n\t\ty = {form}\n\
             \t\tif y == 5 {{ 1 }} else {{ 1 + down(n - 1) }}\n\t}}\n}}\n\
             pub fn main() {{\n\tprintln(down(4000))\n}}\n"
        );
        let result = scarlet_core::compile::compile_text(&src, None);
        assert!(result.success(), "{:?}", result.diagnostics());
        let program = result.into_runnable().expect("a clean compile is runnable");
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let counts = scarlet_vm::run_counted(&program, &mut host, Audit::AtEnd).expect("it runs");
        assert_eq!(counts.cells_caught, 0);
        assert!(
            counts.heap_words < 400,
            "{form}: {} words",
            counts.heap_words
        );
    }
}

/// A stop of a program says which functions it was in, the one that was running first. One that
/// another has taken the place of is not among them, and past the first twenty they are counted.
#[test]
fn a_stop_says_where_it_was() {
    let trace = |body: &str| {
        let src = format!(
            "import scarlet/process\n\
             fn stops(n Int) Int {{\n\t_ = process::self()\n\tn\n}}\n\
             {body}\
             fn calls(n Int) Int {{ entered(n) + 1 }}\n\
             pub fn main() {{\n\tprintln(calls(3))\n}}\n"
        );
        let result = scarlet_core::compile::compile_text(&apart(&src), None);
        assert!(result.success(), "{:?}", result.diagnostics());
        let program = result.into_runnable().expect("a clean compile is runnable");
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let stopped = scarlet_vm::run(&program, &mut host, Audit::Never).expect_err("it stops");
        assert!(matches!(stopped.stop, Stop::NotBuiltYet(_)), "{stopped:?}");
        stopped.trace.to_string()
    };
    let here = trace("fn entered(n Int) Int { stops(n) + 2 }\n");
    let want = "\n  in main.stops\n  in main.entered\n  in main.calls\n  in main.main";
    assert_eq!(here, want);
    let gone = trace("fn entered(n Int) Int { stops(n) }\n");
    assert_eq!(gone, "\n  in main.stops\n  in main.calls\n  in main.main");
    let deep = "fn entered(n Int) Int { deep(200) + n }\n\
                fn deep(n Int) Int { if n == 0 { stops(n) + 1 } else { 1 + deep(n - 1) } }\n";
    let deep = trace(deep);
    assert_eq!(deep.matches("  in main.deep").count(), 19, "{deep}");
    // Two hundred and one, and the three that called.
    assert!(deep.ends_with("\n  and 185 more"), "{deep}");
}
