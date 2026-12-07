//! Loops over an array that is written out where they are called, and lambdas that are made of
//! others. The compiler puts the loop and the lambdas there. These run programs end to end, and
//! check that nothing a program can ask tells.

use scarlet_core::core_ir::{FuncIdx, Program, Rule};
use scarlet_vm::{Audit, OsHost, Stop};

mod common;

fn compile(src: &str) -> Program {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{:?}", result.diagnostics());
    result.into_runnable().expect("a clean compile is runnable")
}

fn run(src: &str, audit: Audit) -> Result<String, Stop> {
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    scarlet_vm::run(&compile(src), &mut host, audit)?;
    Ok(String::from_utf8(std::mem::take(host.out())).expect("println writes UTF-8"))
}

/// How often a turn of a loop was put in a function of `src`.
fn turns(src: &str) -> u32 {
    let program = compile(src);
    let fns = (&program.fns).into_iter();
    fns.map(|f| f.simplified.times(Rule::Unrolled)).sum()
}

/// `src` prints `want`, as it is, where loops are unrolled, and with no function in the place of a
/// call of it.
fn prints(src: &str, want: &str) {
    assert!(turns(src) > 0, "{src}");
    for src in [src, &common::apart(src)] {
        for audit in [Audit::AtEnd, Audit::EachInstruction] {
            assert_eq!(run(src, audit).as_deref(), Ok(want), "{src}");
        }
    }
}

/// `show(n)` says that it was called, and gives `n`. `host` is called twice.
fn with_host(body: &str) -> String {
    format!(
        "import scarlet/array\n\
         fn show(n Int) Int {{\n\tprintln(\"${{n}}\")\n\tn\n}}\n\
         fn pad(n Int) Int {{ show(n - n) + show(n - n + 1) }}\n\
         fn host(a Int, b Int) Int {{\n\t_ = pad(a) + pad(b) + pad(a + b)\n{body}}}\n\
         pub fn main() {{\n\tprintln(\"= ${{host(5, 6)}}\")\n\tprintln(\"= ${{host(7, 5)}}\")\n}}\n"
    )
}

/// What `with_host` prints, where `host` prints `first` and gives `one`, and then `second` and `two`.
fn printed(first: &[i64], one: i64, second: &[i64], two: i64) -> String {
    let show = |all: &[i64], last: i64| {
        let pad = [0, 1].repeat(3);
        let lines: String = pad.iter().chain(all).map(|n| format!("{n}\n")).collect();
        lines + &format!("= {last}\n")
    };
    show(first, one) + &show(second, two)
}

/// The elements are worked out in front of the loop, each once, and then each turn.
#[test]
fn what_is_done_is_done_in_its_order() {
    let fold = with_host(
        "\tv = array::fold([show(a), show(b + 10), show(20)], show(30), fn(s, x) s + show(x * 100))\n\
         \tv + 1\n",
    );
    let want = printed(
        &[5, 16, 20, 30, 500, 1600, 2000],
        4131,
        &[7, 15, 20, 30, 700, 1500, 2000],
        4231,
    );
    prints(&fold, &want);
    let map = with_host(
        "\tv = array::map([show(a), show(b)], fn(x) show(x + 1))\n\tx = v[1] or 0\n\tx + 1\n",
    );
    prints(&map, &printed(&[5, 6, 6, 7], 8, &[7, 5, 8, 6], 7));
    let none = with_host("\tv = array::fold([], show(a), fn(s, x) s + show(x))\n\tv + b\n");
    prints(&none, &printed(&[5], 11, &[7], 12));
}

/// A loop that stops early does so, and an element that it never comes to is worked out all the same.
#[test]
fn a_loop_stops_where_it_did() {
    let any = with_host(
        "\tv = if array::any([show(a), show(b), show(9)], fn(x) show(x * 10) == 60) { 1 } else { 2 }\n\
         \tv + a\n",
    );
    let want = printed(&[5, 6, 9, 50, 60], 6, &[7, 5, 9, 70, 50, 90], 9);
    prints(&any, &want);
    let find = with_host("\tv = array::find([show(a), show(b)], fn(x) x == 5) or 0\n\tv + 1\n");
    prints(&find, &printed(&[5, 6], 6, &[7, 5], 6));
    // Two loops, one in each turn of the other.
    let nested = with_host(
        "\tv = array::fold([a, b], 0, fn(s, x) s + array::fold([x, 1], 0, fn(t, y) t + show(y)))\n\
         \tv + 0\n",
    );
    prints(&nested, &printed(&[5, 1, 6, 1], 13, &[7, 1, 5, 1], 14));
}

/// Whatever the elements are, and whatever is done with them.
#[test]
fn the_elements_are_any_values() {
    let decls = "type P {\n\tn Int\n\ts String\n}\n\
         fn walk(xs Array(P), acc Array(P)) Array(P) {\n\
         \tmatch xs {\n\t\t[] -> acc\n\t\t[h, ..t] -> walk(t, [P(..h, n: h.n + 1), ..acc])\n\t}\n}\n";
    let records = with_host(
        "\tp = P(a, \"p\")\n\
         \tv = walk([p, P(b, \"${a}\"), p], [])\n\
         \tprintln(\"${v}\")\n\tp.n + array::length(v)\n",
    );
    let src = records.replace("fn show", &format!("{decls}fn show"));
    let shown = |a: i64, b: i64| {
        let p = format!("  P{{ n: {}, s: p }}", a + 1);
        format!("[\n{p},\n  P{{ n: {}, s: {a} }},\n{p}\n]", b + 1)
    };
    let pad = "0\n1\n0\n1\n0\n1\n";
    let want = format!("{pad}{}\n= 8\n{pad}{}\n= 10\n", shown(5, 6), shown(7, 5));
    prints(&src, &want);
    // Big Ints, which are cells.
    let big = with_host(
        "\tv = array::fold([a * 1000000000000000000, b, 3], 1, fn(s, x) s * x)\n\tv % 1000007\n",
    );
    let of = |a: i128, b: i128| (a * 1_000_000_000_000_000_000 * b * 3 % 1_000_007) as i64;
    prints(&big, &printed(&[], of(5, 6), &[], of(7, 5)));
    // Arrays, each with one of which something is made in place.
    let arrays = with_host(
        "\tv = array::fold([[a, b], [b]], [], fn(s, x) [..s, ..[..x, 1]])\n\
         \tprintln(\"${v}\")\n\tarray::length(v)\n",
    );
    let want = format!("{pad}[5, 6, 1, 6, 1]\n= 5\n{pad}[7, 5, 1, 5, 1]\n= 5\n");
    prints(&arrays, &want);
}

/// Lambdas that are made of the elements, and called.
#[test]
fn lambdas_are_composed() {
    for n in 1..=8 {
        let steps: Vec<String> = (0..n)
            .map(|i| match i % 3 {
                0 => format!("plus(a + {i})"),
                1 => "fn(x) x * b".to_string(),
                _ => format!("fn(x) x - {i}"),
            })
            .collect();
        let src = with_host(&format!(
            "\tp = array::fold([{}], fn(x) x, fn(f, g) fn(x) g(f(x)))\n\
             \tv = array::map([a, 2, b], p)\n\tprintln(\"${{v}}\")\n\tp(3)\n",
            steps.join(", ")
        ));
        let src = src.replace(
            "fn show",
            "fn plus(k Int) fn(Int) Int {\n\tfn(x) x + k\n}\nfn show",
        );
        let of = |a: i64, b: i64, x: i64| {
            (0..n).fold(x, |x, i| match i % 3 {
                0 => x + a + i,
                1 => x * b,
                _ => x - i,
            })
        };
        let said = |a, b| {
            let [x, y, z] = [a, 2, b].map(|x| of(a, b, x));
            format!("0\n1\n0\n1\n0\n1\n[{x}, {y}, {z}]\n= {}\n", of(a, b, 3))
        };
        prints(&src, &(said(5, 6) + &said(7, 5)));
    }
}

/// A call of a loop over a written-out array makes no cell.
#[test]
fn the_array_is_not_made() {
    let src = "import scarlet/array\nimport scarlet/internal\n\
         fn go(n Int, acc Int) Int {\n\
         \tif n == 0 {\n\t\tacc\n\t} else {\n\
         \t\tv = array::fold([n, acc, 3], 0, fn(s, x) { { s + x } % 1000 })\n\
         \t\tp = array::fold([fn(x Int) x + n, fn(x) x * 2], fn(x) x, fn(f, g) fn(x) g(f(x)))\n\
         \t\tgo(n - 1, p(v) % 1000)\n\t}\n}\n\
         pub fn main() {\n\tmade = internal::cells_made()\n\tv = go(100, 1)\n\
         \tprintln(internal::cells_made() - made)\n\tprintln(v)\n}\n";
    let v = (1..=100)
        .rev()
        .fold(1, |acc, n| ((n + acc + 3) % 1000 + n) * 2 % 1000);
    assert!(turns(src) > 0);
    assert_eq!(run(src, Audit::EachInstruction), Ok(format!("0\n{v}\n")));
}

/// A stop in a turn says that it was in the loop, by the name of the copy that would have been
/// called.
#[test]
fn a_stop_in_a_turn_says_where_it_was() {
    let trace = |body: &str| {
        let src = format!(
            "import scarlet/array\nimport scarlet/process\n\
             fn stops(n Int) Int {{\n\t_ = process::self()\n\tn\n}}\n\
             fn walk(xs Array(Int), acc Int) Int {{\n\
             \tmatch xs {{\n\t\t[] -> acc\n\t\t[h, ..t] -> walk(t, acc + stops(h))\n\t}}\n}}\n\
             fn never(f b) a {{ never(f) }}\n\
             fn host(a Int, b Int) Int {{\n\
             \tif a < 0 {{\n\t\tnever(host)\n\t}} else {{\n\t\tv = {body}\n\t\tv + b\n\t}}\n}}\n\
             pub fn main() {{\n\t_ = walk\n\tprintln(host(3, 4))\n}}\n"
        );
        assert!(turns(&src) > 0, "{src}");
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let program = compile(&src);
        let stopped = scarlet_vm::run(&program, &mut host, Audit::Never).expect_err("it stops");
        assert!(matches!(stopped.stop, Stop::NotBuiltYet(_)), "{stopped:?}");
        stopped.trace.to_string()
    };
    let of = |inner: &str| format!("\n  in main.stops{inner}\n  in main.host\n  in main.main");
    let fold = trace("array::fold([a, b], 0, fn(s, x) s + stops(x))");
    assert_eq!(fold, of("\n  in main.fold[fn]"));
    let walk = trace("walk([a, b], 0)");
    assert_eq!(walk, of("\n  in main.walk"));
    let map = trace("array::length(array::map([a, b], fn(x) stops(x) + 1))");
    assert_eq!(map, of("\n  in main.map_onto[fn]"));
}

/// A recursion through a loop, which holds the elements that are left in each frame.
#[test]
fn a_recursion_goes_through_a_loop() {
    let src = "import scarlet/array\n\
         fn walk(n Int, m Int) Int {\n\
         \tif n <= 0 {\n\t\tm\n\t} else {\n\
         \t\ts = array::fold([n - 1, n - 3, m - m, 0 - n], 0, fn(s, x) s + walk(x, m) * 3)\n\
         \t\t{ s + n } % 1007\n\t}\n}\n\
         pub fn main() {\n\tprintln(walk(9, 2))\n}\n";
    fn walk(n: i64, m: i64) -> i64 {
        if n <= 0 {
            return m;
        }
        let of = [n - 1, n - 3, 0, -n].map(|x| walk(x, m) * 3);
        (of.iter().sum::<i64>() + n) % 1007
    }
    prints(src, &format!("{}\n", walk(9, 2)));
}

/// A function that holds too much with a loop in it calls the loop, and has everything else in it
/// that it would have.
#[test]
fn a_function_that_holds_too_much_calls_the_loop() {
    let host = |held: usize| {
        let each: String = (0..held)
            .map(|i| format!("\t\tv{i} = g(x, {i})\n"))
            .collect();
        let sum: Vec<String> = (0..held).rev().map(|i| format!("v{i}")).collect();
        let src = format!(
            "import scarlet/array\n\
             fn never(f b) a {{ never(f) }}\n\
             fn g(a Int, b Int) Int {{ if a == 0 - 7 {{ never(g) }} else {{ a + b }} }}\n\
             fn once(v Int) Int {{\n\tp = g(v, 1)\n\tq = g(v, 2)\n\tr = g(v, 3)\n\ts = g(v, 4)\n\
             \tt = g(v, 5)\n\tu = g(v, 6)\n\tw = g(v, 7)\n\tz = g(v, 8)\n\tz + w + u + t + s + r + q + p\n}}\n\
             fn host(a Int, b Int) Int {{\n\
             \tv = array::fold([a, b], 0, fn(s, x) {{\n{each}\t\ts + {}\n\t}})\n\tonce(v) + 1\n}}\n\
             pub fn main() {{\n\tprintln(host(1, 2) + host(3, 4))\n}}\n",
            sum.join(" + ")
        );
        let program = compile(&src);
        let named = |name: &str| {
            let mut all = (0..).map(FuncIdx).zip(&program.fns);
            all.find(|(_, f)| f.module == "main" && f.name == name)
                .expect("it is there")
        };
        let (_, host) = named("host");
        assert!(host.holds.contains(&named("once").0), "{held}");
        host.simplified.times(Rule::Unrolled)
    };
    assert_eq!((host(8), host(20)), (3, 0));
}

/// One that holds too much for a copy that has deep lambdas in it calls one that has fewer, and has
/// everything else in it too.
#[test]
fn a_function_that_holds_too_much_calls_a_copy_for_fewer_lambdas() {
    let deep = |captured: usize| {
        let mut lambdas = String::new();
        for f in 0..6 {
            // The first three lambdas capture many values, and the last three one.
            let values: Vec<String> = (0..if f < 3 { captured } else { 1 })
                .map(|i| format!("k{f}_{i}"))
                .collect();
            for k in &values {
                lambdas += &format!("\t{k} = g(a, b)\n");
            }
            let inner = match f {
                0 => "x".to_string(),
                _ => format!("f{}(x)", f - 1),
            };
            lambdas += &format!("\tf{f} = fn(x Int) {inner} + {}\n", values.join(" + "));
        }
        // More than is held by what makes a lambda.
        let held: String = (0..13).map(|i| format!("\tv{i} = g(v, {i})\n")).collect();
        let sum: Vec<String> = (0..13).rev().map(|i| format!("v{i}")).collect();
        let src = format!(
            "import scarlet/array\n\
             fn never(f b) a {{ never(f) }}\n\
             fn g(a Int, b Int) Int {{ if a == 0 - 7 {{ never(g) }} else {{ a + b }} }}\n\
             fn once(v Int) Int {{\n{held}\t{}\n}}\n\
             fn host(a Int, b Int) Int {{\n{lambdas}\
             \tv = array::length(array::map(0..b, f5))\n\tonce(v) + 1\n}}\n\
             pub fn main() {{\n\tprintln(host(1, 2) + host(3, 4))\n}}\n",
            sum.join(" + ")
        );
        let program = compile(&src);
        let mut all = (0..).map(FuncIdx).zip(&program.fns);
        let mut named = |name: &str| all.find(|(_, f)| f.module == "main" && f.name == name);
        let (once, _) = named("once").expect("it is there");
        let (_, host) = named("host").expect("it is there");
        assert!(host.holds.contains(&once), "{captured}");
        let copy = (&program.fns)
            .into_iter()
            .map(|f| f.name.matches('[').count());
        copy.max()
    };
    assert_eq!((deep(1), deep(8)), (Some(6), Some(3)));
}
