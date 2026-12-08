//! Which functions of the standard library a program has: those that it names, and those that these
//! do.

use std::collections::BTreeSet;

mod common;
use common::{Project, run_project_outputs};

/// The functions that `source` has of the standard library.
fn library(source: &str) -> BTreeSet<String> {
    functions(source)
        .into_iter()
        .filter(|name| name.starts_with("scarlet"))
        .collect()
}

/// Every function that `source` has, with its module in front.
fn functions(source: &str) -> BTreeSet<String> {
    let r = scarlet::compile::compile_text(source, None);
    assert!(r.success(), "{source}\n{:#?}", r.diagnostics());
    let program = r.into_runnable().expect("a successful compile is runnable");
    let name = |f: &scarlet::core_ir::LoweredFn| format!("{}.{}", f.module, f.name);
    (&program.fns).into_iter().map(name).collect()
}

/// A program that imports a module and names one of its functions has that one.
#[test]
fn only_what_is_named_is_compiled() {
    let none = "import scarlet/array\npub fn main() { println(array::length([1])) }\n";
    assert_eq!(library(none), BTreeSet::new());
    let one = "import scarlet/array\npub fn main() { println(array::reverse([1])) }\n";
    let has = library(one);
    assert!(has.contains("scarlet/array.reverse"), "{has:?}");
    assert!(!has.contains("scarlet/array.filter"), "{has:?}");
    assert!(!has.iter().any(|f| f.starts_with("scarlet/map")), "{has:?}");
}

/// What a function of the standard library names is there with it, in its module and in others.
#[test]
fn what_is_named_names_others() {
    let src = "import scarlet/array\npub fn main() { println(array::frequencies([1])) }\n";
    let has = library(src);
    assert!(has.contains("scarlet/array.frequencies"), "{has:?}");
    // `sort` sorts by a function that is its module's own.
    let src = "import scarlet/array\nimport scarlet/int\n\
        pub fn main() { println(array::sort([2, 1], int::compare)) }\n";
    let has = library(src);
    for name in ["array.sort", "array.merge_onto", "int.compare"] {
        assert!(has.contains(&format!("scarlet/{name}")), "{has:?}");
    }
}

/// A function is found wherever it is named.
#[test]
fn a_function_is_found_wherever_it_is_named() {
    let has = |source: &str| {
        let source = format!(
            "import scarlet/array\nimport scarlet/int\n\
             type Box {{\n\tof fn(Array(Int)) Array(Int)\n}}\n{source}"
        );
        library(&source).contains("scarlet/array.reverse")
    };
    let main = "pub fn main() { Nil }\n";
    for named in [
        "const f = array::reverse\n",
        "const f = [fn(xs Array(Int)) { array::reverse(xs) }]\n",
        "fn f(xs Array(Int)) Array(Int) { array::reverse(xs) }\n",
        "fn f() fn(Array(Int)) Array(Int) { array::reverse }\n",
        "fn f(xs Array(Int)) Array(Int) { xs |> array::reverse }\n",
        "fn f(xs Array(Int)) String { \"a${array::reverse(xs)}\" }\n",
        "fn f() Box { Box(array::reverse) }\n",
        "fn f(b Box) Box { Box(..b, of: array::reverse) }\n",
        "fn f(b Box) Box { Box(..if 1 == 1 { b } else { Box(array::reverse) }) }\n",
        "fn f(n Int) Int { match n {\n\tn if array::reverse([n]) == [1] -> 2\n\t_ -> 3\n} }\n",
        "fn f(n Int) Int { match array::reverse([n]) {\n\t[] -> 2\n\t_ -> 3\n} }\n",
        "fn f(n Int) Array(Int) { match n {\n\t1 -> array::reverse([n])\n\t_ -> []\n} }\n",
        "fn f(x Option(Array(Int))) Array(Int) { x or array::reverse([1]) }\n",
        "fn f(n Int) Int { [1, 2][array::reverse([n])[0] or 0] or 0 }\n",
        "fn f(n Int) Binary { <<n:size(array::reverse([n])[0] or 8)>> }\n",
        "fn f(b Binary) Int { match b {\n\t<<x:size(array::reverse([8])[0] or 8), .._rest>> -> x\n\t_ -> 0\n} }\n",
        "fn f(n Int) (Int, Array(Int)) { (n, [..array::reverse([n]), 1]) }\n",
        "fn f(n Int) Bool { n == 1 && array::reverse([n]) == [] }\n",
        "fn f(n Int) Bool { n == 1 || array::reverse([n]) == [] }\n",
        "fn f(n Int) Bool { !{ array::reverse([n]) == [] } }\n",
        "fn f(n Int) Int { { x = array::reverse([n])\n\tx[0] or n } }\n",
        "fn f(n Int) Array(Int) { array::reverse([n])[0..1] or [] }\n",
    ] {
        assert!(has(&format!("{named}{main}")), "{named}");
    }
    assert!(!has(main));
    assert!(!has(&format!(
        "fn reverse(n Int) Int {{ n }}\nfn f() Int {{ reverse(1) }}\n{main}"
    )));
}

/// Every function of the program's own is compiled, also one that nothing names.
#[test]
fn a_programs_own_functions_are_all_compiled() {
    let has = functions("fn unused(n Int) Int { n + 1 }\npub fn main() { Nil }\n");
    assert!(has.contains("main.unused"), "{has:?}");
}

/// What is left out of a program changes no map's order where the keys are constructors, which goes by their
/// types.
#[test]
fn a_map_has_the_order_it_had() {
    let proj = Project::new("map_order");
    proj.write(
        "main.sca",
        "import scarlet/array\nimport scarlet/http\nimport scarlet/map\n\n\
         type Key {\n\tA\n\tB(n Int)\n\tC(s String)\n}\n\n\
         pub fn main() {\n\
         \tkeys = [A, B(1), B(2), C(\"x\"), C(\"y\"), B(3), C(\"z\")]\n\
         \tm = array::fold(keys, map::new(), fn(m, k) { map::set(m, k, 1) })\n\
         \tarray::each(map::keys(m), fn(k) { println(k) })\n\
         \tprintln(http::ok)\n}\n",
    );
    let want = "C(z)\nC(x)\nC(y)\nB(1)\nB(3)\nB(2)\nA\n<fn#ok>\n";
    run_project_outputs(&proj, "run", "main.sca", want);
}
