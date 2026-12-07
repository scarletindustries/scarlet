//! What a caller lends: a function that only looks at what its caller still holds gets no reference
//! to it. Each program prints what it prints with every reference counted, makes no cell for being
//! lent something, and closes a handle where it closed it.

use scarlet_vm::{Audit, Counts, OsHost, Stop};

mod common;

use common::apart;

const LIST: &str = "import scarlet/array\n\
    import scarlet/internal\n\
    type L(a) {\n\tC(h a, t L(a))\n\tN\n}\n\
    fn made(n Int) L(String) { if n == 0 { N } else { C(\"e${n}\", made(n - 1)) } }\n\
    fn size(l L(a), n Int) Int { match l {\n\tC(_, t) -> size(t, n + 1)\n\tN -> n\n} }\n\
    fn shorter(a L(a), b L(a)) Bool { match a {\n\
    \tN -> match b {\n\t\tN -> False\n\t\tC(_, _) -> True\n\t}\n\
    \tC(_, s) -> match b {\n\t\tN -> False\n\t\tC(_, t) -> shorter(s, t)\n\t}\n} }\n\
    fn nth(l L(a), n Int, other a) a { match l {\n\
    \tC(h, t) -> if n == 0 { h } else { nth(t, n - 1, other) }\n\tN -> other\n} }\n\
    fn text(l L(String)) String { match l {\n\tC(h, t) -> h + text(t)\n\tN -> \"\"\n} }\n";

fn run(src: &str) -> Result<(String, Counts), Stop> {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{src}\n{:?}", result.diagnostics());
    let program = result.into_runnable().expect("a clean compile is runnable");
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    scarlet_vm::run(&program, &mut host, Audit::EachInstruction)?;
    let audited = std::mem::take(host.out());
    let counts = scarlet_vm::run_counted(&program, &mut host, Audit::AtEnd)?;
    let out = String::from_utf8(std::mem::take(host.out())).expect("println writes UTF-8");
    assert_eq!(audited, out.as_bytes(), "{src}");
    Ok((out, counts))
}

fn ran(counts: &Counts, kind: &str) -> u64 {
    let mut all = counts.ops.iter();
    all.find(|(op, _)| *op == kind).expect("a kind").1
}

/// `LIST` and `src` print `want`. Gives how many arguments were lent.
fn prints(src: &str, want: &str) -> u64 {
    let src = format!("{LIST}{src}");
    let mut lent = 0;
    for src in [&src, &apart(&src)] {
        let (out, counts) = run(src).unwrap_or_else(|why| panic!("{why:?}\n{src}"));
        assert_eq!(out, want, "{src}");
        assert_eq!(counts.cells_live, 0);
        lent = counts.lent;
    }
    lent
}

/// A walk over what the caller reads again takes a part for nothing and shares nothing.
#[test]
fn a_walk_is_lent_what_it_walks() {
    let src = "fn both(l L(String), k L(String)) (Int, Bool, L(String), L(String)) {\n\
         \t(size(l, 0), shorter(k, l), l, k)\n\
         }\n\
         pub fn main() {\n\
         \t(n, s, l, k) = both(made(100), made(40))\n\
         \tprintln(\"${n} ${s} ${size(l, 0)} ${size(k, 0)}\")\n\
         }\n";
    assert_eq!(prints(src, "100 True 100 40\n"), 3);
    let (_, counts) = run(&format!("{LIST}{src}")).expect("it runs");
    // One walk of each kind is lent, and two take what they are the last to read.
    assert_eq!(ran(&counts, "FieldLent"), 100 + 40 + 40);
    assert_eq!(ran(&counts, "OpenSome2"), 100 + 40);
}

/// What is returned of it, stored, or handed to a function value has a reference of its own, and
/// the owner may give the whole up right behind the call.
#[test]
fn what_is_kept_outlives_what_was_lent() {
    let src = "fn third(l L(String)) (String, Int) {\n\
         \tx = nth(l, 2, \"none\")\n\
         \tn = size(l, 0)\n\
         \t(x, n)\n\
         }\n\
         fn heads(l L(String), k L(String)) L(L(String)) { match l {\n\
         \tC(_, t) -> C(l, heads(t, k))\n\
         \tN -> C(k, N)\n} }\n\
         fn ask(l L(String), f fn(String) Bool) Int { match l {\n\
         \tC(h, t) -> { n = if f(h) { 1 } else { 0 }\n\t\tn + ask(t, f) }\n\
         \tN -> 0\n} }\n\
         fn asked(l L(String)) (Int, Int) { (ask(l, fn(s) s == \"e2\"), size(l, 0)) }\n\
         pub fn main() {\n\
         \tprintln(third(made(5)))\n\
         \tprintln(third(N))\n\
         \tprintln(size(heads(made(3), made(1)), 0))\n\
         \tprintln(asked(made(4)))\n\
         }\n";
    let lent = prints(src, "(e3, 5)\n(none, 0)\n4\n(1, 4)\n");
    assert!(lent >= 3, "{lent}");
}

/// A value may be lent twice, lent and given in one call, and lent again by what it is lent to.
#[test]
fn a_value_is_lent_more_than_once() {
    let src = "fn same(a L(String), b L(String), n Int) Int {\n\
         \tif n == 0 { size(a, 0) + size(b, 0) } else { same(b, a, n - 1) }\n\
         }\n\
         fn put(l L(String), k L(String)) (Bool, L(String)) { (shorter(l, k), C(\"x\", k)) }\n\
         fn twice(l L(String), n Int) Int { if n == 0 { size(l, 0) } else { pair(l, l, n - 1) } }\n\
         fn pair(a L(String), b L(String), n Int) Int { size(b, 0) + twice(a, n) }\n\
         fn all(l L(String)) (Int, Bool, Int, Int, L(String)) {\n\
         \tn = same(l, l, 3)\n\
         \t(b, k) = put(l, l)\n\
         \t(n, b, size(k, 0), twice(l, 4), l)\n\
         }\n\
         pub fn main() {\n\
         \tr = all(made(7))\n\
         \tprintln(\"${r.0} ${r.1} ${r.2} ${r.3} ${text(r.4)}\")\n\
         }\n";
    let want = "14 False 8 35 e7e6e5e4e3e2e1\n";
    let lent = prints(src, want);
    assert!(lent >= 4, "{lent}");
}

/// A frame that something is lent to makes a reference for a callee that owns it: for what it
/// hands on twice in one tail call, and for a part that it hands to a function that owns it.
#[test]
fn what_is_lent_is_copied_for_a_callee_that_owns_it() {
    let lines: String = (0..90).map(|i| format!("\tx{i} = n * {i} + n\n")).collect();
    let sum: Vec<String> = (0..90).map(|i| format!("x{i}")).collect();
    let src = format!(
        "fn turn(l L(String), n Int) Int {{\n\
         \tif n == 0 {{ size(l, 0) }} else if n % 2 == 0 {{ turn(l, n - 1) }} else {{\n\
         \t\tpair(l, l, n - 1)\n\t}}\n}}\n\
         fn pair(a L(String), b L(String), n Int) Int {{\n\
         \tif n > 100 {{ size(b, 0) }} else {{ turn(a, n) }}\n}}\n\
         fn parts(l L(String), k L(String), n Int) Int {{ match l {{\n\
         \tC(_, t) -> parts(t, t, n + 1)\n\tN -> n + size(k, 0)\n}} }}\n\
         fn tails(l L(String), n Int) Int {{ match l {{\n\
         \tC(_, t) -> if n == 0 {{ long(t, \"a\", 1) }} else {{ tails(t, n - 1) }}\n\
         \tN -> 0\n}} }}\n\
         fn last(l L(String), n Int) Int {{\n\
         \tif n == 0 {{ long(l, \"a\", 1) }} else {{ last(l, n - 1) }}\n}}\n\
         fn line(l L(String), n Int) Int {{\n\
         \tif n == 0 {{ 1 + long(l, \"a\", 1) }} else {{ line(l, n - 1) }}\n}}\n\
         fn long(l L(String), s String, n Int) Int {{\n{lines}\tif n > 200 {{ long(l, s, {}) }} else {{\n\
         \t\tsize(l, 0)\n\t}}\n}}\n\
         fn all(l L(String)) (Int, Int, Int, Int, Int, Int) {{\n\
         \t(turn(l, 5), parts(l, l, 0), tails(l, 1), last(l, 2), line(l, 2), size(l, 0))\n}}\n\
         pub fn main() {{\n\
         \t(a, b, c, d, e, f) = all(made(4))\n\
         \tprintln(\"${{a}} ${{b}} ${{c}} ${{d}} ${{e}} ${{f}}\")\n}}\n",
        sum.join(" + ")
    );
    let lent = prints(&src, "4 4 2 4 5 4\n");
    assert!(lent >= 4, "{lent}");
}

/// A call of any number of arguments lends some, gives some and shares some, and what it lends is
/// there behind it.
#[test]
fn a_call_of_many_arguments_lends_some() {
    for n in 4..=8 {
        let list = |of: &dyn Fn(usize) -> String| (4..n).map(of).collect::<String>();
        let src = format!(
            "fn walk(s L(String), l L(String), m Int, k L(String){}) Int {{\n\
             \tif m > 0 {{ 1 + walk(s, k, m - 1, l{}) }} else {{\n\
             \t\tsize(l, 0) * 100 + size(k, 0) * 10 + size(s, 0){}\n\t}}\n}}\n\
             fn kept(s L(String), l L(String), m Int) (Int, L(String), L(String)) {{\n\
             \tif m > 5 {{ kept(s, l, m - 1) }} else {{\n\
             \t\ta = walk(s, l, 3, C(text(s), N){})\n\
             \t\tb = walk(made(m), l, 2, l{})\n\
             \t\t(a + b, s, l)\n\t}}\n}}\n\
             pub fn main() {{\n\
             \t(n, s, l) = kept(made(3), made(2), 7)\n\
             \tprintln(\"${{n}} ${{text(s)}} ${{text(l)}}\")\n}}\n",
            list(&|i| format!(", x{i} L(String)")),
            list(&|i| format!(", x{i}")),
            list(&|i| format!(" + size(x{i}, 0)")),
            list(&|_| ", made(m)".to_string()),
            list(&|_| ", s".to_string()),
        );
        let want = 3 + 123 + 2 + 225 + 8 * (n - 4);
        let lent = prints(&src, &format!("{want} e3e2e1 e2e1\n"));
        assert!(lent >= 10, "{n} {lent}");
    }
}

/// A call that could lend more than any version takes is of one that is lent some of it, and copies
/// the rest.
#[test]
fn a_call_lends_what_a_version_takes() {
    let src = "fn three(a L(String), b L(String), n Int) Int {\n\
         \tif n == 0 { size(a, 0) * 10 + size(b, 0) } else { three(b, a, n - 1) }\n\
         }\n\
         fn masks(l L(String), k L(String), n Int) (Int, Int, Int, Int) {\n\
         \tif n > 0 { masks(k, l, n - 1) } else {\n\
         \t\ta = three(l, made(1), 2)\n\t\tb = three(made(1), l, 1)\n\
         \t\tc = three(l, k, 3)\n\t\t(a, b, c, size(l, 0) * 10 + size(k, 0))\n\
         \t}\n\
         }\n\
         pub fn main() {\n\tprintln(masks(made(2), made(3), 2))\n}\n";
    let lent = prints(src, "(21, 21, 32, 23)\n");
    assert!(lent >= 4, "{lent}");
}

/// What is lent and changed in place behind the call was no one else's, and what is changed while
/// it is lent is copied first.
#[test]
fn what_was_lent_is_changed_in_place_behind_the_call() {
    let src = "fn sum(xs Array(Int), i Int, n Int) Int {\n\
         \tmatch xs[i] {\n\t\tSome(x) -> sum(xs, i + 1, n + x)\n\t\tNone -> n\n\t}\n\
         }\n\
         fn change(xs Array(Int), n Int) (Int, Array(Int), Int) {\n\
         \tif n == 5 { change(xs, n + 1) } else {\n\
         \t\ts = sum(xs, 0, 0)\n\
         \t\tbefore = internal::cells_made()\n\
         \t\tys = array::put(xs, 0, s)\n\
         \t\t(s, ys, internal::cells_made() - before)\n\
         \t}\n\
         }\n\
         fn grown(xs Array(Int), n Int) Array(Int) {\n\
         \tif n == 0 { xs } else { grown([..xs, sum(xs, 0, 0)], n - 1) }\n\
         }\n\
         fn copied(xs Array(Int), n Int) (Int, Int) {\n\
         \tif n == 5 { copied(xs, n + 1) } else {\n\
         \t\tys = array::put(xs, 0, 100)\n\
         \t\t(sum(ys, 0, 0), sum(xs, 0, 0))\n\
         \t}\n\
         }\n\
         pub fn main() {\n\
         \t(s, ys, made) = change(array::map([1, 2, 3], fn(x) x + 1), 0)\n\
         \tprintln(\"${s} ${ys} ${made}\")\n\
         \tprintln(grown([1], 5))\n\
         \tprintln(copied([1, 2], 0))\n\
         }\n";
    let want = "9 [9, 3, 4] 0\n[1, 1, 2, 4, 8, 16]\n(102, 3)\n";
    let lent = prints(src, want);
    assert!(lent >= 5, "{lent}");
}

/// A join of what is lent makes a new string or binary, in the arena and in a box, whatever the
/// number of its parts and whether it is a parameter or read out of one. What the caller holds is
/// as it was, and the caller writes to it in place when it holds the last reference.
#[test]
fn what_is_lent_is_first_in_a_join() {
    let src = r#"import scarlet/binary
import scarlet/internal
import scarlet/string

type R {
	R(s String, b Binary)
}

fn two(s String, n Int) String { if n > 9 { two(s, n - 1) } else { s + "x" } }
fn three(s String, n Int) String { if n > 9 { three(s, n - 1) } else { "${s}:${n}" } }
fn field(r R, n Int) String { if n > 9 { field(r, n - 1) } else { "${r.s}/${n}" } }
fn bin(b Binary, n Int) Binary { if n > 9 { bin(b, n - 1) } else { binary::append(b, <<n:8>>) } }
fn bins(b Binary, n Int) Binary { if n > 9 { bins(b, n - 1) } else { <<b:binary, n:8, n:3>> } }
fn of(r R, n Int) Binary { if n > 9 { of(r, n - 1) } else { <<r.b:binary, n:8, n:8>> } }
fn held(s String, n Int) String {
	if n > 9 { held(s, n - 1) } else {
		a = two(s, n)
		b = three(s, n)
		before = internal::strings_appended_in_place()
		c = s + "!" + a
		grown = internal::strings_appended_in_place() - before
		"${grown} ${string::length(a)} ${string::length(b)} ${string::length(c)} ${c == a}"
	}
}
fn read(r R, n Int) String {
	if n > 9 { read(r, n - 1) } else {
		a = string::length(field(r, n))
		b = binary::bit_size(of(r, n))
		c = binary::bit_size(bin(r.b, n))
		d = binary::bit_size(bins(r.b, n))
		"${a} ${b} ${c} ${d} ${string::length(r.s)} ${binary::bit_size(r.b)}"
	}
}
fn more(n Int, s String) String { if n == 0 { s } else { more(n - 1, s + "abcde") } }
pub fn main() {
	println(held(more(2, ""), 11))
	println(held(more(600, ""), 11))
	println(read(R(more(2, ""), binary::from_string(more(2, ""))), 11))
	println(read(R(more(600, ""), binary::from_string(more(600, ""))), 11))
}
"#;
    let want = "0 11 12 22 False\n\
         1 3001 3002 6002 False\n\
         12 96 88 91 10 80\n\
         3002 24016 24008 24011 3000 24000\n";
    for src in [src, &apart(src)] {
        let (out, counts) = run(src).unwrap_or_else(|why| panic!("{why:?}\n{src}"));
        assert_eq!(out, want, "{src}");
        // Each of the six is lent what it joins, in both lengths.
        assert_eq!(counts.lent, 12);
    }
}

/// A function used by name and as a value is lent something by name alone.
#[test]
fn a_function_value_owns_what_it_is_passed() {
    let src = "fn by(f fn(L(String)) Int, l L(String), n Int) Int {\n\
         \tif n == 0 { f(l) } else { by(f, l, n - 1) + f(l) }\n\
         }\n\
         fn count(l L(String)) Int { size(l, 0) }\n\
         fn kept(l L(String), n Int) fn() Int { if n == 0 { fn() size(l, 0) } else { kept(l, n - 1) } }\n\
         pub fn main() {\n\
         \tl = made(6)\n\
         \tf = kept(l, 2)\n\
         \tprintln(\"${by(count, l, 3)} ${count(l)} ${f()} ${f()} ${text(l)}\")\n\
         }\n";
    prints(src, "24 6 6 6 e6e5e4e3e2e1\n");
}

/// A loop that hands on what is lent takes no more frames and no more of the heap for more turns,
/// whether it is of one function, of two, or through one that owns a copy.
#[test]
fn a_loop_through_what_is_lent_takes_no_memory() {
    let src = |n: usize| {
        format!(
            "{LIST}fn at(l L(String)) Int {{ internal::stack_depth() * 10 + size(l, 0) }}\n\
             fn spin(l L(String), k L(String), n Int) Int {{\n\
             \tif n == 0 {{ at(l) }} else {{ spin(k, l, n - 1) }}\n\
             }}\n\
             fn ping(l L(String), n Int) Int {{\n\
             \tif n == 0 {{ at(l) }} else if n % 3 == 0 {{ ping(l, n - 1) }} else {{ pong(n, l) }}\n\
             }}\n\
             fn pong(n Int, l L(String)) Int {{\n\
             \tif n > 1000000 {{ pong(n - 1, l) }} else {{ ping(l, n - 1) }}\n\
             }}\n\
             fn turn(l L(String), n Int) Int {{\n\
             \tif n == 0 {{ at(l) }} else if n % 2 == 0 {{ turn(l, n - 1) }} else {{ pair(l, l, n - 1) }}\n\
             }}\n\
             fn pair(a L(String), b L(String), n Int) Int {{\n\
             \tif n > 1000000 {{ size(b, 0) }} else {{ turn(a, n) }}\n\
             }}\n\
             fn go(l L(String)) (Int, Int, Int, Int) {{\n\
             \t(spin(l, l, {n}), ping(l, {n}), turn(l, {n}), size(l, 0))\n\
             }}\n\
             pub fn main() {{\n\tprintln(go(made(2)))\n}}\n"
        )
    };
    let takes = |src: String| {
        let (out, counts) = run(&src).unwrap_or_else(|why| panic!("{why:?}\n{src}"));
        assert!(counts.lent > 0 && counts.cells_live == 0, "{out}");
        (out, counts.heap_words, counts.cells_made)
    };
    let few = takes(src(10));
    // `main` and the loop. `go` is put into `main`, and has a frame where nothing is put anywhere.
    assert_eq!(few.0, "(22, 22, 22, 2)\n");
    assert_eq!(takes(src(4000)), few);
    let few = takes(apart(&src(10)));
    assert_eq!(few.0, "(32, 32, 32, 2)\n");
    assert_eq!(takes(apart(&src(4000))), few);
}

/// A recursion through what is lent goes as deep as the stack has room for.
#[test]
fn a_recursion_through_what_is_lent_may_be_deep() {
    let src = format!(
        "{LIST}fn deep(l L(String), n Int) Int {{\n\
         \tif n == 0 {{ size(l, 0) }} else {{ deep(l, n - 1) + 1 }}\n\
         }}\n\
         fn go(l L(String)) (Int, Int) {{ (deep(l, 100000), size(l, 0)) }}\n\
         pub fn main() {{\n\tprintln(go(made(2)))\n}}\n"
    );
    let result = scarlet_core::compile::compile_text(&src, None);
    let program = result.into_runnable().expect("a clean compile is runnable");
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let counts = scarlet_vm::run_counted(&program, &mut host, Audit::AtEnd).expect("it runs");
    assert_eq!(host.out(), b"(100002, 2)\n");
    assert!(counts.lent >= 50_000, "{}", counts.lent);
}

/// A version that the VM cannot run is called as one that is lent what it is, and stops the run
/// where it is called. A program that does not call it runs.
#[test]
fn a_version_that_is_not_built_stops_where_it_is_called() {
    let src = |n: usize| {
        format!(
            "import scarlet/process\n\
             {LIST}fn walk(l L(String), n Int) Int {{ match l {{\n\
             \tC(_, t) -> walk(t, n + 1)\n\
             \tN -> {{\n\t\t_ = process::self()\n\t\tn\n\t}}\n}} }}\n\
             fn both(l L(String), k L(String), n Int) (Int, L(String)) {{\n\
             \tif n == 1 {{ (walk(l, 0), l) }} else {{ (size(k, 0), l) }}\n\
             }}\n\
             pub fn main() {{\n\
             \tprintln(\"first\")\n\
             \tprintln(both(made(3), made(2), {n}).0)\n\
             }}\n"
        )
    };
    let compiled = |n| {
        let result = scarlet_core::compile::compile_text(&src(n), None);
        result.into_runnable().expect("a clean compile is runnable")
    };
    let of = |n| {
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let why = scarlet_vm::run(&compiled(n), &mut host, Audit::EachInstruction);
        (
            String::from_utf8(std::mem::take(host.out())).expect("UTF-8"),
            why.err(),
        )
    };
    let program = compiled(1);
    let mut fns = (&program.fns).into_iter();
    assert!(fns.any(|f| f.name == "walk" && !f.lent().none()));
    let (out, why) = of(1);
    assert_eq!(out, "first\n");
    match why.map(|why| why.stop) {
        Some(Stop::NotBuiltYet(what)) => assert_eq!(what.to_string(), "the built-in ProcessSelf"),
        other => panic!("expected NotBuiltYet, got {other:?}"),
    }
    let (out, why) = of(2);
    assert_eq!((out.as_str(), why), ("first\n2\n", None));
}

/// A handle that is lent to a function closes when its owner gives it up, as it did when the
/// function had a reference of its own.
#[test]
fn a_lent_handle_closes_with_its_owner() {
    let program = |call: &str| {
        format!(
            "import scarlet/net\n\
             type Box {{\n\tBox(s net::Server, p Int)\n}}\n\
             fn port(s net::Server) Int {{\n\
             \tmatch net::local_addr(s) {{\n\t\tOk(a) -> a.port\n\t\tErr(_) -> 0\n\t}}\n\
             }}\n\
             fn opened(n Int) Result(Box, Nil) {{\n\
             \tif n == 5 {{ opened(n + 1) }} else {{\n\
             \t\tmatch net::listen(\"127.0.0.1\", 0) {{\n\
             \t\t\tOk(s) -> Ok(Box(s, port(s)))\n\t\t\tErr(_) -> Err(Nil)\n\t\t}}\n\
             \t}}\n\
             }}\n\
             fn free(p Int) Bool {{\n\
             \tmatch net::listen(\"127.0.0.1\", p) {{\n\
             \t\tOk(_) -> True\n\t\tErr(_) -> False\n\t}}\n\
             }}\n\
             fn look(b Box, n Int) Int {{ if n == 0 {{ port(b.s) }} else {{ look(b, n - 1) }} }}\n\
             fn run(b Box, p Int) (Bool, Bool) {{\n{call}\n}}\n\
             pub fn main() {{\n\
             \tmatch opened(0) {{\n\
             \t\tOk(b) -> {{\n\t\t\tp = b.p\n\t\t\tprintln(run(b, p))\n\t\t}}\n\
             \t\tErr(_) -> println(\"none\")\n\
             \t}}\n\
             }}\n"
        )
    };
    let held = "\tn = look(b, 3)\n\topen = free(p)\n\tm = look(b, 2)\n\t(open, n == m && n == p && free(p))";
    let lost = "\tn = look(b, 3)\n\tm = look(b, 2)\n\t(n == m, free(p))";
    for (call, want) in [(held, "(False, True)\n"), (lost, "(True, True)\n")] {
        let src = program(call);
        for src in [&src, &apart(&src)] {
            let (out, _) = run(src).unwrap_or_else(|why| panic!("{why:?}\n{src}"));
            assert_eq!(out, want, "{src}");
        }
    }
}

/// A field that is only looked at gets no reference where the frame holds what it is read of.
#[test]
fn a_field_is_lent_by_what_the_frame_holds() {
    let board = "type B {\n\trows Array(Int)\n\tnames Array(String)\n\tnext Option(B)\n}\n\
        fn made(n Int) B { B([n, n + 1, n + 2], [\"a${n}\"], if n == 0 { None } else { Some(made(n - 1)) }) }\n";
    // The board is read again behind each look, and is given up where the array has no more.
    let sum = "fn sum(b B, i Int, acc Int) Int {\n\
         \tmatch b.rows[i] {\n\
         \t\tSome(x) -> sum(b, i + 1, acc + x)\n\
         \t\tNone -> acc\n\
         \t}\n\
         }\n\
         pub fn main() { println(sum(made(4), 0, 0)) }\n";
    let src = format!("import scarlet/array\n{board}{sum}");
    let (out, counts) = run(&src).expect("it runs");
    assert_eq!((out.as_str(), counts.cells_live), ("15\n", 0));
    assert_eq!(ran(&counts, "FieldLent"), 4);
    // A part of a part, what is kept of one on one way, and what is changed behind a look.
    let deep = "fn depth(b B, n Int) (Int, B) {\n\
         \tm = match b.next {\n\
         \t\tSome(c) -> match c.next {\n\
         \t\t\tSome(d) -> array::length(d.rows) + n\n\
         \t\t\tNone -> 1\n\
         \t\t}\n\
         \t\tNone -> 0\n\
         \t}\n\
         \t(m, b)\n\
         }\n\
         fn first(b B, n Int) String {\n\
         \tif n == 0 { b.names[0] or \"none\" } else {\n\
         \t\tk = array::length(b.names)\n\
         \t\tc = B(..b, names: [\"z\", ..b.names])\n\
         \t\t\"${k}${first(c, n - 1)}${array::length(c.names)}\"\n\
         \t}\n\
         }\n\
         pub fn main() {\n\
         \t(m, b) = depth(made(5), 2)\n\
         \tprintln(\"${m} ${first(b, 2)} ${array::length(b.names)}\")\n\
         }\n";
    let src = format!("import scarlet/array\n{board}{deep}");
    for src in [&src, &apart(&src)] {
        let (out, counts) = run(src).unwrap_or_else(|why| panic!("{why:?}\n{src}"));
        assert_eq!(
            (out.as_str(), counts.cells_live),
            ("5 12z32 1\n", 0),
            "{src}"
        );
    }
}

/// A field that holds a handle is not lent where it is dropped behind its cell: it would be closed with
/// the cell, in front of what else that holds.
#[test]
fn a_handle_dropped_behind_its_cell_is_not_lent() {
    let ends = r#"
type Box {
	Box(s KIND, p Int)
}
fn ends(b Box, n Int) (Bool, Int) {
	if n == 7 { ends(b, n + 1) } else {
		s = b.s
		println(n)
		if n < 4 {
			k = size(s)
			(k == b.p, n)
		} else { (False, n) }
	}
}
pub fn main() {
	match made(0) {
		Ok(b) -> println(ends(b, 5))
		Err(_) -> println("none")
	}
}
"#;
    let server = r#"import scarlet/net
fn size(s net::Server) Int {
	match net::local_addr(s) {
		Ok(a) -> a.port
		Err(_) -> 0
	}
}
fn made(n Int) Result(Box, Nil) {
	if n == 5 { made(n + 1) } else {
		match net::listen("127.0.0.1", 0) {
			Ok(s) -> Ok(Box(s, size(s)))
			Err(_) -> Err(Nil)
		}
	}
}
"#;
    let string = r#"import scarlet/string
fn size(s String) Int { string::length(s) }
fn made(n Int) Result(Box, Nil) {
	if n == 5 { made(n + 1) } else if n > 9 { Err(Nil) } else { Ok(Box("ab${n}", 3)) }
}
"#;
    for (first, kind, lent) in [(string, "String", 1), (server, "net::Server", 0)] {
        let src = format!("{first}{}", ends.replace("KIND", kind));
        let (out, counts) = run(&src).unwrap_or_else(|why| panic!("{why:?}\n{src}"));
        assert_eq!(out, "5\n(False, 5)\n");
        assert_eq!(ran(&counts, "FieldLent"), lent, "{src}");
    }
}

/// A function of so many values is not simplified, so a value is asked again whether it has fields
/// where some have been read of it. The way on which it has none is never taken, and what was read is
/// there on it.
#[test]
fn a_field_is_read_where_its_cell_can_be_none() {
    let looks = r#"
	r = match t {
		Named(name, _) -> match t {
			Named(_, kids) if array::length(kids) > 0 -> string::length(name) + k
			Named(..) -> 0 - k
			Leaf -> string::length(name)
		}
		Leaf -> 0
	}
	(r, t == Leaf)
}
fn size(n Node) Int {
	match n {
		Named(name, kids) -> string::length(name) + array::length(kids)
		Leaf -> 0
	}
}
fn turn(n Int) Int { if n > 1000 { turn(n - 1000) } else { n } }
pub fn main() {
	println(look(Named("abc", [Leaf]), 3))
	println(look(Named("abc", []), 4))
	println(look(Leaf, 5))
}
"#;
    let first = "import scarlet/array\nimport scarlet/string\n\
        type Node {\n\tLeaf\n\tNamed(name String, kids Array(Node))\n}\n\
        fn look(t Node, i Int) (Int, Bool) {\n";
    // Below and above how many a function may have that is simplified, up to about what a frame has
    // registers for.
    for n in [3, 190, 199, 200, 201, 205, 220, 235, 245, 260] {
        let table: Vec<String> = (0..n).map(|i| i.to_string()).collect();
        let table = format!("\ttable = [{}]\n\tk = table[i] or 0", table.join(", "));
        let names: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let values: String = (0..n)
            .map(|i| format!("\tv{i} = turn(i + {i})\n"))
            .collect();
        // They are all read behind the match.
        let sum = format!(
            "(r + array::length([{}]) - {n}, t == Leaf)",
            names.join(", ")
        );
        let held = looks.replace("(r, t == Leaf)", &sum);
        for src in [
            format!("{first}{table}{looks}"),
            format!("{first}{values}\tk = i{held}"),
        ] {
            let (out, _) = run(&src).unwrap_or_else(|why| panic!("{n} {why:?}\n{src}"));
            let at = |i: i64| {
                if src.contains("table[i]") && i >= n {
                    0
                } else {
                    i
                }
            };
            let want = format!("({}, False)\n({}, False)\n(0, True)\n", 3 + at(3), -at(4));
            assert_eq!(out, want, "{n}");
        }
    }
}
