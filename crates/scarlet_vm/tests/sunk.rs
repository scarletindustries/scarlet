//! Constructors and tuples that one way on from a branch reads are made there, and those that several
//! read and one updates are made in each.

use scarlet_vm::{Audit, OsHost};

/// What `src` prints, with the same when its heap is audited at each instruction, and how many cells it
/// makes.
fn run(src: &str) -> (String, usize) {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{src}\n{:?}", result.diagnostics());
    let program = result.into_runnable().expect("a clean compile is runnable");
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    scarlet_vm::run(&program, &mut host, Audit::EachInstruction).expect("it runs");
    let audited = std::mem::take(host.out());
    let counts = scarlet_vm::run_counted(&program, &mut host, Audit::AtEnd).expect("it runs");
    let out = String::from_utf8(std::mem::take(host.out())).expect("UTF-8");
    assert_eq!(audited, out.as_bytes(), "{src}");
    (out, counts.cells_made)
}

/// A loop of 1,000 turns that makes `cell` in each, which one turn in a hundred keeps.
fn kept_by_few(ty: &str, cell: &str) -> usize {
    let src = format!(
        "import scarlet/array\ntype Wrong {{\n\tat Int\n\twhy Why\n}}\ntype Why {{\n\tShort\n\tLong\n}}\n\
         type Held {{\n\tof fn() Int\n\tat Int\n}}\n\
         fn go(n Int, f fn() Int, all Array({ty})) Array({ty}) {{\n\
         \tif n == 0 {{ all }} else {{\n\
         \t\tfew = n % 100 == 0\n\t\te = {cell}\n\
         \t\tif few {{ go(n - 1, f, [..all, e]) }} else {{ go(n - 1, f, all) }}\n\t}}\n}}\n\
         pub fn main() {{\n\tk = array::length([1, 2])\n\tprintln(array::length(go(1000, fn() {{ k }}, [])))\n}}\n"
    );
    let (out, cells) = run(&src);
    assert_eq!(out, "10\n", "{src}");
    cells
}

#[test]
fn a_cell_that_is_not_read_is_not_made() {
    assert!(kept_by_few("Wrong", "Wrong(n, Short)") < 60);
    assert!(kept_by_few("(Int, Why)", "(n, Long)") < 60);
    assert!(kept_by_few("Option((Int, Int))", "Some((n, n))") < 80);
}

/// One that holds what may hold a handle is made where it is written, so that its end is where it was.
#[test]
fn a_cell_that_may_hold_a_handle_is_made_where_it_is_written() {
    assert!(kept_by_few("Held", "Held(f, n)") > 1000);
}

/// A loop of 1,000 turns that makes a record in each, which one turn in two updates. What it prints, and
/// how many updates its functions have.
fn updated_by_some(way: &str, other: &str) -> (String, usize) {
    let src = format!(
        "type S {{\n\ta Int\n\tb Int\n\tc String\n}}\n\
         fn of(s S) Int {{ if s.a < 0 {{ of(S(..s, a: 1)) }} else {{ s.a + s.b }} }}\n\
         fn step(n Int, c String) S {{\n\
         \teven = n % 2 == 0\n\ts = S(n, n + 1, c)\n\
         \tif even {{ {way} }} else {{ {other} }}\n}}\n\
         fn go(n Int, sum Int, c String) Int {{\n\
         \tif n == 0 {{ sum }} else {{\n\t\ts = step(n, c)\n\t\tgo(n - 1, sum + s.a * 3 + s.b, s.c)\n\t}}\n}}\n\
         pub fn main() {{ println(go(1000, 0, \"c\")) }}\n"
    );
    let result = scarlet_core::compile::compile_text(&src, None);
    let program = result.into_runnable().expect("a clean compile is runnable");
    let steps = (&program.fns).into_iter().filter(|f| f.name == "step");
    let updates = steps.map(|f| f.core.to_string().matches("= update").count());
    (run(&src).0, updates.sum())
}

#[test]
fn a_record_that_one_way_updates_is_made_once() {
    assert_eq!(
        updated_by_some("S(..s, b: n * 7)", "s"),
        ("3505500\n".to_string(), 0)
    );
    // It is updated behind a call.
    assert_eq!(
        updated_by_some("s", "S(..s, b: of(S(n, 1, c)))"),
        ("2003000\n".to_string(), 1)
    );
}
