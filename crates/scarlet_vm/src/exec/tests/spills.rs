//! Functions with more values than registers.

use std::collections::BTreeMap;

use super::*;
use crate::code::{Leaves, Slot};
use crate::frame::{MAX_VALUES, slots};
use crate::value::Value;
use scarlet_ir::core_ir::Program;

/// The program of `src`.
fn compiled(src: &str) -> Program {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{src}: {:?}", result.diagnostics());
    result.into_runnable().expect("a clean compile is runnable")
}

/// `src` with no more than `room` of each function's values in registers, and cells in pieces.
fn spilled(src: &str, room: usize, audit: Audit) -> &'static Checked {
    let code = Checked::spilled(&compiled(src), (room, 3), audit);
    Box::leak(Box::new(code.expect("it balances")))
}

/// The sum of `all` a line at a time, for the end of a body. A chain of so many would be too deep
/// for the compiler on a test's own stack.
fn sum(all: &[String]) -> String {
    let lines = all.iter().enumerate();
    let lines = lines.map(|(i, x)| format!("s{} = s{i} + {x}\n", i + 1));
    format!("s0 = 0\n{}s{}\n", lines.collect::<String>(), all.len())
}

/// Programs that make, take apart, update, capture and pass cells of `n` parts, some of them cells
/// themselves, with what each prints.
fn wide(n: usize) -> Vec<(&'static str, String, String)> {
    let text = |i: usize| i.is_multiple_of(3);
    let all = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>();
    let made = |i: usize| match text(i) {
        true => format!("text(x + {i})"),
        false => format!("x + {i}"),
    };
    let is = |i: usize| if text(i) { "String" } else { "Int" };
    let read = |i: usize| match text(i) {
        true => format!("string::length(v{i})"),
        false => format!("v{i}"),
    };
    let fields = all(&|i| format!("f{i} {},", is(i))).join("\n");
    let given = all(&|i| format!("f{i}: {}", made(i))).join(", ");
    let names = all(&|i| format!("f{i}: v{i}")).join(", ");
    let binds = all(&|i| format!("v{i} = {}", made(i))).join("\n");
    let adds = sum(&all(&read));
    let parts = all(&|i| format!("v{i}")).join(", ");
    let types = all(&|i| is(i).to_string()).join(", ");
    let unnamed = all(&|_| "_".to_string()).join(", ");
    let bytes = all(&|i| (i % 250).to_string()).join(", ");
    let head = "import scarlet/array\nimport scarlet/string\n\
                fn text(n Int) String { if n > 1000000 { text(n - 1) } else { \"s${n}\" } }\n\
                fn upto(n Int, acc Array(String)) Array(String) {\n\
                if n == 0 { acc } else { upto(n - 1, [..acc, text(n)]) }\n}\n";
    let record = format!(
        "{head}pub type R {{\nR(\n{fields}\n)\n}}\n\
         fn make(x Int) R {{\nR({given})\n}}\n\
         fn total(r R) Int {{\nmatch r {{\nR({names}) -> {{\n{adds}}}\n}}\n}}\n"
    );
    let len = |i: usize| 1 + i.to_string().len();
    let ints = (0..n).filter(|i| !text(*i)).count();
    let total: usize = (0..n).map(|i| if text(i) { len(i) } else { i }).sum();
    let turned = all(&|i| match text(i) {
        true => format!("f{i}: v{}", (i + 3) % n.next_multiple_of(3)),
        false => format!("f{i}: v{i} + 1"),
    });
    let lengths = |xs: &[usize]| {
        let all: Vec<_> = xs.iter().map(|i| format!("string::length(v{i})")).collect();
        sum(&all)
    };
    let upto: Vec<usize> = (0..n).collect();
    let some: Vec<usize> = (0..n).filter(|i| i % 5 != 0).collect();
    let named = |xs: &[usize], n: usize| {
        let name = |i: usize| match xs.contains(&i) {
            true => format!("v{i}"),
            false => "_".to_string(),
        };
        (0..n).map(name).collect::<Vec<_>>().join(", ")
    };
    // `upto` has the highest number first.
    let found = |top: usize, xs: &[usize]| xs.iter().map(|i| len(top - i)).sum::<usize>();
    let total_of = format!(
        "fn total(xs Array(String)) Int {{\nmatch xs {{\n\
         [{}] -> {{\n{}}}\n[{}, .._] -> {{\n{}}}\n[{}, ..t] -> {{\n{}}} + array::length(t)\n\
         _ -> 0\n}}\n}}\n",
        named(&upto, n),
        lengths(&upto),
        named(&some, n),
        lengths(&some),
        named(&upto[..n - 1], n - 1),
        lengths(&upto[..n - 1]),
    );
    vec![
        (
            "a record",
            format!(
                "{record}pub fn main() {{\nr = make(0)\nprintln(total(r))\n\
                 println(total(r) + total(make(0)))\n}}\n"
            ),
            format!("{total}\n{}\n", 2 * total),
        ),
        (
            "an update",
            format!(
                "{record}fn turned(r R) R {{\nmatch r {{\nR({names}) -> R({})\n}}\n}}\n\
                 fn moved(r R, x Int) R {{ R(..r, {}) }}\n\
                 pub fn main() {{\nr = make(0)\nprintln(total(turned(r)))\n\
                 println(total(moved(make(0), 0)))\nprintln(total(turned(moved(r, 0))))\n}}\n",
                turned.join(", "),
                all(&|i| format!("f{i}: {}", made(i)))[..n - 1].join(", "),
            ),
            format!("{}\n{total}\n{}\n", total + ints, total + ints),
        ),
        (
            "a tuple",
            format!(
                "{head}fn make(x Int) ({types}) {{\n{binds}\n({parts})\n}}\n\
                 fn total(t ({types})) Int {{\nmatch t {{\n({parts}) -> {{\n{adds}}}\n}}\n}}\n\
                 pub fn main() {{\nt = make(0)\nprintln(total(t))\nprintln(t.0 + t.3)\n\
                 println(total(t) + total(make(0)))\n}}\n"
            ),
            format!("{total}\ns0s3\n{}\n", 2 * total),
        ),
        (
            "a closure",
            format!(
                "{head}fn make(x Int) fn(Int) Int {{\n{binds}\nfn(y Int) {{\n{adds}+ y\n}}\n}}\n\
                 pub fn main() {{\nf = make(0)\nprintln(f(1))\nprintln(f(2))\n\
                 println(make(0)(3))\n}}\n"
            )
            .replace("\n+ y", " + y"),
            format!("{}\n{}\n{}\n", total + 1, total + 2, total + 3),
        ),
        (
            "an array pattern",
            format!(
                "{head}{total_of}pub fn main() {{\nxs = upto({n}, [])\nprintln(total(xs))\n\
                 println(total(upto({}, [])))\nprintln(total(upto({}, [])))\n\
                 println(total([..xs, \"a\"]))\nprintln(total(upto({}, [])))\n\
                 println(array::length(xs))\n}}\n",
                n + 1,
                n - 1,
                n - 2
            ),
            format!(
                "{}\n{}\n{}\n{}\n0\n{n}\n",
                found(n, &upto),
                found(n + 1, &some),
                found(n - 1, &upto[..n - 1]),
                found(n, &some),
            ),
        ),
        (
            "a binary pattern",
            format!(
                "fn total(b Binary) Int {{\nmatch b {{\n<<{parts}>> -> {{\n{}}}\n\
                 <<{unnamed}, last:16>> -> last\n_ -> 0 - 1\n}}\n}}\n\
                 pub fn main() {{\nprintln(total(<<{bytes}>>))\n\
                 println(total(<<{bytes}, 513:16>>))\nprintln(total(<<{bytes}, 1>>))\n\
                 println(total(<<{}>>))\nprintln(total(<<>>))\n}}\n",
                sum(&all(&|i| format!("v{i}"))),
                all(&|i| (i % 250).to_string())[..n - 1].join(", "),
            ),
            format!(
                "{}\n513\n-1\n-1\n-1\n",
                (0..n).map(|i| i % 250).sum::<usize>()
            ),
        ),
        (
            "names",
            format!(
                "{head}fn f(x Int) Int {{\n{binds}\nw = text(x)\n{adds}}}\n\
                 pub fn main() {{ println(f(0)) }}\n"
            )
            .replace("s0 = 0", "s0 = string::length(w) - 2"),
            format!("{total}\n"),
        ),
    ]
}

/// What `code` prints, when it ends with every count right. A register that a slot lent something to
/// may still have the word.
pub(super) fn prints(code: &Checked) -> (Result<(), Stop>, String) {
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(code, &mut host);
    let ended = m.run().map_err(Stop::from);
    let ended = ended.and_then(|ended| m.finish(ended, Audit::AtEnd));
    drop(m);
    let out = String::from_utf8(std::mem::take(host.out())).expect("UTF-8");
    (ended, out)
}

/// How often `code` has an instruction of kind `op`.
fn count(code: &Checked, op: Op) -> usize {
    code.ins.iter().filter(|ins| ins.op() == op).count()
}

/// Do `test` where the compiler has room for long programs.
fn with_room(test: fn()) {
    let thread = std::thread::Builder::new().stack_size(1 << 28).spawn(test);
    let done = thread.expect("a thread").join();
    done.unwrap_or_else(|why| std::panic::resume_unwind(why));
}

/// A function that holds more than 254 values runs, whatever they are for, with every cell given up
/// at its end.
#[test]
fn a_function_may_hold_any_number_of_values() {
    with_room(holds_any_number);
}

fn holds_any_number() {
    for n in [60, 260, 600, 1500] {
        for (what, src, out) in wide(n) {
            // What fails gives up all that is bound, so its Core IR is as long as the square.
            if what == "a binary pattern" && n > 300 {
                continue;
            }
            let code = loaded(&src, Audit::Never);
            let spills = count(code, Op::Spill) + count(code, Op::Unspill);
            assert!((spills > 0) == (n > 250), "{what} of {n}");
            let (ended, printed) = prints(code);
            assert_eq!((ended, printed), (Ok(()), out), "{what} of {n}");
        }
    }
}

/// The function of `code` whose name ends in `name`.
fn named<'c>(code: &'c Checked, name: &str) -> &'c Entry {
    let mut all = (&code.funcs).into_iter();
    let found = all.find(|entry| entry.name.ends_with(name));
    found.expect("it is there")
}

/// Its instructions.
fn body_of<'c>(code: &'c Checked, entry: &Entry) -> &'c [Ins<Reg>] {
    let mut starts: Vec<usize> = (&code.funcs)
        .into_iter()
        .chain(&*code.toplevels)
        .map(|entry| entry.pc.index())
        .collect();
    starts.push(code.ins.len());
    let after = starts.into_iter().filter(|at| *at > entry.pc.index()).min();
    &code.ins[entry.pc.index()..after.expect("the end")]
}

/// How many moves to slots and from them are in `body`.
fn slot_moves(body: &[Ins<Reg>]) -> usize {
    let moves = |ins: &&Ins<Reg>| matches!(ins, Ins::Spill { .. } | Ins::Unspill { .. });
    body.iter().filter(moves).count()
}

/// A function that holds a little too much has as many slots as that and no more, however often it
/// names what else it holds.
#[test]
fn only_what_is_too_much_goes_to_slots() {
    with_room(only_what_is_too_much);
}

fn only_what_is_too_much() {
    for n in [256, 260, 300] {
        let lets = (0..n).map(|i| format!("v{i} = g(x)\n"));
        let values: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let src = format!(
            "fn g(x Int) Int {{ if x > 1000000 {{ g(x - 1) }} else {{ x * 3 }} }}\n\
             fn f(x Int, acc Int) Int {{\n{}{}if x == 0 {{ acc }} else {{ f(x - 1, acc + s{n}) }}\n}}\n\
             pub fn main() {{ println(f(3, 0)) }}\n",
            lets.collect::<String>(),
            sum(&values).replace(&format!("\ns{n}\n"), "\n"),
        );
        let code = loaded(&src, Audit::Never);
        assert_eq!(prints(code).1, format!("{}\n", 18 * n));
        let f = named(code, ".f");
        let (has, over) = (slots(f.own), n + 2 - MAX_VALUES);
        assert!((over..over + 6).contains(&has), "{n}: {has}");
        // Each is written once and read once.
        let moves = slot_moves(body_of(code, f));
        assert!(moves <= 2 * has + 4, "{n}: {moves} for {has}");
    }
}

/// A way that holds much is the only one that moves anything. A loop that seldom goes there has no
/// move in its turn.
#[test]
fn a_loop_beside_a_wide_way_moves_nothing() {
    with_room(beside_a_wide_way);
}

fn beside_a_wide_way() {
    for n in [260, 400] {
        let lets = (0..n).map(|i| format!("v{i} = g(x + {i})\n"));
        let values: Vec<String> = (0..n).map(|i| format!("v{i} + x")).collect();
        let src = format!(
            "fn g(x Int) Int {{ if x > 1000000 {{ g(x - 1) }} else {{ x * 3 }} }}\n\
             fn f(x Int, y Int, acc Int) Int {{\n\
             a = acc * 3 % 1000\nb = a * y % 97\nc = b + x\n\
             if x == 1 {{\n{}{} + a + b + c\n}} else {{\nf(x - 1, y + a + b, a + b + c)\n}}\n}}\n\
             pub fn main() {{ println(f(9, 1, 0) > 0) }}\n",
            lets.collect::<String>(),
            sum(&values).trim_end(),
        );
        let code = loaded(&src, Audit::Never);
        assert_eq!(prints(code).1, "True\n");
        let body = body_of(code, named(code, ".f"));
        assert!(slot_moves(body) > 10, "{n}");
        // Up to the test, and the steps in front of each jump to the start.
        let start = named(code, ".f").pc.index();
        let test = body
            .iter()
            .position(|ins| !ins.goes_to(&code.lists).is_empty());
        let test = test.expect("a test");
        assert_eq!(slot_moves(&body[..=test]), 0, "{n}");
        let turns = |ins: &Ins<Reg>| ins.goes_to(&code.lists).contains(&start);
        let turn = body.iter().position(turns).expect("a turn");
        let before = body[..turn]
            .iter()
            .rposition(|ins| !ins.falls_through() || !ins.goes_to(&code.lists).is_empty());
        let from = before.expect("something in front") + 1;
        assert!(turn - from > 2, "{n}: {from} {turn}");
        assert_eq!(slot_moves(&body[from..=turn]), 0, "{n}");
    }
}

/// A pattern that binds hundreds of segments gives up what it has bound wherever one is not there.
/// It loads to a number of instructions that grows with the segments, and not with their square.
#[test]
fn a_function_of_many_ways_out_grows_with_them() {
    with_room(many_ways_out);
}

fn many_ways_out() {
    let long = |n: usize, then: &str| {
        let parts: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let src = format!(
            "fn other(b Binary) Int {{ if b == <<1>> {{ other(<<>>) }} else {{ 1 }} }}\n\
             fn f(b Binary) Int {{\nmatch b {{\n<<{}>> -> {{\n{}}}\n_ -> {then}\n}}\n}}\n\
             pub fn main() {{ println(f(<<1, 2>>)) }}\n",
            parts.join(", "),
            sum(&parts),
        );
        let code = loaded(&src, Audit::Never);
        assert_eq!(prints(code).0, Ok(()));
        body_of(code, named(code, ".f")).len()
    };
    for then in ["0", "other(b) + other(b)"] {
        let (fits, small, large) = (long(250, then), long(270, then), long(540, then));
        assert!(small < 2 * fits, "{then}: {fits} {small}");
        assert!(large < 3 * small, "{then}: {small} {large}");
    }
}

/// The same with the heap checked in front of every instruction, and with fewer values in
/// registers.
#[test]
fn what_is_in_a_slot_is_right_at_every_instruction() {
    with_room(right_at_every_instruction);
}

fn right_at_every_instruction() {
    for (what, src, out) in wide(300) {
        let code = loaded(&src, Audit::EachInstruction);
        let (ended, printed) = prints(code);
        assert_eq!((ended, &printed), (Ok(()), &out), "{what}");
    }
    for (what, src, out) in wide(75) {
        for room in [0, 2, 40] {
            let code = spilled(&src, room, Audit::EachInstruction);
            assert!(count(code, Op::Spill) > 0, "{what} in {room}");
            let (ended, printed) = prints(code);
            assert_eq!((ended, &printed), (Ok(()), &out), "{what} in {room}");
        }
    }
}

/// A cell is made and taken apart in pieces by no more cells than in one.
#[test]
fn a_cell_in_pieces_is_one_cell() {
    let made = |code: &'static Checked| {
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let mut m = Machine::new(code, &mut host);
        let ended = m.run().map_err(Stop::from).expect("it ends");
        let made = m.rest.heap.made();
        assert_eq!(m.finish(ended, Audit::AtEnd), Ok(()));
        made
    };
    for (what, src, _) in wide(75) {
        let whole = made(loaded(&src, Audit::Never));
        let code = spilled(&src, 5, Audit::Never);
        assert_eq!(made(code), whole, "{what}");
    }
    let record = &wide(75)[0].1;
    let of = |code: &Checked, op| count(code, op) > 0;
    let (whole, pieces) = (
        loaded(record, Audit::Never),
        spilled(record, 5, Audit::Never),
    );
    assert!(of(whole, Op::OpenWide) && !of(whole, Op::UpdateWide));
    assert!(!of(pieces, Op::OpenWide) && of(pieces, Op::UpdateWide));
}

/// A recursion goes as deep through a function with slots as through any, whichever call it is, and
/// each of its frames is its window and its slots.
#[test]
fn a_recursion_with_slots_makes_the_stack_longer() {
    for (_, body, out) in DEEP {
        for room in [0, 2] {
            let code = spilled(&deep_source(body, 30), room, Audit::Never);
            let (ended, printed) = prints(code);
            assert_eq!((ended, printed.as_str()), (Ok(()), out), "{body}");
            let code = spilled(&deep_source(body, 12), room, Audit::EachInstruction);
            let (ended, _) = prints(code);
            assert_eq!(ended, Ok(()), "{body}");
        }
    }
}

/// A case for a constructor with no fields says that its value is no cell, also when that is in a
/// slot. So nothing gives up what has the value from there. The function holds so much that the
/// compiler leaves its matches as they are.
#[test]
fn a_case_for_no_fields_is_of_the_slot() {
    let held: Vec<String> = (0..210).map(|i| format!("w{i}")).collect();
    let made = held.iter().map(|w| format!("{w} = same(n + 1)\n"));
    let src = format!(
        "type T {{\nMore(next T)\nEnd\n}}\n\
         fn same(n Int) Int {{ if n > 1000 {{ same(n - 1) }} else {{ n }} }}\n\
         fn f(n Int, t T) Int {{\n{}\
         k = match t {{\nMore(_) -> 1\nEnd -> {{\n\
         u = if n % 5 == 3 {{ t }} else {{ t }}\n\
         if n % 5 > 1 {{ 2 }} else {{\nmatch u {{\nMore(_) -> 3\nEnd -> 4\n}}\n}}\n}}\n}}\n\
         s = {{\n{}}}\nk + s\n}}\n\
         pub fn main() {{\nprintln(f(1, End))\nprintln(f(3, End))\nprintln(f(1, More(End)))\n}}\n",
        made.collect::<String>(),
        sum(&held),
    );
    for room in [0, 9] {
        let code = spilled(&src, room, Audit::EachInstruction);
        assert_eq!(prints(code), (Ok(()), "424\n842\n421\n".to_string()));
    }
}

/// Where there is no room for a frame's slots the run stops as a full stack. With a little more it
/// goes a little further, until it has the room that it needs.
#[test]
fn a_spill_with_no_room_stops_with_a_full_stack() {
    for (_, body, _) in DEEP {
        let src = deep_source(body, 6);
        let want = prints(loaded(&src, Audit::Never)).1;
        let code = spilled(&src, 0, Audit::EachInstruction);
        let most = (&code.funcs).into_iter().map(|e| e.own.len()).max();
        let most = most.expect("a function");
        assert!(most > WINDOW, "{body}");
        let (mut stopped, mut limit) = (0, WINDOW);
        loop {
            let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
            let mut m = Machine::new(code, &mut host);
            m.stack_limit = limit;
            let ended = m.run().map_err(Stop::from);
            let len = m.stack.len();
            assert!(len <= limit && limit < 60 * WINDOW, "{len} of {limit}");
            match ended {
                Ok(ended) => {
                    assert_eq!(m.finish(ended, Audit::AtEnd), Ok(()));
                    drop(m);
                    let out = String::from_utf8(std::mem::take(host.out())).expect("UTF-8");
                    assert_eq!(out, want, "{limit}: {body}");
                    break;
                }
                Err(stop) => assert_eq!(stop, Stop::StackFull, "{limit}: {body}"),
            }
            stopped += 1;
            limit += 37;
        }
        assert!(stopped > 5, "{stopped}: {body}");
    }
}

/// Give `each` the programs of the repository that print the same every time, with their names.
pub(super) fn every_quiet_program(each: &mut dyn FnMut(&Program, &str)) {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut ran = 0;
    for dir in ["examples", "crates/scarlet/tests/programs"] {
        let all = std::fs::read_dir(root.join(dir)).expect("a directory");
        for path in all.map(|f| f.expect("a file").path()) {
            let Ok(src) = std::fs::read_to_string(&path) else {
                continue;
            };
            let loud = [
                "net", "http", "process", "time", "io::", "os::", "crypto", "bench",
            ];
            let Some(program) = scarlet_core::compile::compile_text(&src, None).into_runnable()
            else {
                continue;
            };
            let what = path.display().to_string();
            if loud.iter().any(|word| src.contains(word)) || what.contains("bench") {
                continue;
            }
            ran += 1;
            each(&program, &what);
        }
    }
    assert!(ran > 25, "{ran}");
}

/// The programs of the repository print what they do, with nothing in a register but where it is
/// named.
#[test]
fn every_program_prints_the_same_with_slots() {
    every_quiet_program(&mut |program, what| {
        let run = |code: Result<Checked, Stop>| prints(&code.expect("it loads"));
        let checked = crate::checked(program).expect("its counts balance");
        let plain = run(crate::code::load(checked, Audit::Never));
        for room in [0, 4] {
            let slots = run(Checked::spilled(program, (room, 2), Audit::Never));
            assert_eq!(plain, slots, "{what} in {room}");
        }
    });
}

/// A move to a slot and from one, as the machine does it.
#[test]
fn a_value_goes_to_its_slot_and_comes_back() {
    let own = frame::with_slots(70).expect("room");
    assert_eq!(slots(own), 70);
    on_a_machine(|m| {
        m.stack = vec![Value::NIL; 2 * WINDOW + 200];
        let base = 100;
        let at = |slot: usize| base as usize + WINDOW + slot;
        let cell = Value::cell(m.rest.heap.tuple(&[Value::NIL]).expect("room"));
        let (r, s) = (Reg(9), Slot(64));
        m.stack[base as usize + 9] = cell;
        assert_eq!(frame::spill(&mut m.stack, base, s, Taken(r)), Some(()));
        assert_eq!(m.stack[at(64)].bits(), cell.bits());
        let left = m.stack[base as usize + 9].bits();
        let poison = Value::POISON.bits();
        assert_eq!(left, if POISONS { poison } else { cell.bits() });
        let got = frame::unspill(&mut m.stack, base, Dst(Reg(11)), s, Leaves::Value);
        assert_eq!(got, Some(()));
        assert_eq!(m.stack[base as usize + 11].bits(), cell.bits());
        assert_eq!(m.stack[at(64)].bits(), cell.bits());
        let got = frame::unspill(&mut m.stack, base, Dst(r), s, Leaves::Nothing);
        assert_eq!(got, Some(()));
        assert_eq!(m.stack[base as usize + 9].bits(), cell.bits());
        assert_eq!(
            m.stack[at(64)].bits(),
            if POISONS { poison } else { cell.bits() }
        );
        // Nothing is where the stack does not reach.
        let far = Slot(u16::MAX);
        assert_eq!(frame::spill(&mut m.stack, base, far, Taken(r)), None);
        let got = frame::unspill(&mut m.stack, base, Dst(r), far, Leaves::Value);
        assert_eq!(got, None);
        m.rest
            .heap
            .release(cell.as_cell().expect("a cell"))
            .expect("live");
    });
}

/// Those in a row are done at once, and the run goes on behind them.
#[test]
fn moves_in_a_row_are_done_at_once() {
    let src = "fn f(a Int, b Int, c Int) Int { g(a) + b * c + a }\n\
               fn g(a Int) Int { if a > 100 { g(a - 1) } else { a } }\n\
               pub fn main() { println(f(1, 2, 3)) }\n";
    let code = spilled(src, 0, Audit::Never);
    let f = named(code, ".f");
    let start = f.pc.index();
    let row = body_of(code, f)
        .iter()
        .take_while(|ins| slot_moves(std::slice::from_ref(*ins)) == 1);
    let row = row.count();
    assert!(row > 2, "{row}");
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(code, &mut host);
    let after = |pc: usize| At { pc, base: 0 };
    for first in 0..row {
        m.stack.truncate(WINDOW);
        m.stack.fill(Value::int(7).expect("small"));
        let next = m.move_slots(after(start + first + 1), f.own);
        let next = next.map_err(|halted| halted.stop).expect("it has room");
        assert_eq!((next.pc, next.base), (start + row, 0));
        assert!(m.stack.len() >= f.own.len());
    }
}

/// An audit looks into the slots of every frame: what a slot holds keeps a cell, what is no cell is
/// none, and what is stale in the running frame is made something that nothing reads.
#[test]
fn an_audit_looks_into_the_slots() {
    let src = "import scarlet/string\n\
               type L {\n\tC(h Int, t L)\n\tN\n}\n\
               fn size(l L, n Int) Int { match l {\n\tC(_, t) -> size(t, n + 1)\n\tN -> n\n} }\n\
               fn both(l L) (Int, L) { (size(l, 0), l) }\n\
               fn made(n Int) L { if n == 0 { N } else { C(n, made(n - 1)) } }\n\
               fn g(n Int) Int { if n > 100 { g(n - 1) } else { n } }\n\
               fn f(s String, n Int) Int {\n\tt = s + \"x\"\n\tb = n == 4\n\tk = g(n)\n\
               \tif b { k + string::length(t) + string::length(s) } else { k }\n}\n\
               pub fn main() {\n\tprintln(f(\"ab\", 4))\n\tprintln(both(made(4)).0)\n}\n";
    let code = spilled(src, 0, Audit::EachInstruction);
    let mut seen = [0; 4];
    for pc in 0..code.ins.len() {
        let Some(map) = code.map_at(pc) else { continue };
        let Some(entry) = code.function_at(pc) else {
            continue;
        };
        let here = [".f", ".size"]
            .iter()
            .any(|name| entry.name.ends_with(name));
        if !here || !matches!(code.ins[pc], Ins::Audit) {
            continue;
        }
        let full: BTreeMap<Slot, Makes> = map.slots.full().collect();
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let mut m = Machine::new(code, &mut host);
        m.grow(1000).expect("room");
        let here = At {
            pc: pc + 1,
            base: 0,
        };
        for slot in (0..slots(entry.own)).map(|s| Slot(u16::try_from(s).expect("a few"))) {
            m.stack.fill(Value::int(7).expect("small"));
            assert_eq!(check_running(&mut m.stack, &m.rest, here), Ok(()), "{pc}");
            let cell = m.rest.heap.tuple(&[Value::NIL]).expect("room");
            let v = Value::cell(cell);
            m.stack.fill(Value::int(7).expect("small"));
            frame::set_slot(&mut m.stack, 0, slot, v).expect("it is there");
            let found = check_running(&mut m.stack, &m.rest, here);
            match full.get(&slot) {
                Some(Makes::Any | Makes::Int) => {
                    seen[0] += 1;
                    assert_eq!(found, Ok(()), "{pc} {slot:?}");
                }
                Some(Makes::Lent) => {
                    seen[1] += 1;
                    let to = cell.place();
                    let fault = Stop::broken(Broken::Audit(AuditFault::Lent { to }));
                    assert_eq!(found, Err(fault), "{pc} {slot:?}");
                }
                Some(Makes::NoCell) => {
                    seen[2] += 1;
                    let apart = Stop::broken(Broken::HeldApart(v.view()));
                    assert_eq!(found, Err(apart), "{pc} {slot:?}");
                }
                None => {
                    seen[3] += 1;
                    assert!(found.is_err(), "nothing holds it: {pc} {slot:?}");
                    let now = frame::slot(&m.stack, 0, slot).expect("it is there");
                    assert_eq!(now.bits(), Value::POISON.bits());
                }
            }
            m.rest.heap.release(cell).expect("live");
        }
    }
    assert!(
        seen[0] > 5 && seen[1] > 2 && seen[2] > 2 && seen[3] > 5,
        "{seen:?}"
    );
}

/// A frame that calls is paused with what is in its slots, and the audit of its callee finds it.
#[test]
fn an_audit_looks_into_the_slots_of_callers() {
    let src = "import scarlet/string\n\
               fn down(n Int) Int {\n\ts = \"n${n}\"\n\tt = \"t${n}\"\n\
               \tif n == 0 { 0 } else {\n\t\tk = down(n - 1)\n\
               \t\tk + string::length(s) + string::length(t)\n\t}\n}\n\
               pub fn main() { println(down(12)) }\n";
    for room in [0, 1, 3] {
        let code = spilled(src, room, Audit::EachInstruction);
        let (ended, out) = prints(code);
        assert_eq!((ended, out.as_str()), (Ok(()), "54\n"));
    }
}

/// A wide function passes as many arguments as a call may have, however it calls.
#[test]
fn a_wide_function_passes_250_arguments() {
    with_room(passes_250_arguments);
}

fn passes_250_arguments() {
    let (n, most) = (300, 250);
    let text = |i: usize| i % 2 == 1;
    let is = |i: usize| if text(i) { "String" } else { "Int" };
    let read = |name: &str, i: usize| match text(i) {
        true => format!("string::length({name}{i})"),
        false => format!("{name}{i}"),
    };
    let all = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>();
    let params = all(most, &|i| format!("p{i} {}", is(i))).join(", ");
    let types = all(most, &|i| is(i).to_string()).join(", ");
    let lets = all(n, &|i| match text(i) {
        true => format!("v{i} = st(x + {i})\n"),
        false => format!("v{i} = x + {i}\n"),
    });
    let args = all(most, &|i| format!("v{i}")).join(", ");
    let others = all(most, &|i| format!("v{}", i + 50)).join(", ");
    let src = format!(
        "import scarlet/string\n\
         fn st(n Int) String {{ if n > 1000000 {{ st(n - 1) }} else {{ \"s${{n}}\" }} }}\n\
         fn many({params}) Int {{\n{}}}\n\
         fn wide(x Int, f fn({types}) Int) Int {{\n{}a = many({args})\nb = f({others})\n\
         c = {{\n{}}}\n\
         if x > 5 {{ many({others}) }} else {{ if x == 2 {{ f({args}) }} else {{ a + b + c }} }}\n}}\n\
         pub fn main() {{\nprintln(wide(0, many))\nprintln(wide(2, many))\nprintln(wide(6, many))\n}}\n",
        sum(&all(most, &|i| read("p", i))),
        lets.concat(),
        sum(&all(n, &|i| read("v", i))),
    );
    let len = |i: usize| 1 + i.to_string().len();
    let of = |x: usize, from: usize, n: usize| -> usize {
        (from..from + n)
            .map(|i| if text(i) { len(x + i) } else { x + i })
            .sum()
    };
    let first = of(0, 0, most) + of(0, 50, most) + of(0, 0, n);
    let want = format!("{first}\n{}\n{}\n", of(2, 0, most), of(6, 50, most));
    for room in [None, Some(0), Some(100)] {
        let code = match room {
            None => loaded(&src, Audit::Never),
            Some(room) => spilled(&src, room, Audit::Never),
        };
        assert_eq!(prints(code), (Ok(()), want.clone()), "{room:?}");
    }
}
