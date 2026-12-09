use super::*;
use crate::OsHost;
use crate::bigint;
use crate::code::{
    Args, CallArg, CallArgs, CaptureAt, Empty, EntryPc, Hit, HitList, IntTable, Length, Lists,
    MaybeAnyHit, MaybeHit, Over, Parts, Pc, PlaceList, ReadsClosure, RegSet, Shared, Split,
    SplitWide, Start, Table, Takens, Uncounted, Uncounted4, Why, WhyId,
};
use crate::frame::{FIRST, POISONS};
use crate::frozen::{Freezing, Frozen, Lit, LitKind};
use crate::heap::{AuditFault, Cell, Ctor, Ctors, Fault, Kind, Numbering, ReadyCtor};
use crate::value::{Amount, Float, IntCase, SmallInt, Tag, View};
use num_bigint::BigInt;
use num_traits::ToPrimitive as _;
use scarlet_ir::core_ir::{FuncIdx, VariantRef};
use scarlet_ir::intrinsic::Intrinsic;
use scarlet_ir::tivec::TiVec;

mod appends;
mod arrays;
mod bits;
mod copies;
mod lengths;
mod maps;
mod probes;
mod roles;
mod sig;
mod spills;
mod texts;
mod traces;
mod update;

/// The fields the loop reads at every turn come first, where one load reaches
/// them, and the heap comes after everything else, so that its size cannot
/// move them.
#[test]
fn the_heap_is_behind_the_fields_the_loop_reads() {
    let heap = std::mem::offset_of!(Rest<'_, '_>, heap);
    assert!(heap < 256, "{heap}");
    assert_eq!(heap + size_of::<Heap>(), size_of::<Rest<'_, '_>>());
}

/// Whether none of `stack` is a cell, as when every frame on it has ended.
fn no_cell_on(stack: &[Value]) -> bool {
    stack.iter().copied().all(|v| held_cell(v).is_none())
}

/// [`no_cell_on`], where every frame has ended. Only a debug build can tell: in another a register
/// that a cell was taken from has the word.
fn ended_on(stack: &[Value]) -> bool {
    !POISONS || no_cell_on(stack)
}

/// The cell that `v` is, when it is one that a register holds and not what a debug build leaves
/// where it held one.
fn held_cell(v: Value) -> Option<Cell> {
    v.as_cell().filter(|_| v.bits() != Value::POISON.bits())
}

/// Run `src`, then release everything a finished run still holds, which
/// is the result and the globals. What is left is what reference counting
/// lost.
fn cells_left_after(src: &str) -> (String, usize) {
    cells_left_after_in(Vec::new(), Vec::new(), src)
}

fn cells_left_after_in(
    argv: Vec<String>,
    env: Vec<(String, String)>,
    src: &str,
) -> (String, usize) {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{:?}", result.diagnostics());
    let program = result.into_runnable().expect("a clean compile is runnable");
    let code = crate::code::load(
        crate::checked(&program).expect("its counts balance"),
        Audit::Never,
    )
    .expect("the program loads");
    let mut host = OsHost::new(argv, env, Vec::new());
    let mut m = Machine::new(&code, &mut host);
    let ended = m.run().expect("the program runs");
    m.let_go(ended).expect("every count is right");
    assert!(ended_on(&m.stack), "a frame's registers outlived it");
    let left = m.rest.heap.live();
    drop(m);
    let out = std::mem::take(host.out());
    (String::from_utf8(out).expect("UTF-8"), left)
}

#[test]
fn strings_made_and_joined_are_all_freed() {
    let (out, left) = cells_left_after(
        "fn greet(name String) String { \"hello, ${name}\" }\n\
             pub fn main() {\n\
             \tprintln(greet(\"world\"))\n\
             \tprintln(\"${1 + 1} and ${greet(\"you\")}\")\n\
             }\n",
    );
    assert_eq!(out, "hello, world\n2 and hello, you\n");
    assert_eq!(left, 0);
}

/// Each step makes a string and drops the last one. If a step leaked, the
/// heap would hold 10,000 cells at the end.
#[test]
fn a_loop_that_makes_strings_does_not_keep_them() {
    let (out, left) = cells_left_after(
        "fn spin(n Int, s String) String {\n\
             \tif n == 0 { s } else { spin(n - 1, \"${n}\") }\n\
             }\n\
             pub fn main() {\n\
             \tprintln(spin(10000, \"start\"))\n\
             }\n",
    );
    assert_eq!(out, "1\n");
    assert_eq!(left, 0);
}

/// Each step makes a bigger big int and drops the last, and printing one
/// makes and frees its text.
#[test]
fn big_ints_made_in_a_loop_are_all_freed() {
    let (out, left) = cells_left_after(
        "fn grow(n Int, acc Int) Int {\n\
             \tif n == 0 { acc } else { grow(n - 1, acc * 3) }\n\
             }\n\
             pub fn main() {\n\
             \tbig = grow(200, 1)\n\
             \tprintln(big > 1)\n\
             \tprintln(\"${big / big}\")\n\
             }\n",
    );
    assert_eq!(out, "True\n1\n");
    assert_eq!(left, 0);
}

/// Constructors hold references to what is in them. A list's cells, the
/// strings in them, and a record kept in a global are all freed.
#[test]
fn constructors_and_what_they_hold_are_all_freed() {
    let (out, left) = cells_left_after(
        "type L {\n\
             \tCons(h String, t L)\n\
             \tEnd\n\
             }\n\
             type Point {\n\
             \tPoint(x Int, y Int)\n\
             }\n\
             const origin = Point(x: 0, y: 0)\n\
             fn build(n Int, acc L) L {\n\
             \tif n == 0 { acc } else { build(n - 1, Cons(\"${n}\", acc)) }\n\
             }\n\
             pub fn main() {\n\
             \tprintln(build(2, End))\n\
             \t_l = build(10000, End)\n\
             \tprintln(origin)\n\
             \tprintln(Some(origin))\n\
             }\n",
    );
    assert_eq!(
        out,
        "Cons(\n  1,\n  Cons(2, End)\n)\nPoint{ x: 0, y: 0 }\nSome(\n  Point{ x: 0, y: 0 }\n)\n"
    );
    assert_eq!(left, 0);
}

/// A match's arms read fields out of the value they match, and each field
/// read holds its own reference. Walking, rebuilding and dropping lists
/// of strings leaves nothing behind.
#[test]
fn what_a_match_reads_out_is_all_freed() {
    let (out, left) = cells_left_after(
        "type L {\n\
             \tCons(h String, t L)\n\
             \tEnd\n\
             }\n\
             fn build(n Int, acc L) L {\n\
             \tif n == 0 { acc } else { build(n - 1, Cons(\"${n}\", acc)) }\n\
             }\n\
             fn rev(l L, acc L) L {\n\
             \tmatch l {\n\
             \t\tCons(h, t) -> rev(t, Cons(h, acc))\n\
             \t\tEnd -> acc\n\
             \t}\n\
             }\n\
             fn first(l L) String {\n\
             \tmatch l {\n\
             \t\tCons(h, _) -> h\n\
             \t\tEnd -> \"empty\"\n\
             \t}\n\
             }\n\
             pub fn main() {\n\
             \tl = build(1000, End)\n\
             \tprintln(first(rev(l, End)))\n\
             \tprintln(first(l))\n\
             \tprintln(first(End))\n\
             }\n",
    );
    assert_eq!(out, "1000\n1\nempty\n");
    assert_eq!(left, 0);
}

/// A closure holds its captures, and each call to it holds the closure.
/// Closures made in a loop, returned, called and dropped leave nothing.
#[test]
fn closures_and_their_captures_are_all_freed() {
    let (out, left) = cells_left_after(
        "type Box {\n\
             \tBox(s String)\n\
             }\n\
             fn greeter(name String) fn(String) String {\n\
             \tb = Box(name)\n\
             \tfn(greeting) {\n\
             \t\tmatch b {\n\
             \t\t\tBox(n) -> \"${greeting}, ${n}\"\n\
             \t\t}\n\
             \t}\n\
             }\n\
             fn spin(n Int, f fn(String) String) String {\n\
             \tif n == 0 { f(\"bye\") } else { spin(n - 1, greeter(\"${n}\")) }\n\
             }\n\
             pub fn main() {\n\
             \tprintln(greeter(\"you\")(\"hi\"))\n\
             \tprintln(spin(1000, greeter(\"start\")))\n\
             \tk = \"kept\"\n\
             \tgo = fn(n) { if n == 0 { k } else { go(n - 1) } }\n\
             \tprintln(go(100))\n\
             }\n",
    );
    assert_eq!(out, "hi, you\nbye, 1\nkept\n");
    assert_eq!(left, 0);
}

/// A tuple holds references to its elements, and reading one out takes
/// its own.
#[test]
fn tuples_and_what_they_hold_are_all_freed() {
    let (out, left) = cells_left_after(
        "fn pairs(n Int, acc (String, Int)) (String, Int) {\n\
             \tif n == 0 { acc } else { pairs(n - 1, (\"${n}\", acc.1 + n)) }\n\
             }\n\
             pub fn main() {\n\
             \tp = pairs(1000, (\"start\", 0))\n\
             \tprintln(p.0)\n\
             \tprintln(p)\n\
             \tprintln(Some((p, \"x\")))\n\
             }\n",
    );
    assert_eq!(
        out,
        "1\n(1, 500500)\nSome(\n  (\n    (1, 500500),\n    x\n  )\n)\n"
    );
    assert_eq!(left, 0);
}

/// An array shares its nodes with the arrays it was made from. Building
/// arrays of strings at both ends, walking them, joining them and keeping
/// old versions around leaves nothing once they are all dropped.
#[test]
fn arrays_and_what_they_share_are_all_freed() {
    let (out, left) = cells_left_after(
        "fn build(n Int, acc Array(String)) Array(String) {\n\
             \tif n == 0 { acc } else { build(n - 1, [..acc, \"${n}\"]) }\n\
             }\n\
             fn front(n Int, acc Array(String)) Array(String) {\n\
             \tif n == 0 { acc } else { front(n - 1, [\"${n}\", ..acc]) }\n\
             }\n\
             fn count(xs Array(String), n Int) Int {\n\
             \tmatch xs {\n\
             \t\t[] -> n\n\
             \t\t[_, ..t] -> count(t, n + 1)\n\
             \t}\n\
             }\n\
             pub fn main() {\n\
             \ta = build(2000, [])\n\
             \tb = front(2000, a)\n\
             \tc = [..b, ..a]\n\
             \tprintln(count(c, 0))\n\
             \tprintln(c[0] or \"?\")\n\
             \tprintln(a[0] or \"?\")\n\
             \tprintln(count([..a, ..[]], 0))\n\
             }\n",
    );
    assert_eq!(out, "6000\n1\n2000\n2000\n");
    assert_eq!(left, 0);
}

/// A range holds no references, and one built into an array, big ints and
/// all, is freed like any array.
#[test]
fn ranges_and_the_arrays_made_from_them_are_all_freed() {
    let (out, left) = cells_left_after(
        "fn count(xs Array(Int), n Int) Int {\n\
             \tmatch xs {\n\
             \t\t[] -> n\n\
             \t\t[_, ..t] -> count(t, n + 1)\n\
             \t}\n\
             }\n\
             pub fn main() {\n\
             \tr = 0..1000\n\
             \tprintln(count([..r, 5], 0))\n\
             \tprintln(count([..{ 9223372036854775000..9223372036854775007 }, ..r], 0))\n\
             \tprintln(r[0..3])\n\
             \tprintln(count(r, 0))\n\
             }\n",
    );
    assert_eq!(out, "1001\n1007\nOk(\n  [0, 1, 2]\n)\n1000\n");
    assert_eq!(left, 0);
}

/// A slice of a binary holds its owner, so the owner lives as long as any
/// slice of it, and no longer. A binary walked a byte at a time by a
/// pattern, slices of slices and all, leaves nothing behind.
#[test]
fn binaries_and_their_slices_are_all_freed() {
    let (out, left) = cells_left_after(
        "import scarlet/binary\n\
             fn count(b Binary, n Int) Int {\n\
             \tmatch b {\n\
             \t\t<<_, rest:binary>> -> count(rest, n + 1)\n\
             \t\t_ -> n\n\
             \t}\n\
             }\n\
             fn grow(n Int, acc Binary) Binary {\n\
             \tif n == 0 { acc } else { grow(n - 1, <<acc:binary, n:size(8)>>) }\n\
             }\n\
             pub fn main() {\n\
             \tb = grow(1000, <<>>)\n\
             \tprintln(count(b, 0))\n\
             \tkept = binary::slice_bits(b, 8, 16)\n\
             \tprintln(kept)\n\
             }\n",
    );
    assert_eq!(out, "1000\nOk(<<231, 230>>)\n");
    assert_eq!(left, 0);
}

/// A string held in a global lives until the run ends, and no longer.
#[test]
fn a_string_in_a_global_is_freed_with_the_globals() {
    let (out, left) = cells_left_after(
        "const greeting = \"hi\"\n\
             pub fn main() {\n\
             \tprintln(greeting)\n\
             \tprintln(greeting)\n\
             }\n",
    );
    assert_eq!(out, "hi\nhi\n");
    assert_eq!(left, 0);
}

/// `os.env`'s map is made once and shared, and what the host built-ins
/// hand out, errors included, holds its own references. All of it is
/// freed when the run ends.
#[test]
fn what_the_host_built_ins_make_is_all_freed() {
    let env = vec![("A".into(), "1".into()), ("B".into(), "2".into())];
    let argv = vec!["main.sca".into(), "x".into()];
    let (out, left) = cells_left_after_in(
        argv,
        env,
        "import scarlet/os\n\
             import scarlet/io\n\
             import scarlet/crypto\n\
             import scarlet/map\n\
             pub fn main() {\n\
             \tprintln(os::get_env(\"A\"))\n\
             \tprintln(map::size(os::env()))\n\
             \tprintln(os::argv())\n\
             \tprintln(match io::read_file(\"/no/such/file\") {\n\
             \t\tOk(_) -> \"read\"\n\
             \t\tErr(_) -> \"failed\"\n\
             \t})\n\
             \tprintln(match crypto::random_bytes(40) {\n\
             \t\tOk(_) -> \"random\"\n\
             \t\tErr(Nil) -> \"none\"\n\
             \t})\n\
             }\n",
    );
    assert_eq!(out, "Some(1)\n2\n[main.sca, x]\nfailed\nrandom\n");
    assert_eq!(left, 0);
}

/// Every `Doc` a read hands out shares its document's tape and strings,
/// and a parse error holds its own message. When the run ends, all of it
/// is freed.
#[test]
fn what_json_makes_is_all_freed() {
    let (out, left) = cells_left_after(
        "import scarlet/json\n\
             pub fn main() {\n\
             \tmatch json::parse(\"{\\\"a\\\": [1, {\\\"b\\\": \\\"deep\\\"}], \\\"c\\\": \\\"x\\\"}\") {\n\
             \t\tOk(d) -> {\n\
             \t\t\tprintln(json::size(json::field(d, \"a\") or d))\n\
             \t\t\t_entries = json::entries(d)\n\
             \t\t\t_elements = json::elements(json::field(d, \"a\") or d)\n\
             \t\t\tprintln(json::reencode(d))\n\
             \t\t}\n\
             \t\tErr(_) -> println(\"no\")\n\
             \t}\n\
             \tprintln(match json::parse(\"[\") {\n\
             \t\tOk(_) -> \"parsed\"\n\
             \t\tErr(_) -> \"refused\"\n\
             \t})\n\
             \tprintln(json::encode(json::Object([(\"k\", json::List([json::Integer(1), json::Str(\"v\")]))])))\n\
             }\n",
    );
    assert_eq!(
        out,
        "2\n{\"a\":[1,{\"b\":\"deep\"}],\"c\":\"x\"}\nrefused\n{\"k\":[1,\"v\"]}\n"
    );
    assert_eq!(left, 0);
}

/// A parsed head's method, target and fields are slices of the buffer
/// read, sharing it, and a decoded chunked body is one copy. When the run
/// ends, all of it is freed.
#[test]
fn what_http_parsing_makes_is_all_freed() {
    let (out, left) = cells_left_after(
        "import scarlet/http/h1\n\
             import scarlet/http/headers\n\
             import scarlet/binary\n\
             pub fn main() {\n\
             \treq = <<\"POST /x HTTP/1.1\\r\\nHost: a\\r\\nTransfer-Encoding: chunked\\r\\n\\r\\n3\\r\\nabc\\r\\n0\\r\\n\\r\\n\">>\n\
             \tmatch h1::parse_request(req, 0) {\n\
             \t\th1::Done(method, _, _, hs, _, consumed) -> {\n\
             \t\t\tprintln(binary::to_string(method))\n\
             \t\t\tprintln(headers::get(hs, <<\"host\">>))\n\
             \t\t\tprintln(h1::framing(hs))\n\
             \t\t\tprintln(binary::byte_size(h1::serialize_head(200, hs)))\n\
             \t\t\tmatch h1::chunk_decode(req, consumed, 100) {\n\
             \t\t\t\th1::ChunkedDone(body, _, _) -> println(body)\n\
             \t\t\t\th1::ChunkedNeedMore | h1::ChunkedBad(_) -> println(\"no body\")\n\
             \t\t\t}\n\
             \t\t}\n\
             \t\th1::NeedMore | h1::Bad(_) -> println(\"no head\")\n\
             \t}\n\
             }\n",
    );
    assert_eq!(out, "Ok(POST)\nSome(<<97>>)\nChunked\n56\n<<97, 98, 99>>\n");
    assert_eq!(left, 0);
}

/// Every version of a map shares nodes with the one it came from, and
/// what a lookup or a listing hands out holds its own references. When
/// the run ends, all of it is freed.
#[test]
fn maps_and_what_they_hold_are_all_freed() {
    let (out, left) = cells_left_after(
        "import scarlet/map\n\
             fn fill(m map::Map(String, String), n Int) map::Map(String, String) {\n\
             \tif n == 0 { m } else { fill(map::set(m, \"k${n}\", \"v${n}\"), n - 1) }\n\
             }\n\
             fn drain(m map::Map(String, String), n Int) map::Map(String, String) {\n\
             \tif n == 0 { m } else { drain(map::delete(m, \"k${n}\"), n - 2) }\n\
             }\n\
             pub fn main() {\n\
             \tfull = fill(map::new(), 400)\n\
             \thalf = drain(full, 400)\n\
             \tprintln(\"${map::size(full)} ${map::size(half)}\")\n\
             \tprintln(map::get(half, \"k7\"))\n\
             \tprintln(map::get(half, \"k8\"))\n\
             \t_keys = map::keys(half)\n\
             \t_pairs = map::to_list(map::set(half, \"k7\", \"again\"))\n\
             \tprintln(full == half)\n\
             \tnested = map::set(map::new(), half, [full])\n\
             \tprintln(map::has(nested, drain(full, 400)))\n\
             }\n",
    );
    assert_eq!(out, "400 200\nSome(v7)\nNone\nFalse\nTrue\n");
    assert_eq!(left, 0);
}

/// A field held in different slots is read through a `match` on the
/// variant. The strings read, the values read from, and the ones a spread
/// builds are all freed.
#[test]
fn fields_read_by_name_are_all_freed() {
    let (out, left) = cells_left_after(
        "type S {\n\tA(name String, n Int, tag String)\n\tB(tag String, name String)\n}\n\
             fn both(s S) String { \"${s.name}/${s.tag}\" }\n\
             pub fn main() {\n\
             \tb = B(tag: \"x\", name: \"bee\")\n\
             \ta = A(..b, n: 1)\n\
             \tprintln(both(b))\n\
             \tprintln(both(a))\n\
             \tprintln(both(A(..a, name: \"aye\", n: 2)))\n\
             }\n",
    );
    assert_eq!(out, "bee/x\nbee/x\naye/x\n");
    assert_eq!(left, 0);
}

/// Load `src`, run it, and hand the machine and the finished run to
/// `check`.
fn after_running(src: &str, check: impl FnOnce(&mut Machine<'_, '_>, Ended)) {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{:?}", result.diagnostics());
    let program = result.into_runnable().expect("a clean compile is runnable");
    let code = crate::code::load(
        crate::checked(&program).expect("its counts balance"),
        Audit::Never,
    )
    .expect("the program loads");
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(&code, &mut host);
    let ended = m.run().expect("the program runs");
    check(&mut m, ended);
}

/// A program whose one global holds a cell when it ends.
const HOLDS_A_CELL: &str = "const kept = [\"a\", \"b\"]\npub fn main() {\n\tprintln(kept)\n}\n";

fn held_by_a_global(m: &Machine<'_, '_>) -> Cell {
    m.rest
        .globals
        .iter()
        .find_map(|v| v.as_cell())
        .expect("a global holding a cell")
}

#[test]
fn an_audit_of_a_run_with_every_count_right_finds_nothing() {
    after_running(HOLDS_A_CELL, |m, ended| {
        assert!(m.rest.heap.live() > 0, "the global still holds its array");
        assert_eq!(m.finish(ended, Audit::AtEnd), Ok(()));
        assert_eq!(m.rest.heap.live(), 0);
    });
}

/// A run that is not audited ends well whatever its heap holds, and
/// lets go of nothing.
#[test]
fn a_run_that_is_not_audited_leaves_its_heap_alone() {
    after_running(HOLDS_A_CELL, |m, ended| {
        let cell = held_by_a_global(m);
        m.rest.heap.share(cell).expect("a live cell");
        let live = m.rest.heap.live();
        assert_eq!(m.finish(ended, Audit::Never), Ok(()));
        assert_eq!(m.rest.heap.live(), live);
    });
}

/// A count one too high means a cell nothing will ever free. The audit says
/// which cell, what its count is and how many hold it.
#[test]
fn an_audit_names_the_cell_a_lost_release_left() {
    after_running(HOLDS_A_CELL, |m, ended| {
        let cell = held_by_a_global(m);
        m.rest.heap.share(cell).expect("a live cell");
        let fault = AuditFault::Miscounted {
            cell: cell.place(),
            count: 2,
            holders: 1,
        };
        assert_eq!(
            m.finish(ended, Audit::AtEnd),
            Err(Stop::broken(Broken::Audit(fault)))
        );
    });
}

/// A count one too low means a cell freed while something still holds it.
#[test]
fn an_audit_finds_a_reference_to_a_freed_cell() {
    after_running(HOLDS_A_CELL, |m, ended| {
        let cell = held_by_a_global(m);
        m.rest.heap.release(cell).expect("the global's reference");
        let fault = AuditFault::Dangling {
            holder: None,
            to: cell.place(),
        };
        assert_eq!(
            m.finish(ended, Audit::AtEnd),
            Err(Stop::broken(Broken::Audit(fault)))
        );
    });
}

/// The case no release can find: the freed space is a new cell, so the old
/// holder and the new one hold the same cell and its count is 1.
#[test]
fn an_audit_finds_a_freed_cell_handed_out_again() {
    after_running(HOLDS_A_CELL, |m, ended| {
        let cell = held_by_a_global(m);
        m.rest.heap.release(cell).expect("the global's reference");
        let again = m.rest.heap.owner(5, 0);
        assert_eq!(again, cell);
        assert_eq!(m.rest.heap.audit(m.rest.globals.iter().copied()), Ok(()));
        m.rest.globals.push(Value::cell(again));
        let fault = AuditFault::Miscounted {
            cell: cell.place(),
            count: 1,
            holders: 2,
        };
        assert_eq!(
            m.finish(ended, Audit::AtEnd),
            Err(Stop::broken(Broken::Audit(fault)))
        );
    });
}

/// Cells that hold each other have the counts they should, so it takes the
/// end of the run, when nothing outside the heap is left, to see them. No
/// Scarlet program can make them.
#[test]
fn an_audit_finds_cells_that_hold_each_other() {
    after_running(HOLDS_A_CELL, |m, ended| {
        let a = m.rest.heap.tuple(&[Value::NIL]).expect("room");
        let b = m.rest.heap.tuple(&[Value::cell(a)]).expect("room");
        m.rest.heap.data_mut(a)[0] = Value::cell(b).bits();
        assert_eq!(
            m.finish(ended, Audit::AtEnd),
            Err(Stop::broken(Broken::CellsLeft { cells: 2 }))
        );
    });
}

/// A run's roots are its registers, its globals and `os.env`'s map. With any one
/// of them left out, the cell it holds would look as if its count were too high.
#[test]
fn an_audit_is_told_of_every_reference_a_run_holds() {
    after_running("pub fn main() {\n\tNil\n}\n", |m, _| {
        let cells: Vec<Cell> = (0..5)
            .map(|_| m.rest.heap.tuple(&[Value::NIL]).expect("room"))
            .collect();
        let [closure, reg, above, global, env] = cells[..] else {
            panic!("five cells");
        };
        let miscounted = |cell: Cell| {
            Err(Stop::broken(Broken::Audit(AuditFault::Miscounted {
                cell: cell.place(),
                count: 1,
                holders: 0,
            })))
        };
        let audit = |m: &Machine<'_, '_>, last| check(&m.stack, &m.rest, last);
        let last = m.stack.len() - 1;
        let held = [(1, closure, reg), (2, reg, above), (last, above, global)];
        for (at, cell, next) in held {
            assert_eq!(audit(m, Value::NIL), miscounted(cell));
            assert_eq!(
                audit(m, Value::cell(cell)),
                miscounted(next),
                "as the result"
            );
            m.stack[at] = Value::cell(cell);
            assert_eq!(audit(m, Value::NIL), miscounted(next), "in register {at}");
        }
        m.rest.globals.push(Value::cell(global));
        assert_eq!(audit(m, Value::NIL), miscounted(env));
        m.rest.env = Some(env);
        assert_eq!(audit(m, Value::NIL), Ok(()));
    });
}

/// An `Audit` passes between any two instructions that leave every count
/// right, and stops the run at the first that finds one wrong.
#[test]
fn an_audit_instruction_stops_where_a_count_is_wrong() {
    let mut ins = an_array_in_r1().to_vec();
    ins.extend([
        Ins::Audit,
        mv(2, 1, false),
        Ins::Audit,
        drop_of(2),
        Ins::Audit,
        ret(1),
    ]);
    after(3, ins, the_only_cell_left);

    let shared_once_too_often = |heap: &mut Heap| {
        let cell = heap.tuple(&[Value::NIL]).expect("room");
        heap.share(cell).expect("a live cell");
        Some(Value::cell(cell))
    };
    after_given(
        1,
        vec![Ins::Audit, ret(0)],
        shared_once_too_often,
        |_, got| {
            let Err(Stop::BadProgram(why)) = got else {
                panic!("the audit finds the count");
            };
            assert!(
                why.to_string().ends_with("has a count of 2 and 1 holders"),
                "{why}"
            );
        },
    );
}

/// A check of what was written passes for what it says may be there and stops
/// the run for a cell that may not. A big Int is a cell that an Int may be.
#[test]
fn a_check_stops_where_a_cell_is_not_what_its_type_says() {
    let check = |may| Ins::AuditMade {
        src: Src(r(0)),
        may,
    };
    let kinds = [Makes::NoCell, Makes::Int, Makes::Any];
    // For each of the kinds, whether the run stops.
    let stops = |given: fn(&mut Heap) -> Value| {
        kinds.map(|may| {
            let (mut view, mut stopped) = (None, None);
            let body = vec![check(may), ret(0)];
            after_given(
                1,
                body,
                |heap| {
                    let v = given(heap);
                    view = Some(v.view());
                    Some(v)
                },
                |m, got| match got {
                    Ok(v) => m.rest.release(v).expect("a live value"),
                    Err(why) => stopped = Some(why),
                },
            );
            if stopped.is_some() {
                let why = view.map(|v| Stop::broken(Broken::UnexpectedCell(v)));
                assert_eq!(stopped, why);
            }
            stopped.is_some()
        })
    };
    let big = |heap: &mut Heap| {
        let n = int::op(
            heap,
            Arith::Mul,
            Value::int(1 << 49).expect("small"),
            Value::int(8).expect("small"),
        );
        n.expect("room")
    };
    for fine in [
        |_: &mut Heap| Value::NIL,
        |_: &mut Heap| Value::bool(true),
        |_: &mut Heap| Value::float(1.5),
        |_: &mut Heap| Value::int(7).expect("small"),
    ] {
        assert_eq!(stops(fine), [false, false, false]);
    }
    assert_eq!(stops(big), [true, false, false]);
    let tuple = |heap: &mut Heap| Value::cell(heap.tuple(&[Value::NIL]).expect("room"));
    assert_eq!(stops(tuple), [true, true, false]);
}

/// An instruction that takes another reference to a freed cell stops there,
/// before it writes the value anywhere.
#[test]
fn a_share_of_a_freed_cell_stops_the_instruction() {
    let freed = |heap: &mut Heap| {
        let cell = heap.tuple(&[Value::NIL]).expect("room");
        heap.release(cell).expect("a live cell");
        Some(Value::cell(cell))
    };
    let held = || Args::new(&shared(&[r(0)])).expect("room for one");
    let shares = [
        mv(1, 0, false),
        Ins::Tuple {
            dst: Dst(r(1)),
            elements: held(),
        },
        Ins::TupleWide {
            dst: Dst(r(1)),
            elements: crate::code::ArgList(2),
        },
        Ins::Closure {
            func: FuncIdx(0),
            dst: Dst(r(1)),
            captures: held(),
        },
        Ins::CtorWide {
            dst: Dst(r(1)),
            ctor: ctors().1[0],
            fields: crate::code::ArgList(2),
        },
        array_of(1, &[0]),
        Ins::SetGlobal {
            slot: GlobalSlot(0),
            src: Arg::shared(r(0)),
        },
        Ins::Ctor {
            ctor: ctors().1[0],
            dst: Dst(r(1)),
            fields: held(),
        },
        Ins::Call {
            own: Room(4),
            to: EntryPc(START),
            dst: Dst(r(1)),
            args: CallArgs::new(&[CallArg::shares(r(0))]).expect("room for one"),
        },
        Ins::Call1Share {
            back: Back::new(Room(4), Dst(r(1))),
            to: EntryPc(START),
            a: CallArg::shares(r(0)),
        },
        Ins::CallWide {
            dst: Dst(r(1)),
            own: Room(4),
            to: EntryPc(START),
            args: CallList(2),
        },
    ];
    for share in shares {
        let what = format!("{share:?}");
        after_given(2, vec![share, ret(1)], freed, |m, got| {
            assert!(
                matches!(got, Err(ref stop) if *stop == Stop::broken(Broken::DeadCell)),
                "{what}"
            );
            assert_eq!(m.rest.heap.live(), 0, "{what}");
            let given = usize::from(r(0).0);
            let (below, above) = m.stack.split_at(given);
            let written = no_cell_on(below) && no_cell_on(&above[1..]);
            assert!(written, "{what} wrote the freed cell somewhere");
            assert!(no_cell_on(&m.rest.globals), "{what} wrote the freed cell");
        });
    }
}

/// The second read of a big Int constant finds the cell the first one made,
/// and the end of the run frees it.
#[test]
fn a_big_int_constant_is_made_once() {
    let big = |dst| Ins::BigInt {
        dst: Dst(r(dst)),
        n: i64::MAX,
        id: scarlet_ir::core_ir::ConstId(3),
    };
    let body = vec![big(0), big(1), big(0), Ins::Audit, ret(1)];
    after(2, body, |m, got| {
        let v = got.expect("the function returns");
        assert_eq!(m.rest.heap.made(), 1);
        assert_eq!(m.rest.heap.live(), 1);
        assert_eq!(
            m.rest.int_of(v).map(crate::bigint::Int::big),
            Ok(i64::MAX.into())
        );
        assert_eq!(m.finish(Ended { last: v }, Audit::AtEnd), Ok(()));
        assert_eq!(m.rest.heap.live(), 0);
    });
}

/// A register that names a cell that was freed is found by whatever gives it up: a write that says
/// it is over it, a drop, a return and a tail call. Nothing else finds it, because nothing else
/// looks there.
#[test]
fn a_register_holding_a_freed_cell_stops_the_instruction_that_gives_it_up() {
    after_running(HOLDS_A_CELL, |m, _| {
        let cell = held_by_a_global(m);
        m.rest.heap.release(cell).expect("the global's reference");
        let stale = Value::cell(cell);
        let mut win = window(&mut m.stack, 0).expect("a window");
        let heap = &mut m.rest.heap;
        let mut gone = crate::code::RegSet::default();
        gone.add(r(0));
        win.receive(&[stale]);
        assert_eq!(win.put_over(heap, r(0), Value::NIL), Err(DeadCell));
        win.receive(&[stale]);
        assert_eq!(win.drop(heap, Dead(r(0))), Err(DeadCell));
        win.receive(&[stale]);
        let of = crate::code::Gone::of(&mut gone.clone());
        assert_eq!(win.leave(heap, of), Err(DeadCell));
        win.receive(&[stale]);
        let rewritten = win.rewrite(heap, &[r(0)], &[], Value::NIL);
        assert_eq!(rewritten, Err(DeadCell));
        win.run_as(stale);
        let rewritten = win.rewrite(heap, &[CLOSURE], &[], Value::NIL);
        assert_eq!(rewritten, Err(DeadCell));
        win.run_as(stale);
        win.receive(&[stale, stale]);
        win.put(Dst(r(0)), Value::NIL);
        win.hit(Hit(r(1)), Value::NIL);
        assert_eq!(win.leave(heap, crate::code::Gone::default()), Ok(()));
        assert_eq!(win.rewrite(heap, &[], &[stale], Value::NIL), Ok(()));
        assert_eq!(Stop::from(DeadCell), Stop::broken(Broken::DeadCell));
    });
}

/// Each of `regs`, shared.
fn shared(regs: &[Reg]) -> Vec<Arg<Reg>> {
    regs.iter().copied().map(Arg::shared).collect()
}

/// The register a test calls `r<n>`, which is the one for value `n` of a
/// function that takes its arguments in `r0` and up.
fn r(n: u8) -> Reg {
    Reg(FIRST.0 + n)
}

/// Where the functions these tests run start: past the `Halt`.
const START: u32 = 1;

/// Instruction `i` of the function a test runs.
fn pc(i: u32) -> Pc {
    Pc(START + i)
}

/// A constructor of no type in particular.
const SOME_VARIANT: VariantRef = VariantRef {
    type_id: scarlet_ir::TypeId(263),
    variant_idx: 1,
};

/// A program's constructors, and the two there are: [`SOME_VARIANT`], which
/// has one field, and the variant after it, which has two.
fn ctors() -> (Ctors, [Ctor; 2]) {
    let mut numbering = Numbering::default();
    let pair = VariantRef {
        variant_idx: 2,
        ..SOME_VARIANT
    };
    let one = numbering.add(SOME_VARIANT, 1).expect("the first");
    let two = numbering.add(pair, 2).expect("the second");
    (numbering.finish(), [one, two])
}

/// A program of one function of `params` parameters that holds `values` values
/// and keeps the closure it runs as. It lives as long as the tests do, so that
/// any machine may run it.
fn function(params: usize, values: u16, body: Vec<Ins<Reg>>) -> &'static Checked {
    function_that(ReadsClosure::Captures, params, values, body)
}

/// [`function`], of a function that reads `reads` of its closure.
fn function_that(
    reads: ReadsClosure,
    params: usize,
    values: u16,
    body: Vec<Ins<Reg>>,
) -> &'static Checked {
    let wide = vec![Arg {
        reg: r(0),
        moved: true,
    }];
    let lists = Lists {
        regs: Vec::new(),
        args: vec![
            wide.into_boxed_slice(),
            Box::new([]),
            Box::new([Arg::shared(r(0))]),
        ],
        calls: vec![
            Box::new([CallArg::takes(r(0))]),
            Box::new([]),
            Box::new([CallArg::shares(r(0))]),
        ],
        dsts: Vec::new(),
        sets: Vec::new(),
        ..Lists::default()
    };
    function_of(reads, params, values, body, lists, ctors().0)
}

/// [`function_that`], whose instructions name these lists, in a program with
/// these constructors.
fn function_of(
    reads: ReadsClosure,
    params: usize,
    values: u16,
    body: Vec<Ins<Reg>>,
    lists: Lists<Reg>,
    ctors: Ctors,
) -> &'static Checked {
    let code = code_of(reads, params, values, body, lists, ctors);
    Box::leak(Box::new(Checked::finished(code)))
}

/// What [`function_of`] makes it of.
fn code_of(
    reads: ReadsClosure,
    params: usize,
    values: u16,
    body: Vec<Ins<Reg>>,
    lists: Lists<Reg>,
    ctors: Ctors,
) -> Code {
    // The same for every function, and slow to make.
    static EMPTY: std::sync::OnceLock<&'static Checked> = std::sync::OnceLock::new();
    let empty = EMPTY.get_or_init(|| loaded("pub fn main() {\n\tNil\n}\n", Audit::Never));
    let halt = Ins::Halt { src: Taken(RESULT) };
    let ins: Vec<_> = std::iter::once(halt).chain(body).collect();
    let entry = || Entry {
        name: "test.function".to_string(),
        pc: EntryPc(START),
        end: Pc(u32::try_from(ins.len()).expect("a short function")),
        params,
        results: 1,
        own: Room(values + 2),
        closure: reads,
    };
    let funcs = std::iter::once(entry()).collect();
    let starts = vec![Start::of(&entry())];
    let toplevels = vec![entry()];
    let (frozen, _, of_nothing) = frozen();
    Code {
        ins,
        lists,
        frozen,
        whys: vec![Why::Broken(Broken::NoArm)],
        funcs,
        starts,
        toplevels,
        main: None,
        globals: 1,
        within: Default::default(),
        types: empty.types.clone(),
        ctors,
        names: TiVec::new(),
        abi: empty.abi,
        empty: of_nothing,
    }
}

/// The literals of every program that [`function_of`] makes: the string `new`, the
/// binary `<<5:size(3)>>` and the string `newt`.
fn literals() -> (Frozen, [Lit; 3]) {
    let (frozen, spelt, _) = frozen();
    (frozen, spelt)
}

/// [`literals`], with those that every program has.
fn frozen() -> (Frozen, [Lit; 3], Empty) {
    let mut freezing = Freezing::default();
    let string = freezing.string("new").expect("room");
    let binary = freezing.binary(&[0b1010_0000], 3).expect("room");
    let longer = freezing.string("newt").expect("room");
    let empty = Empty::new(&mut freezing).expect("room");
    (freezing.finish(), [string, binary, longer], empty)
}

/// Run `body` as a function that holds `values` values and takes nothing,
/// and hand the machine and what the call gave to `check`.
fn after(
    values: u16,
    body: Vec<Ins<Reg>>,
    check: impl FnOnce(&mut Machine<'_, '_>, Result<Value, Stop>),
) {
    after_given(values, body, |_| None, check);
}

/// [`after`], for a function that takes in `r0` what `given` makes in the
/// machine's heap, when it makes something. The machine has one global, which
/// holds `Nil`.
fn after_given(
    values: u16,
    body: Vec<Ins<Reg>>,
    given: impl FnOnce(&mut Heap) -> Option<Value>,
    check: impl FnOnce(&mut Machine<'_, '_>, Result<Value, Stop>),
) {
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let code = function(1, values, body);
    let mut m = Machine::new(code, &mut host);
    let args: Vec<Value> = given(&mut m.rest.heap).into_iter().collect();
    let got = m.calls(&code.toplevels[0], &args);
    check(&mut m, got);
}

fn constant(dst: u8, value: Value) -> Ins<Reg> {
    Ins::Const {
        dst: Dst(r(dst)),
        value,
    }
}

fn int(dst: u8, n: i64) -> Ins<Reg> {
    constant(dst, Value::int(n).expect("small"))
}

fn ret(src: u8) -> Ins<Reg> {
    Ins::Ret { src: Taken(r(src)) }
}

fn drop_of(n: u8) -> Ins<Reg> {
    Ins::Drop { reg: Dead(r(n)) }
}

fn mv(dst: u8, src: u8, moved: bool) -> Ins<Reg> {
    Ins::Move {
        dst: Dst(r(dst)),
        src: Arg { reg: r(src), moved },
    }
}

fn array_of(dst: u8, elements: &[u8]) -> Ins<Reg> {
    let elements: Vec<Reg> = elements.iter().copied().map(r).collect();
    Ins::Array {
        dst: Dst(r(dst)),
        elements: Args::new(&shared(&elements)).expect("a few elements"),
    }
}

fn len_of(dst: u8, src: u8) -> Ins<Reg> {
    Ins::ArrayLen {
        dst: Dst(r(dst)).into(),
        src: Src(r(src)),
    }
}

/// `r1` gets a new array of one element.
fn an_array_in_r1() -> [Ins<Reg>; 2] {
    [constant(0, Value::NIL), array_of(1, &[0])]
}

/// The cell a finished call returned, after checking that the frame left
/// nothing behind and that giving the result up empties the heap.
fn the_only_cell_left(m: &mut Machine<'_, '_>, got: Result<Value, Stop>) {
    let v = got.expect("the function returns");
    let cell = v.as_cell().expect("an array");
    assert_eq!(m.rest.heap.unique(cell), Ok(true));
    assert!(ended_on(&m.stack));
    assert_eq!(m.rest.release(v), Ok(()));
    assert_eq!(m.rest.heap.live(), 0);
}

/// A cell of every kind there is, some long, each with three words or more but
/// the pair, and how many values it starts with.
fn a_cell_of_each_kind(heap: &mut Heap) -> Vec<(Cell, usize)> {
    let nil = Value::NIL;
    let kinds = [
        (Kind::String, 5, 0),
        (Kind::String, 300, 0),
        (Kind::BigInt, 5, 0),
        (Kind::Range, 5, 0),
        (Kind::Binary, 5, 0),
        (Kind::Binary, 300, 0),
        (Kind::Handle, 5, 0),
        (Kind::BinarySlice, 3, 1),
        (Kind::Tuple, 5, 5),
        (Kind::Tuple, 253, 253),
        (Kind::Tuple, 300, 300),
        (Kind::ArrayFlat, 5, 4),
        (Kind::ArrayFlat, 33, 32),
        (Kind::ArrayRoot, 7, 4),
        (Kind::ArrayBranch, 32, 32),
        (Kind::Map, 5, 0),
        (Kind::MapNode, 5, 0),
        (Kind::MapCollision, 5, 0),
        (Kind::MapCollision, 300, 0),
    ];
    let mut all: Vec<(Cell, usize)> = kinds
        .into_iter()
        .map(|(kind, words, values)| {
            let words = vec![nil.bits(); words];
            (heap.make(kind, &words).expect("room"), values)
        })
        .collect();
    let pair = ctors().1[1];
    all.extend([
        (heap.ctor(pair, &[nil; 2]).expect("room"), 2),
        (heap.closure(FuncIdx(0), &[nil; 4]).expect("room"), 5),
        (heap.closure(FuncIdx(0), &[nil; 299]).expect("room"), 300),
    ]);
    all
}

/// A lent field is the one that a read with a reference gives, and its count is as it was.
#[test]
fn a_lent_field_gets_no_reference() {
    let (dst, src) = (Dst(r(1)), Src(r(0)));
    on_a_machine(|m| {
        // The last is out of the interpreter's reach, and the wide one is in a box.
        for (fields, index) in [(1, 0), (3, 1), (3, 2), (270, 4), (270, 269), (9000, 8999)] {
            let (held, lent) = (
                stores(
                    Ins::Field {
                        dst,
                        src,
                        at: FieldAt::new(index),
                    },
                    1,
                ),
                stores(
                    Ins::FieldLent {
                        dst,
                        src,
                        at: FieldAt::new(index),
                    },
                    1,
                ),
            );
            let heap = &mut m.rest.heap;
            let part = heap.tuple(&[Value::NIL]).expect("room");
            let mut all = vec![Value::NIL; fields];
            all[usize::from(index)] = Value::cell(part);
            let whole = heap.tuple(&all).expect("room");
            for (code, unique) in [(lent, true), (held, false)] {
                m.rest.runs(code);
                m.rest.heap.own(Value::cell(whole)).expect("live");
                let got = m.calls(&code.toplevels[0], &[Value::cell(whole)]);
                assert_eq!(got.map(Value::bits), Ok(Value::cell(part).bits()));
                assert_eq!(m.rest.heap.unique(part), Ok(unique), "{index}");
            }
            assert_eq!(m.rest.heap.release(part), Ok(()));
            // A read over the cell itself gives that up.
            let over = Ins::FieldOver {
                dst: Over(r(0)),
                src,
                at: FieldAt::new(index),
            };
            let over = stores(over, 0);
            m.rest.runs(over);
            let got = m.calls(&over.toplevels[0], &[Value::cell(whole)]);
            assert_eq!(got.map(Value::bits), Ok(Value::cell(part).bits()));
            assert_eq!(m.rest.heap.live(), 1, "{index}");
            assert_eq!(m.rest.heap.release(part), Ok(()));
            assert_eq!(m.rest.heap.live(), 0, "{index}");
        }
    });
}

/// A field is read from any cell that starts with that many values. The
/// instruction does not ask which kind it is, because the type checker has.
/// Any other cell, whatever words it has there, and any other value stops the
/// run.
#[test]
fn a_field_that_is_not_there_stops_the_run() {
    let read = |index| {
        let field = Ins::Field {
            dst: Dst(r(1)),
            src: Src(r(0)),
            at: FieldAt::new(index),
        };
        let lent = Ins::FieldLent {
            dst: Dst(r(1)),
            src: Src(r(0)),
            at: FieldAt::new(index),
        };
        [stores(field, 1), stores(lent, 1)]
    };
    let indices = [0, 1, 2, 4, 5, 252, 253, 254, 299, 300, u16::MAX];
    on_a_machine(|m| {
        for (index, code) in indices
            .into_iter()
            .flat_map(|i| read(i).map(|code| (i, code)))
        {
            let stop = || Err(Stop::broken(Broken::NoField { index }));
            for v in one_of_each_kind(&mut m.rest.heap) {
                if v.as_cell().is_none() {
                    assert_eq!(call(m, code, &[v]).map(Value::bits), stop());
                } else {
                    assert_eq!(m.rest.release(v), Ok(()));
                }
            }
            for (cell, values) in a_cell_of_each_kind(&mut m.rest.heap) {
                let kind = m.rest.heap.kind(cell);
                let has = usize::from(index) < values;
                let got = call(m, code, &[Value::cell(cell)]).map(Value::bits);
                if has {
                    assert!(got.is_ok(), "{kind:?} {index}");
                } else {
                    assert_eq!(got, stop(), "{kind:?} {index}");
                }
            }
            assert_eq!(m.rest.heap.live(), 0, "{index}");
        }
    });
}

/// A capture is read from whatever cell is in the closure's register, at its
/// index plus one. The instruction does not ask whether that is a closure,
/// because a call puts nothing else there (`Rest::callee`). A cell that does
/// not start with that many values has no such capture.
#[test]
fn a_capture_that_is_not_there_stops_the_run() {
    for index in [0, 3, 4, 5, 251, 252, 253, 298, 299, 300, 70_000, u32::MAX] {
        let read = Ins::GetCapture {
            dst: Dst(r(0)),
            at: CaptureAt::new(index),
        };
        let code = stores(read, 0);
        on_a_machine(|m| {
            m.rest.runs(code);
            for (cell, values) in a_cell_of_each_kind(&mut m.rest.heap) {
                let kind = m.rest.heap.kind(cell);
                let has = (index as usize).saturating_add(1) < values;
                m.stack[usize::from(CLOSURE.0)] = Value::cell(cell);
                let got = m.calls(&code.toplevels[0], &[]).map(Value::bits);
                if has {
                    assert!(got.is_ok(), "{kind:?} {index}");
                } else {
                    let func = code.toplevels[0].name.clone();
                    let stop = Err(Stop::broken(Broken::NoCapture { func, index }));
                    assert_eq!(got, stop, "{kind:?} {index}");
                }
                m.stack[usize::from(CLOSURE.0)] = Value::NIL;
                assert_eq!(emptied(m), Ok(()));
                assert_eq!(m.rest.heap.release(cell), Ok(()));
            }
            assert_eq!(m.rest.heap.live(), 0, "{index}");
        });
    }
}

/// A constructor the program does not list has no name to show, and a cell with
/// no constructor of the heap's or a closure with no function is one nothing
/// can show. Each stops the run and says which.
#[test]
fn a_value_with_no_name_stops_the_run() {
    on_a_machine(|m| {
        let nil = Value::NIL;
        let heap = &mut m.rest.heap;
        let one = heap.ctor(ctors().1[0], &[nil]).expect("room");
        let closure = heap.closure(FuncIdx(0), &[nil]).expect("room");
        heap.data_mut(closure)[0] = nil.bits();
        let shown = |v| m.rest.show(v);
        let unlisted = Err(Stop::broken(Broken::NoCtor(SOME_VARIANT)));
        assert_eq!(shown(Value::nullary(SOME_VARIANT)), unlisted);
        assert_eq!(shown(Value::cell(one)), unlisted);
        let no_function = Err(Stop::broken(Broken::ClosureCell));
        assert_eq!(shown(Value::cell(closure)), no_function);
        m.rest.heap = Heap::default();
        let unknown = m.rest.heap.ctor(ctors().1[0], &[nil]).expect("room");
        let got = m.rest.show(Value::cell(unknown));
        assert_eq!(got, Err(Stop::broken(Broken::CtorCell)));
        assert_eq!(m.rest.heap.release(unknown), Ok(()));
    });
}

/// The JSON built-ins know a document and a tree by which constructor each is,
/// and not by its variant: a constructor of another type stops the run, with
/// fields or without, whatever its number.
#[test]
fn a_json_built_in_on_another_constructor_stops_the_run() {
    let src = "import scarlet/json\npub fn main() {\n\tprintln(json::parse(\"1\"))\n}\n";
    let result = scarlet_core::compile::compile_text(src, None);
    let program = result.into_runnable().expect("a clean compile is runnable");
    let code = crate::code::load(
        crate::checked(&program).expect("its counts balance"),
        Audit::Never,
    )
    .expect("it loads");
    let json = code.abi.json.expect("the json types");
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(&code, &mut host);
    let mut call = |i: Intrinsic, ctor: Option<Ctor>, plain: Value| {
        let fields = [Value::NIL; 3];
        let v = match ctor {
            Some(ctor) => Value::cell(m.rest.heap.ctor(ctor, &fields).expect("room")),
            None => plain,
        };
        let mut frame = [Value::NIL; WINDOW];
        frame[2] = v;
        let got = m.rest.builtin(i, &frame, &[r(0)]).map(Value::bits);
        (v.view(), got)
    };
    let (doc, error) = (json.doc.ctor(), json.parse_error.ctor());
    let (some, err) = (code.abi.some.ctor(), code.abi.err.ctor());
    let others = [error, json.boolean.ctor(), json.number.ctor(), some];
    for ctor in others.map(Some).into_iter().chain([None]) {
        let (view, got) = call(Intrinsic::JsonKind, ctor, json.null);
        assert_eq!(got, Err(Stop::broken(Broken::NotADoc(view))), "{ctor:?}");
    }
    let others = [doc, error, some, err];
    for ctor in others.map(Some).into_iter().chain([None]) {
        let plain = json.reasons.unexpected_end;
        assert_eq!(plain.tag(), json.null.tag(), "of the same number");
        let (view, got) = call(Intrinsic::JsonEncode, ctor, plain);
        assert_eq!(got, Err(Stop::broken(Broken::NotJson(view))), "{ctor:?}");
    }
    let (_, got) = call(Intrinsic::JsonEncode, None, json.null);
    assert!(got.is_ok());
}

/// What built-in `i` gives for `values`.
fn built_in(m: &mut Machine<'_, '_>, i: Intrinsic, values: &[Value]) -> Result<Value, Stop> {
    let mut frame = [Value::NIL; WINDOW];
    frame[2..2 + values.len()].copy_from_slice(values);
    let regs: Vec<Reg> = (0..values.len() as u8).map(r).collect();
    m.rest.builtin(i, &frame, &regs)
}

/// A built-in of strings stops the run on what is none, wherever it is given.
#[test]
fn a_string_built_in_on_no_string_stops_the_run() {
    on_a_machine(|m| {
        let text = Value::cell(m.rest.heap.string(b"a text").expect("room"));
        let owner = crate::binary::from_bytes(&mut m.rest.heap, b"bytes").expect("room");
        for v in [
            Value::NIL,
            Value::float(3.0),
            Value::EMPTY_ARRAY,
            Value::cell(owner),
        ] {
            let wrong = Err(Stop::broken(Broken::NotString(v.view())));
            for i in [
                Intrinsic::StringLength,
                Intrinsic::StringTrim,
                Intrinsic::StringToGraphemes,
                Intrinsic::IntFromString,
                Intrinsic::BinaryFromString,
            ] {
                let got = built_in(m, i, &[v]).map(Value::bits);
                assert_eq!(got, wrong, "{i:?} {v:?}");
            }
            for i in [Intrinsic::StringContains, Intrinsic::StringSplit] {
                for args in [[v, text], [text, v]] as [[Value; 2]; 2] {
                    let got = built_in(m, i, &args).map(Value::bits);
                    assert_eq!(got, wrong, "{i:?} {v:?}");
                }
            }
        }
    });
}

/// The bounds of a slice are Ints, small or big, and anything else stops the run.
#[test]
fn a_slice_by_what_is_no_int_stops_the_run() {
    on_a_machine(|m| {
        let owner = crate::binary::from_bytes(&mut m.rest.heap, b"bytes").expect("room");
        let bytes = Value::cell(owner);
        let small = Value::int(8).expect("it is small");
        let big = bigint::int(&mut m.rest.heap, i64::MAX).expect("room");
        for v in [Value::NIL, Value::float(3.0), bytes] {
            let wrong = int::read(&m.rest.heap, v).err().expect("it is no Int");
            for bounds in [[v, small], [small, v], [v, big], [big, v]] {
                let args = [bytes, bounds[0], bounds[1]];
                let got = built_in(m, Intrinsic::BinarySliceBits, &args).map(Value::bits);
                assert_eq!(got, Err(wrong.clone().into()), "{v:?}");
            }
        }
        for bounds in [[big, small], [small, big], [big, big]] {
            let args = [bytes, bounds[0], bounds[1]];
            let got = built_in(m, Intrinsic::BinarySliceBits, &args).expect("it runs");
            assert!(
                m.rest
                    .heap
                    .ctor_of(got.as_cell().expect("a cell"))
                    .is_some()
            );
            m.rest.release(got).expect("it is there");
        }
    });
}

/// A string that is not UTF-8, which no program makes, stops the run where its characters
/// are asked for.
#[test]
fn a_string_that_is_not_utf8_stops_the_run() {
    on_a_machine(|m| {
        for bytes in [
            &b"\xFF"[..],
            b" \xC3 ",
            b"a\xE2\x80",
            b"\x80aaaaaaaaaaaaaaaaaaaa",
        ] {
            let v = Value::cell(m.rest.heap.string(bytes).expect("room"));
            for i in [
                Intrinsic::StringTrim,
                Intrinsic::StringToGraphemes,
                Intrinsic::IntFromString,
            ] {
                let got = built_in(m, i, &[v]).map(Value::bits);
                let wrong = Err(Stop::broken(Broken::NotUtf8));
                assert_eq!(got, wrong, "{i:?} {bytes:?}");
            }
        }
    });
}

/// A built-in that has no room for what it makes stops the run, and has given back what it
/// had made.
#[test]
fn a_string_built_in_with_no_room_leaves_nothing() {
    on_a_machine(|m| {
        let heap = &mut m.rest.heap;
        let text = heap.string("a,bb,a longer piece of it,,é".repeat(20).as_bytes());
        let [text, on] = [text, heap.string(b",")].map(|s| Value::cell(s.expect("room")));
        let (before, held) = (m.rest.heap.words_carved(), m.rest.heap.live());
        let mut refused = 0;
        for room in 0..2000 {
            for (i, args) in [
                (Intrinsic::StringSplit, &[text, on][..]),
                (Intrinsic::StringToGraphemes, &[text]),
                (Intrinsic::BinaryFromString, &[text]),
            ] {
                m.rest.heap.limit_to(before + room);
                match built_in(m, i, args) {
                    Ok(made) => m.rest.release(made).expect("live"),
                    Err(stop) => {
                        assert_eq!(stop, Stop::HeapFull, "{i:?} {room}");
                        refused += 1;
                    }
                }
                assert_eq!(m.rest.heap.live(), held, "{i:?} {room}");
            }
            let roots = [text, on].into_iter();
            m.rest.heap.audit(roots).expect("a whole heap");
        }
        assert!(refused > 300, "{refused}");
    });
}

/// A string that loses nothing to a trim is the string it was, and so is the one piece of a
/// text that is not cut.
#[test]
fn a_string_that_stays_whole_is_not_copied() {
    on_a_machine(|m| {
        for text in ["a", "é", "a text of several words", ""] {
            let v = Value::cell(m.rest.heap.string(text.as_bytes()).expect("room"));
            let on = Value::cell(m.rest.heap.string(b"none of it").expect("room"));
            let made = m.rest.heap.made();
            let trimmed = built_in(m, Intrinsic::StringTrim, &[v]).expect("a string");
            assert_eq!(trimmed.bits(), v.bits(), "{text}");
            assert_eq!(m.rest.heap.made(), made, "{text}");
            let pieces = built_in(m, Intrinsic::StringSplit, &[v, on]).expect("an array");
            assert_eq!(m.rest.heap.made(), made + 1, "{text}");
            let roots = [v, on, trimmed, pieces];
            m.rest.heap.audit(roots.into_iter()).expect("a whole heap");
            for v in roots {
                m.rest.release(v).expect("live");
            }
            assert_eq!(m.rest.heap.live(), 0, "{text}");
        }
    });
}

/// A cell of an array's kind that is laid out as no array is cannot be shown, compared or
/// asked its length.
#[test]
fn an_arrays_cell_that_is_no_array_cannot_be_shown() {
    on_a_machine(|m| {
        for kind in [Kind::ArrayRoot, Kind::Range] {
            let cells = [(); 2].map(|()| m.rest.heap.make(kind, &[1]).expect("room"));
            let [a, b] = cells.map(Value::cell);
            let shown = m.rest.show(a);
            assert_eq!(shown, Err(Stop::broken(Broken::ArrayCell)), "{kind:?}");
            assert!(!eq::equal(&m.rest.heap, a, b), "{kind:?}");
            let not_one = Err(Stop::broken(Broken::NotAnArray(a.view())));
            let len = m.rest.array_len(a).map(Value::bits);
            assert_eq!(len, not_one, "{kind:?}");
            for cell in cells {
                m.rest.heap.release(cell).expect("live");
            }
        }
        assert_eq!(m.rest.heap.live(), 0);
    });
}

/// A `Json` and a block of headers hold an array of cells, so they are written out of the
/// empty array and of no range.
#[test]
fn json_and_headers_are_written_out_of_an_array_of_cells() {
    let src = "import scarlet/http/h1\n\
               import scarlet/json\n\
               pub fn main() {\n\
               \tprintln(json::encode(json::List([])))\n\
               \tprintln(h1::parse_request(<<>>, 0))\n\
               }\n";
    let result = scarlet_core::compile::compile_text(src, None);
    let program = result.into_runnable().expect("a clean compile is runnable");
    let code = crate::code::load(
        crate::checked(&program).expect("its counts balance"),
        Audit::Never,
    )
    .expect("it loads");
    let json = code.abi.json.expect("the json types");
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(&code, &mut host);
    let range = array::range(&mut m.rest.heap, 1, 3).expect("room");
    let mut call = |i: Intrinsic, v: Value| {
        let mut frame = [Value::NIL; WINDOW];
        frame[2] = v;
        let got = m.rest.builtin(i, &frame, &[r(0)]);
        got.map(|v| {
            let out = m.rest.show(v).expect("it shows");
            String::from_utf8(out).expect("UTF-8")
        })
    };
    let valid = call(Intrinsic::HttpHeadersValid, Value::EMPTY_ARRAY);
    assert_eq!(valid.as_deref(), Ok("True"));
    let wrong = Broken::NotHeaders(range.view());
    let refused = call(Intrinsic::HttpHeadersValid, range);
    assert_eq!(refused, Err(Stop::broken(wrong)));
    for (ctor, text) in [(json.list, "[]"), (json.object, "{}")] {
        let mut with = |items| {
            let cell = m.rest.heap.ctor(ctor.ctor(), &[items]).expect("room");
            let mut frame = [Value::NIL; WINDOW];
            frame[2] = Value::cell(cell);
            let got = m.rest.builtin(Intrinsic::JsonEncode, &frame, &[r(0)]);
            (Value::cell(cell), got)
        };
        let (v, refused) = with(range);
        let wrong = Broken::NotJson(v.view());
        assert_eq!(refused.map(Value::bits), Err(Stop::broken(wrong)));
        let (_, written) = with(Value::EMPTY_ARRAY);
        let written = written.expect("it is written");
        let cell = written.as_cell().expect("a string");
        assert!(m.rest.heap.string_is(cell, text.as_bytes()));
    }
}

/// A jump on a tag goes on at a value of that variant, and jumps at one of any
/// other, at one with fields where the variant has none, and at any other kind
/// of value but a cell with no variant of its own, which counts as variant 0.
#[test]
fn a_jump_on_a_tag_goes_on_at_one_variant() {
    let nullary = |variant_idx| {
        let name = VariantRef {
            variant_idx,
            ..SOME_VARIANT
        };
        Value::nullary(name).tag()
    };
    let tags = [0, 1, 2, u16::MAX].map(|i| [Tag::of_cell(i), nullary(i)]);
    for tag in tags.into_iter().flatten() {
        let code = falls_through(Ins::JumpUnlessTag {
            src: Src(r(0)),
            tag,
            to: pc(3),
        });
        on_a_machine(|m| {
            let heap = &mut m.rest.heap;
            let [one, pair] = ctors().1;
            let cells = [
                (heap.ctor(one, &[Value::NIL]), Tag::of_cell(1)),
                (heap.ctor(pair, &[Value::NIL; 2]), Tag::of_cell(2)),
                (heap.tuple(&[Value::NIL; 2]), Tag::of_cell(0)),
                (heap.string(b"text"), Tag::of_cell(0)),
            ];
            let cells = cells.map(|(cell, tag)| (Value::cell(cell.expect("room")), tag));
            let plain = [
                (Value::nullary(SOME_VARIANT), nullary(1)),
                (Value::NIL, Value::NIL.tag()),
                (Value::int(-1).expect("small"), Value::float(0.0).tag()),
                (Value::float(1.5), Value::float(1.5).tag()),
                (Value::func(FuncIdx(1)), Value::func(FuncIdx(1)).tag()),
            ];
            for (v, its) in cells.into_iter().chain(plain) {
                let got = call(m, code, &[v]).map(Value::bits);
                let want = Value::bool(its == tag).bits();
                assert_eq!(got, Ok(want), "{v:?} {tag:?}");
            }
            assert_eq!(m.rest.heap.live(), 0);
        });
    }
}

/// A `Move` that takes its source hands over the register's reference,
/// so a push after it finds one holder and writes in place. One that
/// shares leaves two holders, and the push copies.
#[test]
fn a_move_that_takes_leaves_one_holder_and_one_that_shares_leaves_two() {
    let made = |moved: bool| {
        let mut ins = an_array_in_r1().to_vec();
        ins.extend([
            mv(2, 1, moved),
            Ins::ArrayPush {
                dst: Dst(r(3)),
                src: Arg::moved(r(2)),
                item: Arg::shared(r(0)),
                end: End::Back,
            },
            ret(3),
        ]);
        let mut made = 0;
        after(5, ins, |m, got| {
            made = m.rest.heap.made();
            the_only_cell_left(m, got);
        });
        made
    };
    assert!(made(true) < made(false), "{} {}", made(true), made(false));
}

/// The register a `Move` took from has nothing to give up and nothing to read. No program that is
/// checked has an instruction that does either, and one that did would stop in a debug build.
#[cfg(debug_assertions)]
#[test]
fn a_register_a_move_took_from_is_stale() {
    let mut dropped = an_array_in_r1().to_vec();
    dropped.extend([mv(2, 1, true), drop_of(1), ret(2)]);
    after(5, dropped, |_, got| {
        let stopped = got.map(|v| v.bits());
        assert_eq!(stopped, Err(Stop::broken(Broken::DeadCell)));
    });

    let mut read = an_array_in_r1().to_vec();
    read.extend([mv(2, 1, true), len_of(0, 1), ret(0)]);
    after(5, read, |_, got| {
        let stopped = got.map(|v| v.bits());
        let stale = Broken::NotAnArray(Value::POISON.view());
        assert_eq!(stopped, Err(Stop::broken(stale)));
    });
}

/// The same value shared, then dropped under its old name, ends with the
/// same one holder, by a share and a release.
#[test]
fn a_move_that_shares_then_a_drop_leaves_one_holder() {
    let mut ins = an_array_in_r1().to_vec();
    ins.extend([mv(2, 1, false), drop_of(1), ret(2)]);
    after(5, ins, the_only_cell_left);
}

/// A value that is not a cell has no reference to hand over, so a `Move`
/// of one copies it whichever way it is marked.
#[test]
fn a_move_of_a_value_that_is_not_a_cell_copies_it() {
    for moved in [true, false] {
        let ins = vec![constant(0, Value::bool(true)), mv(1, 0, moved), ret(1)];
        after(5, ins, |m, got| {
            let bits = got.map(|v| v.bits());
            assert_eq!(bits, Ok(Value::bool(true).bits()));
            assert_eq!(m.rest.heap.made(), 0);
        });
    }
}

/// The loader leaves out a `Move` from a register to itself. One that is run
/// all the same leaves the value where it is, whichever way it is marked.
#[test]
fn a_move_onto_its_own_register_keeps_the_value() {
    // One that shares would leave a reference that nothing gives up.
    let mut ins = an_array_in_r1().to_vec();
    ins.extend([mv(1, 1, true), ret(1)]);
    after(5, ins, the_only_cell_left);
}

/// The moves of `srcs` to `dsts`, which are two or three, as one instruction.
fn move_all_of(dsts: &[u8], srcs: &[u8]) -> Ins<Reg> {
    let pair = |n: usize| (Dst(r(dsts[n])), Taken(r(srcs[n])));
    let [(d0, s0), (d1, s1)] = [0, 1].map(pair);
    match dsts.len() {
        2 => Ins::Move2 {
            dsts: [d0, d1],
            srcs: [s0, s1],
        },
        _ => {
            let (d2, s2) = pair(2);
            Ins::Move3 {
                dsts: [d0, d1, d2],
                srcs: [s0, s1, s2],
            }
        }
    }
}

/// Several moves in one read every register before one is written, whichever
/// registers are among both: each holds what its own source did, what it held is
/// given up unless it was moved too, and no register else is changed. It is so
/// of cells and of other values.
#[test]
fn several_moves_at_once_read_before_they_write() {
    let mut ran = 0;
    for n in [2usize, 3] {
        // Every way to pick the registers from six, with none written twice or
        // taken twice.
        let picks = 6usize.pow(u32::try_from(2 * n).expect("few"));
        for pick in 0..picks {
            let digit = |i: usize| u8::try_from(pick / 6usize.pow(i as u32) % 6).expect("small");
            let all: Vec<u8> = (0..2 * n).map(digit).collect();
            let (dsts, srcs) = all.split_at(n);
            let twice = |of: &[u8]| (1..n).any(|i| of[..i].contains(&of[i]));
            if twice(dsts) || twice(srcs) {
                continue;
            }
            ran += 1;
            if n == 3 && ran % 7 != 0 {
                continue;
            }
            for cells in [true, false] {
                several_moves(dsts, srcs, cells);
            }
        }
    }
    assert!(ran > 14_000, "{ran}");
}

fn several_moves(dsts: &[u8], srcs: &[u8], cells: bool) {
    let code = function(6, 8, vec![move_all_of(dsts, srcs), ret(7)]);
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(code, &mut host);
    let values: Vec<Value> = (0..6i64)
        .map(|n| match cells {
            true => Value::cell(m.rest.heap.tuple(&[Value::NIL]).expect("room")),
            false => Value::int(n).expect("small"),
        })
        .collect();
    let at = started(&mut m, Link::new(0, Back::new(Room(0), Dst(RESULT))));
    let mut win = window(&mut m.stack, 0).expect("a window");
    win.receive_all(&values);
    move_all_in(&mut m, code, at);
    forget_taken(&mut m.stack, at, code, true);
    let what = format!("{dsts:?} {srcs:?} {cells}");
    let mut kept = 0;
    for n in 0..6u8 {
        let want = match dsts.iter().position(|d| *d == n) {
            Some(i) => values[usize::from(srcs[i])],
            // A debug build leaves nothing to read where a cell was taken from.
            None if srcs.contains(&n) && cells => Value::POISON,
            None => values[usize::from(n)],
        };
        kept += usize::from(held_cell(want).is_some());
        let win = window(&mut m.stack, 0).expect("a window");
        assert_eq!(win.get(r(n)).bits(), want.bits(), "r{n}: {what}");
    }
    // Nothing is looked at that is written over, so this gives it up.
    for (n, v) in (0..).zip(&values) {
        if dsts.contains(&n) && !srcs.contains(&n) {
            assert_eq!(m.rest.release(*v), Ok(()), "{what}");
        }
    }
    assert_eq!(m.rest.heap.live(), kept, "{what}");
    assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()), "{what}");
}

/// Run the one instruction at `at` in front of a `Ret`, and leave its frame as
/// it was then.
fn move_all_in(m: &mut Machine<'_, '_>, code: &Code, at: At) {
    let mut win = window(&mut m.stack, at.base).expect("a window");
    match &code.ins[at.pc] {
        Ins::Move2 { dsts, srcs } => move_all(win.lend(), dsts, srcs),
        Ins::Move3 { dsts, srcs } => move_all(win.lend(), dsts, srcs),
        ins => panic!("{ins:?}"),
    }
}

/// Several moves look at nothing that they write over, so a freed cell there stops none.
#[test]
fn a_move_over_a_freed_cell_goes_on() {
    for moves in [
        move_all_of(&[0, 1], &[1, 2]),
        move_all_of(&[2, 0], &[1, 3]),
        move_all_of(&[1, 2, 0], &[3, 4, 5]),
    ] {
        after_given(
            6,
            vec![moves, ret(5)],
            |heap| Some(Value::cell(a_freed_cell(heap, 2))),
            |_, got| {
                let got = got.map(Value::bits);
                assert_eq!(got, Ok(Value::NIL.bits()), "{moves:?}");
            },
        );
    }
}

/// `Enter` goes on at a function's first instruction with every register as it
/// is, the closure and the link among them, and in the same frame.
#[test]
fn entering_a_function_changes_no_register() {
    let depth = Ins::StackDepth { dst: Dst(r(250)) };
    let stop = Ins::Bad { why: WhyId(0) };
    let to = EntryPc(START + 2);
    let code = function(0, 254, vec![Ins::Enter { to }, stop, depth, stop]);
    on_a_machine(|m| {
        let regs: Vec<Reg> = (0..250).map(r).collect();
        let mut registers = hold(m, &regs, true);
        registers[usize::from(CLOSURE.0)] = closure_over(&mut m.rest.heap, &[Value::NIL]);
        let closure = registers[usize::from(CLOSURE.0)];
        window(&mut m.stack, 0).expect("a window").run_as(closure);
        assert_eq!(
            run_with(m, code, &registers),
            Stop::broken(Broken::NoArm),
            "it entered"
        );
        registers[usize::from(r(250).0)] = Value::int(1).expect("small");
        for (i, want) in registers.iter().enumerate().skip(1) {
            assert_eq!(m.stack[i].bits(), want.bits(), "register {i}");
        }
        assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()));
    });
}

/// Each register of a list is given up, in order, and no other is touched. A
/// number in one of them may stay there.
#[test]
fn a_list_of_registers_is_given_up() {
    let regs: Vec<Reg> = [9, 4, 3, 0].map(r).to_vec();
    let drop = Ins::DropWide {
        regs: crate::code::DeadList(0),
    };
    let lists = Lists {
        regs: vec![regs.clone().into()],
        args: Vec::new(),
        dsts: Vec::new(),
        sets: Vec::new(),
        ..Lists::default()
    };
    let body = vec![drop, Ins::Bad { why: WhyId(0) }];
    let code = function_of(ReadsClosure::Nothing, 0, 254, body, lists, ctors().0);
    on_a_machine(|m| {
        let all: Vec<Reg> = (0..12).map(r).collect();
        for number in [false, true] {
            let mut registers = hold(m, &[], false);
            for reg in &all {
                let cell = m.rest.heap.tuple(&[Value::NIL]).expect("room");
                registers[usize::from(reg.0)] = Value::cell(cell);
            }
            if number {
                m.rest
                    .release(registers[usize::from(r(3).0)])
                    .expect("live");
                registers[usize::from(r(3).0)] = Value::int(7).expect("small");
            }
            assert_eq!(run_with(m, code, &registers), Stop::broken(Broken::NoArm));
            for reg in &all {
                let left = m.stack[usize::from(reg.0)];
                assert_eq!(held_cell(left).is_none(), regs.contains(reg), "{reg:?}");
            }
            assert_eq!(m.rest.heap.live(), 8);
            assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()));
            all_given_up(m);
        }
        // A freed cell in one of them stops the run.
        let mut registers = hold(m, &[], false);
        registers[usize::from(r(4).0)] = Value::cell(a_freed_cell(&mut m.rest.heap, 2));
        assert_eq!(
            run_with(m, code, &registers),
            Stop::broken(Broken::DeadCell)
        );
    });
}

/// A register that an instruction takes from holds no cell after it, whatever it
/// held: the loader gives up nothing there again (`code::moves`). When an
/// instruction that may jump does, it has taken nothing.
#[test]
fn what_an_instruction_takes_leaves_its_register() {
    let (dst, own, to) = (Dst(r(5)), Room(40), EntryPc(START));
    let back = Back::new(own, dst);
    let (whole, value, n) = (Arg::moved(r(0)), Arg::moved(r(2)), Src(r(1)));
    let (some, args) = (crate::code::ArgList(1), crate::code::ArgList(0));
    let [a, b, c] = [r(0), r(2), r(3)].map(Uncounted::takes);
    let all_moved = [whole, value, Arg::moved(r(3))];
    let three = Args::new(&shared(&[r(0), r(2), r(3)])).expect("three");
    let callee = Arg::shared(r(6));
    let mut takers: Vec<Ins<Reg>> = vec![
        Ins::Move { dst, src: whole },
        move_all_of(&[5, 7], &[0, 2]),
        move_all_of(&[5, 7, 8], &[3, 0, 2]),
        Ins::ArrayPush {
            dst,
            src: whole,
            item: value,
            end: End::Front,
        },
        Ins::ArrayPush {
            dst,
            src: Arg::shared(r(0)),
            item: value,
            end: End::Back,
        },
        Ins::ArrayExtend {
            dst,
            src: whole,
            items: some,
            end: End::Front,
        },
        Ins::ArrayExtend {
            dst,
            src: Arg::shared(r(0)),
            items: some,
            end: End::Back,
        },
        Ins::ArraySlice {
            dst: MaybeHit::new(Some(dst.0)),
            src: whole,
            start: n.into(),
            end: Src(r(4)).into(),
            miss: pc(3),
        },
        Ins::ArraySlice {
            dst: MaybeHit::new(None),
            src: whole,
            start: n.into(),
            end: n.into(),
            miss: pc(3),
        },
        Ins::ArraySwap {
            dst: MaybeHit::new(Some(dst.0)),
            src: whole,
            first: n.into(),
            second: n.into(),
            miss: pc(3),
        },
        Ins::ArraySwap {
            dst: MaybeHit::new(None),
            src: whole,
            first: n.into(),
            second: Src(r(4)).into(),
            miss: pc(3),
        },
        Ins::ArrayWide {
            dst,
            elements: args,
        },
        Ins::ArrayUncons {
            head: MaybeHit::new(Some(r(7))),
            tail: Hit(dst.0),
            src: whole,
            miss: pc(3),
        },
        Ins::ArrayUncons {
            head: MaybeHit::new(None),
            tail: Hit(dst.0),
            src: whole,
            miss: pc(3),
        },
        Ins::ArraySplitWide {
            elements: HitList(0),
            tail: MaybeHit::new(Some(r(9))),
            src: whole,
            miss: pc(3),
        },
        Ins::ArraySet {
            dst: Hit(dst.0),
            src: whole,
            index: n.into(),
            value,
            miss: pc(3),
        },
        Ins::ArraySet {
            dst: Hit(dst.0),
            src: whole,
            index: n.into(),
            value: Arg::shared(r(2)),
            miss: pc(3),
        },
        Ins::ArraySet {
            dst: Hit(dst.0),
            src: Arg::shared(r(0)),
            index: n.into(),
            value,
            miss: pc(3),
        },
        Ins::MapSet {
            dst,
            map: whole,
            key: Arg::shared(r(1)),
            value,
        },
        Ins::MapSet {
            dst,
            map: whole,
            key: Arg::moved(r(1)),
            value: Arg::shared(r(2)),
        },
        Ins::MapSet {
            dst,
            map: Arg::shared(r(0)),
            key: Arg::moved(r(3)),
            value,
        },
        Ins::MapDelete {
            dst,
            map: whole,
            key: n.into(),
        },
        Ins::MapDelete {
            dst,
            map: Arg::shared(r(0)),
            key: n.into(),
        },
        Ins::Call1 { back, to, a },
        Ins::Call2 { back, to, a, b },
        Ins::Call3 { back, to, a, b, c },
        Ins::Call4 {
            back,
            to,
            args: Uncounted4::new(&[a, b, c, Uncounted::takes(r(1))]).expect("four"),
        },
        Ins::Call1Share {
            back,
            to,
            a: CallArg::takes(whole.reg),
        },
        Ins::CallWide {
            dst,
            own,
            to,
            args: CallList(0),
        },
        Ins::CallSelfWide { dst, own, to, args },
        Ins::CallValueWide {
            dst,
            callee,
            own,
            args,
        },
    ];
    for bits in 0..8u8 {
        let moved = [0, 1, 2].map(|i| bits & (1 << i) != 0);
        let [a, b, c] = [(0, r(0)), (1, r(2)), (2, r(3))].map(|(i, reg)| match moved[i] {
            true => CallArg::takes(reg),
            false => CallArg::shares(reg),
        });
        let args = three;
        let mut calls = [
            Ins::Call2Share { back, to, a, b },
            Ins::Call3Share { back, to, a, b, c },
            Ins::Call {
                own,
                to,
                dst,
                args: CallArgs::new(&[a, b, c]).expect("three"),
            },
            Ins::CallSelf { own, to, dst, args },
            Ins::CallValue {
                dst,
                callee,
                own,
                args,
            },
            Ins::CallValueFew {
                back,
                callee,
                args: Args::new(&shared(&[r(0), r(2)])).expect("two"),
            },
        ];
        for call in &mut calls {
            let mut each = moved.into_iter();
            call.decide(&mut Lists::default(), &mut |_| each.next().unwrap_or(false));
        }
        takers.extend(calls);
    }
    let lists = || Lists {
        args: vec![Box::new(all_moved), Box::new([value, Arg::moved(r(3))])],
        calls: vec![Box::new(all_moved.map(|a| CallArg::takes(a.reg)))],
        splits: vec![SplitWide {
            split: Split {
                length: Length { len: 1, more: true },
                from: 0,
            },
            elements: Box::new([MaybeHit::new(Some(r(7)))]),
        }],
        ..Lists::default()
    };
    let (mut ran, mut took, mut jumped) = (0, 0, 0);
    on_a_machine(|m| {
        for ins in takers {
            let of_map = ins.op().name().starts_with("Map");
            // The caller goes on to the instruction, and a callee stops.
            let body = vec![
                Ins::JumpUnlessInt {
                    src: Src(r(4)).into(),
                    n: IntCase::new(1),
                    to: pc(2),
                },
                ins,
                Ins::Bad { why: WhyId(0) },
                Ins::Bad { why: WhyId(9) },
            ];
            let takes = if ins.op() == Op::CallValueFew { 2 } else { 3 };
            let code = function_of(ReadsClosure::Nothing, takes, 38, body, lists(), ctors().0);
            for (kind, shared, index) in (0..24).map(|i| (i % 4, i / 4 % 2 == 1, i / 8)) {
                m.rest.heap = Heap::new(code.ctors.clone(), code.frozen.clone());
                let heap = &mut m.rest.heap;
                let mut cell = || Value::cell(heap.tuple(&[Value::NIL]).expect("room"));
                let (value, third, element) = (cell(), cell(), cell());
                let int = |n: i64| Value::int(n).expect("small");
                let whole = match kind {
                    _ if of_map => {
                        let empty = crate::map::empty(heap).expect("room");
                        heap.own(element).expect("live");
                        let set = crate::map::set(heap, empty, int(1), element).expect("room");
                        heap.release(empty).expect("live");
                        Value::cell(set)
                    }
                    0 => array::from_values(heap, &[int(1), element]).expect("room"),
                    1 => array::from_values(heap, &[element; 1]).expect("room"),
                    2 => array::range(heap, 3, 7).expect("room"),
                    _ => Value::EMPTY_ARRAY,
                };
                m.rest.globals = Vec::new();
                if shared {
                    let whole = m.rest.heap.own(whole).expect("live");
                    m.rest.globals.push(whole);
                }
                if kind > 1 || of_map {
                    m.rest.globals.push(element);
                }
                let mut registers = vec![Value::NIL; WINDOW];
                let func = Value::func(FuncIdx(0));
                let given = [whole, int(index), value, third, int(1), Value::NIL, func];
                for (n, v) in (0..).zip(given) {
                    registers[usize::from(r(n).0)] = v;
                }
                let what = format!("{ins:?} {kind} {shared} {index}");
                let stop = run_with(m, code, &registers);
                let missed = stop == code.why(WhyId(9));
                assert!(
                    missed || stop == Stop::broken(Broken::NoArm),
                    "{what}: {stop:?}"
                );
                ins.operands(&code.lists, &mut |reg, role| {
                    let [was, left] = [&registers, &m.stack].map(|all| all[usize::from(reg.0)]);
                    let role = format!("{role:?}");
                    if role == "Take" || role == "Pass { moved: true }" {
                        took += 1;
                        let still = missed && was.as_cell().is_some();
                        assert_eq!(held_cell(left).is_some(), still, "{what}: {reg:?}");
                    }
                });
                ran += 1;
                jumped += usize::from(missed);
                assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()), "{what}");
                assert_eq!(emptied(m), Ok(()), "{what}");
                for v in std::mem::take(&mut m.rest.globals) {
                    m.rest.release(v).expect("every count is right");
                }
                assert_eq!(m.rest.heap.live(), 0, "{what}");
            }
        }
    });
    assert!(ran > 1400 && took > ran, "{ran} {took}");
    assert!((10..100).contains(&jumped), "{jumped}");
}

/// A tail call with more arguments than a function can have stops. It does not
/// enter the callee with fewer, or with none.
#[test]
fn a_tail_call_with_too_many_arguments_stops() {
    let callee = Arg::shared(r(1));
    let call = Ins::TailCallValueWide {
        callee,
        args: crate::code::ArgList(0),
        gone: Default::default(),
    };
    for (n, stops) in [(MAX_PARAMS, false), (MAX_PARAMS + 1, true)] {
        let lists = Lists {
            regs: Vec::new(),
            args: vec![vec![Arg::shared(r(0)); n].into()],
            dsts: Vec::new(),
            sets: Vec::new(),
            ..Lists::default()
        };
        // The callee finds its second argument to be a number and returns.
        let body = vec![
            Ins::JumpUnlessInt {
                src: Src(r(1)).into(),
                n: IntCase::new(8),
                to: pc(2),
            },
            ret(2),
            call,
        ];
        let code = function_of(ReadsClosure::Nothing, n, 254, body, lists, ctors().0);
        on_a_machine(|m| {
            let mut registers = vec![Value::NIL; WINDOW];
            registers[usize::from(r(0).0)] = Value::int(8).expect("small");
            registers[usize::from(r(1).0)] = Value::func(FuncIdx(0));
            m.rest.runs(code);
            let at = started(m, Link::new(0, Back::new(Room(0), Dst(RESULT))));
            m.stack[2..WINDOW].copy_from_slice(&registers[2..]);
            let got = m.goes_on(at).map(Value::bits);
            let want = if stops {
                Err(Stop::broken(Broken::NoPlace))
            } else {
                Ok(Value::int(8).expect("small").bits())
            };
            assert_eq!(got, want, "{n}");
        });
    }
}

/// A range that is cut short and not read again leaves its register, as an
/// array does: what is done with the register after counts on it.
#[test]
fn a_range_that_is_taken_leaves_its_register() {
    for moved in [true, false] {
        let body = vec![
            int(0, 1),
            int(1, 9),
            Ins::Range {
                dst: Dst(r(2)),
                start: Src(r(0)).into(),
                end: Src(r(1)).into(),
            },
            Ins::ArrayUncons {
                head: MaybeHit::new(None),
                tail: Hit(r(3)),
                src: Arg { reg: r(2), moved },
                miss: pc(6),
            },
            Ins::Audit,
            ret(if moved { 3 } else { 2 }),
            Ins::Bad { why: WhyId(0) },
        ];
        after(5, body, |m, got| {
            let left = got.expect("it returns");
            let range = range_ends(m, left);
            assert_eq!(range, Some(if moved { (2, 9) } else { (1, 9) }));
            assert_eq!(held_cell(m.stack[usize::from(r(2).0)]), None);
            assert_eq!(m.rest.release(left), Ok(()));
            assert_eq!(m.rest.heap.live(), 0);
        });
    }
}

/// A function of one argument that is `ins`, which is a switch, with the places that
/// `lists` names. A switch that goes on at `pc(i)` gives `i`.
fn switching(ins: Ins<Reg>, lists: Lists<Reg>) -> &'static Checked {
    let answers = (1..=6).flat_map(|i| [int(2, i), ret(2)]);
    let body = std::iter::once(ins).chain(answers).collect();
    function_of(ReadsClosure::Nothing, 1, 5, body, lists, ctors().0)
}

/// Where [`switching`] gives `i`.
fn answer(i: u32) -> Pc {
    pc(i * 2 - 1)
}

/// A switch goes on where its table says for the variant that a value is, whether it
/// has fields or not, and looks at no cell. One that its table has nothing for stops
/// the run, and so does one whose table is not there.
#[test]
fn a_switch_goes_on_where_its_table_says() {
    // Two tables one after another.
    let to = [1, 2, 3, 2, 4, 5];
    let lists = || Lists {
        tables: to.map(answer).to_vec(),
        ..Lists::default()
    };
    for (first, last) in [
        (0u32, 3u16),
        (4, 1),
        (1, 0),
        (0, 5),
        (4, 3),
        (6, 0),
        (u32::MAX, 1),
        (0, u16::MAX),
    ] {
        let code = switching(
            Ins::Switch {
                src: Src(r(0)),
                table: Table { first, last },
            },
            lists(),
        );
        on_a_machine(|m| {
            let want = |variant: u16| {
                let at = u64::from(first) + u64::from(variant);
                let to = to.iter().zip(0u64..).find(|(_, i)| *i == at);
                match to {
                    Some((n, _)) if variant <= last => {
                        Ok(Value::int(i64::from(*n)).expect("small").bits())
                    }
                    _ => Err(Stop::broken(Broken::NoArm)),
                }
            };
            for variant_idx in (0..8u16).chain([u16::MAX]) {
                let plain = Value::nullary(VariantRef {
                    variant_idx,
                    ..SOME_VARIANT
                });
                let got = call(m, code, &[plain]).map(Value::bits);
                assert_eq!(got, want(variant_idx), "{first} {last} {variant_idx}");
            }
            let [one, pair] = ctors().1;
            for (ctor, fields) in [(one, 1), (pair, 2)] {
                let cell = m.rest.heap.ctor(ctor, &vec![Value::NIL; fields]);
                let v = Value::cell(cell.expect("room"));
                let got = call(m, code, &[v]).map(Value::bits);
                assert_eq!(got, want(ctor.variant()));
            }
            assert_eq!(m.rest.heap.live(), 0);
        });
    }
}

/// Ints that a small Int holds and that it does not, those that no `i64` is among them.
fn ints_around(of: &[i64]) -> Vec<i128> {
    let near = |n: &i64| [-1, 0, 1].map(|d| i128::from(*n) + d);
    let far = [
        0,
        1 << 70,
        -(1 << 70),
        i128::from(i64::MAX) + 1,
        i128::from(i64::MIN) - 1,
    ];
    of.iter().flat_map(near).chain(far).collect()
}

/// Whether `code`, which is [`switching`], gives `want` for `n`.
fn gives(m: &mut Machine<'_, '_>, code: &'static Checked, v: Value, want: u32, what: &str) {
    let got = call(m, code, &[v]).map(Value::bits);
    let want = Value::int(i64::from(want)).expect("small").bits();
    assert_eq!(got, Ok(want), "{what}");
}

/// A switch on an Int by a table goes on at the entry for how far the Int is past the
/// first, and at the last for any other: one that is before it, one past the end, a
/// big one, one that no `i64` is, and a value that is no Int. One whose table is not
/// there stops the run.
#[test]
fn a_switch_on_an_int_goes_on_where_its_table_says() {
    let to = [1, 2, 3, 2, 4];
    for first in [0, 1, -2, i32::MIN, i32::MAX] {
        let lists = Lists {
            tables: [6].into_iter().chain(to).map(answer).collect(),
            ..Lists::default()
        };
        let code = switching(
            Ins::SwitchInt {
                src: Src(r(0)),
                table: IntTable {
                    table: Table { first: 1, last: 4 },
                    first,
                },
            },
            lists,
        );
        on_a_machine(|m| {
            let first = i64::from(first);
            let near: Vec<i64> = (0..6).map(|i| first + i).collect();
            let far = [1 << 50, -(1 << 50), i64::MAX, i64::MIN];
            for n in ints_around(&[near, far.to_vec()].concat()) {
                let at = usize::try_from(n - i128::from(first)).ok();
                let want = at.and_then(|at| to.get(at)).copied().unwrap_or(4);
                let v = bigint::value(&mut m.rest.heap, BigInt::from(n)).expect("room");
                gives(m, code, v, want, &format!("{n} from {first}"));
            }
            for v in [Value::NIL, Value::float(3.0), Value::nullary(SOME_VARIANT)] {
                gives(m, code, v, 4, &format!("{v:?}"));
            }
            let cell = m.rest.heap.string(b"4").expect("room");
            gives(m, code, Value::cell(cell), 4, "a string");
            assert_eq!(m.rest.heap.live(), 0);
        });
    }
    // A table that is not there, or ends too soon.
    for table in [
        Table { first: 1, last: 0 },
        Table {
            first: u32::MAX,
            last: 9,
        },
    ] {
        let lists = || Lists {
            tables: vec![answer(1)],
            ..Lists::default()
        };
        let src = Src(r(0));
        let table = IntTable { table, first: 0 };
        let lost = switching(Ins::SwitchInt { src, table }, lists());
        on_a_machine(|m| {
            for n in [0i64, 5, 1 << 60] {
                let v = bigint::value(&mut m.rest.heap, BigInt::from(n)).expect("room");
                let got = call(m, lost, &[v]);
                assert_eq!(got.err(), Some(Stop::broken(Broken::NoArm)), "{n}");
            }
            let got = call(m, lost, &[Value::NIL]);
            assert_eq!(got.err(), Some(Stop::broken(Broken::NoArm)));
        });
    }
}

/// A switch on an Int among numbers that are far from each other goes on at its own
/// place, and at the default for any other. A value that is no Int goes there too.
#[test]
fn a_switch_on_a_far_int_goes_on_at_its_place() {
    let keys = [i64::MIN, -(1 << 50) - 1, -3, 0, 7, 1 << 50, i64::MAX];
    for n in 0..=keys.len() {
        let places = keys[..n]
            .iter()
            .copied()
            .zip((0..).map(|i| answer(i % 5 + 1)));
        let lists = Lists {
            places: vec![Box::new([(0, answer(5))]), places.collect()],
            ..Lists::default()
        };
        let code = switching(
            Ins::SwitchIntFar {
                src: Src(r(0)),
                places: PlaceList(1),
                to: answer(6),
            },
            lists,
        );
        on_a_machine(|m| {
            for k in ints_around(&keys) {
                let at = keys[..n]
                    .iter()
                    .zip(0u32..)
                    .find(|(key, _)| i128::from(**key) == k);
                let want = at.map_or(6, |(_, i)| i % 5 + 1);
                let v = bigint::value(&mut m.rest.heap, BigInt::from(k)).expect("room");
                gives(m, code, v, want, &format!("{k} among {n}"));
            }
            for v in [
                Value::NIL,
                Value::float(0.0),
                Value::bool(true),
                Value::EMPTY_ARRAY,
            ] {
                gives(m, code, v, 6, &format!("{v:?}"));
            }
            assert_eq!(m.rest.heap.live(), 0);
        });
    }
}

/// A string or a binary that the program does not have stops the run where it is
/// read. It is not taken for an empty one, nor a test of it for one that does not
/// match.
#[test]
fn a_constant_that_is_not_there_stops_the_run() {
    let (src, to) = (Src(r(0)), pc(2));
    let (_, [_, binary, _]) = literals();
    // A binary, and a string past the last word there is.
    for text in [binary, Lit::from_bits(1000)] {
        let ins = Ins::JumpUnlessStr { src, text, to };
        after(5, vec![int(0, 1), ins, ret(0)], |_, got| {
            assert_eq!(got.err(), Some(Stop::broken(Broken::NoPlace)), "{ins:?}");
        });
    }
    let (dst, a) = (Dst(r(0)), Src(r(0)));
    for lit in [1000, 1 << 32 | 1000].map(Lit::from_bits) {
        let v = Value::frozen(lit);
        let size = Ins::Bits {
            dst: dst.into(),
            op: BitsOp::BitSize,
            args: Joins::looking(&[r(0)]).expect("one"),
        };
        after(5, vec![constant(0, v), size, ret(0)], |_, got| {
            let stop = Stop::broken(Broken::NotBinary(v.view()));
            assert_eq!(got.err(), Some(stop), "{v:?}");
        });
        let print = Ins::Print {
            dst: dst.into(),
            a,
            newline: crate::code::Newline(false),
        };
        after(5, vec![constant(0, v), print, ret(0)], |_, got| {
            let stop = match lit.kind() {
                LitKind::String => Stop::broken(Broken::NotString(v.view())),
                LitKind::Binary => Stop::broken(Broken::NotBinary(v.view())),
            };
            assert_eq!(got.err(), Some(stop), "{v:?}");
        });
    }
}

/// A literal is no cell, and no other kind of value either. An instruction that wants a
/// value of some kind stops at one, and says so.
#[test]
fn a_literal_is_taken_for_nothing_else() {
    let (dst, src, a) = (Dst(r(1)), Src(r(0)), Src(r(0)));
    let (_, lits) = literals();
    for lit in lits {
        let v = Value::frozen(lit);
        let view = v.view();
        assert!(v.as_cell().is_none() && v.as_func().is_none() && v.small_int().is_none());
        let no_int = || Stop::broken(Broken::IntOperation(view));
        let no_float = || Stop::broken(Broken::FloatOperation(view));
        let args = Args::new(&shared(&[])).expect("none");
        let wants = [
            (
                Ins::IntAdd {
                    dst,
                    a: a.into(),
                    b: a.into(),
                },
                no_int(),
            ),
            (Ins::IntNeg { dst, a: a.into() }, no_int()),
            (Ins::Neg { dst: dst.into(), a }, no_int()),
            (Ins::FloatAdd { dst, a, b: a }, no_float()),
            (Ins::FloatNeg { dst, a }, no_float()),
            (
                Ins::Not { dst, a },
                Stop::broken(Broken::NotOnNonBool(view)),
            ),
            (
                Ins::JumpIfFalse { cond: a, to: pc(3) },
                Stop::missing(Missing::Branch(view)),
            ),
            (
                Ins::Range {
                    dst,
                    start: a.into(),
                    end: a.into(),
                },
                Stop::broken(Broken::RangeEnd(view)),
            ),
            (
                Ins::Field {
                    dst,
                    src,
                    at: FieldAt::new(0),
                },
                Stop::broken(Broken::NoField { index: 0 }),
            ),
            (
                Ins::ArrayLen {
                    dst: dst.into(),
                    src,
                },
                Stop::broken(Broken::NotAnArray(view)),
            ),
            (
                Ins::MapGet {
                    dst: MaybeAnyHit::new(Some(r(1))),
                    map: src,
                    key: src.into(),
                    miss: pc(3),
                },
                Stop::broken(Broken::NotAMap(view)),
            ),
            (
                Ins::CallValue {
                    dst,
                    callee: Arg::shared(r(0)),
                    own: Room(7),
                    args,
                },
                Stop::broken(Broken::NotAFunction(view)),
            ),
            (
                Ins::CallValueFew {
                    back: Back::new(Room(7), Dst(r(1))),
                    callee: Arg::shared(r(0)),
                    args: Args::new(&shared(&[r(0)])).expect("one"),
                },
                Stop::broken(Broken::NotAFunction(view)),
            ),
        ];
        for (ins, stop) in wants {
            let body = vec![constant(0, v), ins, ret(1), ret(1)];
            after(5, body, |m, got| {
                assert_eq!(got.err(), Some(stop), "{ins:?}");
                assert_eq!(m.rest.heap.made(), 0);
            });
        }
        // The top half of its word is no variant's.
        for tag in [0, 1].map(Tag::of_cell) {
            let jump = Ins::JumpUnlessTag {
                src,
                tag,
                to: pc(3),
            };
            after(
                5,
                vec![constant(0, v), jump, ret(0), int(0, 7), ret(0)],
                |_, got| {
                    assert_eq!(got.map(|v| v.small_int()), Ok(Some(7)));
                },
            );
        }
    }
}

/// A number that is shown has the text `println` gives it, which for a Float is never with
/// an exponent, and is one new string.
#[test]
fn a_shown_number_is_its_text() {
    let float = Value::float;
    let small = |n| Value::int(n).expect("small");
    let cases = [
        (small(0), "0"),
        (small(-12_345), "-12345"),
        (small((1 << 50) - 1), "1125899906842623"),
        (float(1.5), "1.5"),
        (float(-0.0), "-0.0"),
        (float(1e16), "10000000000000000.0"),
        (float(-1e-5), "-0.00001"),
        (float(1.0 / 3.0), "0.3333333333333333"),
    ];
    let shown = |moved| {
        let a = Shared(r(0));
        let dst = Dst(r(1));
        vec![Ins::ToString { dst: dst.into(), a }, moved, ret(1)]
    };
    for (v, text) in cases {
        let mut body = shown(Ins::Audit);
        body.insert(0, constant(0, v));
        after(5, body, |m, got| {
            let v = got.as_ref().expect("it returns").as_cell().expect("a cell");
            assert!(m.rest.heap.string_is(v, text.as_bytes()), "{text}");
            assert_eq!(m.rest.heap.made(), 1);
            the_only_cell_left(m, got);
        });
    }
    let longs = [
        BigInt::from(1u64 << 50),
        -BigInt::from(u64::MAX),
        BigInt::from(10).pow(60),
    ];
    for n in longs {
        let text = n.to_string();
        let given = |heap: &mut Heap| bigint::value(heap, n).ok();
        after_given(5, shown(drop_of(0)), given, |m, got| {
            let v = got.as_ref().expect("it returns").as_cell().expect("a cell");
            assert!(m.rest.heap.string_is(v, text.as_bytes()), "{text}");
            assert_eq!(m.rest.heap.made(), 2);
            the_only_cell_left(m, got);
        });
    }
}

/// A join shows its parts that are numbers, makes one cell, and may be put over one of its
/// parts. Each part that is held is held as it was.
#[test]
fn a_join_makes_one_cell_and_takes_nothing() {
    let joined = |dst: u8, regs: &[u8]| {
        let regs: Vec<Reg> = regs.iter().map(|n| r(*n)).collect();
        Ins::Concat {
            dst: Dst(r(dst)).into(),
            parts: Joins::looking(&regs).expect("a few"),
        }
    };
    let a_string = |heap: &mut Heap| Some(Value::cell(heap.string(b"part").expect("room")));
    let body = |dst| {
        vec![
            int(2, -70),
            constant(3, Value::float(0.5)),
            joined(dst, &[0, 2, 0, 3]),
            Ins::Audit,
            ret(dst),
        ]
    };
    for dst in [0, 1, 2] {
        after_given(5, body(dst), a_string, |m, got| {
            let v = got.as_ref().expect("it returns").as_cell().expect("a cell");
            assert!(m.rest.heap.string_is(v, b"part-70part0.5"));
            assert_eq!(m.rest.heap.made(), 2);
            the_only_cell_left(m, got);
        });
    }
    // Where one part is all of it, there is no new cell and one more holder.
    for dst in [0, 1] {
        let whole = vec![
            joined(dst, &[0]),
            Ins::Audit,
            joined(3, &[dst]),
            Ins::Audit,
            ret(3),
        ];
        after_given(5, whole, a_string, |m, got| {
            let v = got.as_ref().expect("it returns").as_cell().expect("a cell");
            assert!(m.rest.heap.string_is(v, b"part"));
            assert_eq!(m.rest.heap.made(), 1);
            the_only_cell_left(m, got);
        });
    }
    // Without room nothing is made or taken, short or long.
    for (len, parts) in [(4, &[0u8, 2, 0][..]), (300, &[0, 2]), (300, &[2, 0, 0])] {
        let given = |heap: &mut Heap| {
            let part = heap.string(&vec![b'x'; len]).expect("room");
            heap.limit_to(0);
            Some(Value::cell(part))
        };
        let body = vec![int(2, 7), joined(1, parts), ret(1)];
        after_given(5, body, given, |m, got| {
            assert_eq!(got.err(), Some(Stop::HeapFull));
            assert_eq!((m.rest.heap.made(), m.rest.heap.live()), (1, 1));
            let held = m.stack.iter().find_map(|v| v.as_cell());
            let held = held.expect("the frame holds its part");
            assert_eq!(m.rest.heap.held_by(held), Some(1));
        });
    }
}

/// A `+` whose type was not known joins two strings, and is no join of a string and a
/// number, which no program has.
#[test]
fn a_plus_of_any_type_joins_two_strings_alone() {
    let sum = |a: u8, b: u8| {
        let op = crate::ops::NumOp::Arith(Arith::Add);
        let (a, b) = (Src(r(a)), Src(r(b)));
        let dst = Dst(r(1));
        vec![
            int(2, 7),
            Ins::Num {
                dst: dst.into(),
                op,
                a,
                b,
            },
            ret(1),
        ]
    };
    let a_string = |heap: &mut Heap| Some(Value::cell(heap.string(b"ab").expect("room")));
    after_given(5, sum(0, 0), a_string, |m, got| {
        let v = got.as_ref().expect("it returns").as_cell().expect("a cell");
        assert!(m.rest.heap.string_is(v, b"abab"));
        the_only_cell_left(m, got);
    });
    for (a, b) in [(0, 2), (2, 0)] {
        after_given(5, sum(a, b), a_string, |m, got| {
            assert!(matches!(got, Err(Stop::BadProgram(_))), "{got:?}");
            assert_eq!(m.rest.heap.made(), 1);
        });
    }
}

/// The instructions that read strings read one that is a literal, and a literal is moved,
/// kept and given up with nothing counted.
#[test]
fn a_literal_string_is_a_string() {
    let (_, [string, binary, _]) = literals();
    let [new, bits] = [string, binary].map(Value::frozen);
    let joined = |regs: &[Reg]| Ins::Concat {
        dst: Dst(r(1)).into(),
        parts: Joins::looking(regs).expect("a few"),
    };
    let shown = |n: u8| Ins::ToString {
        dst: Dst(r(1)).into(),
        a: Shared(r(n)),
    };
    // A literal joined with itself and with what it was joined to.
    let twice = vec![
        constant(0, new),
        joined(&[r(0), r(0)]),
        Ins::Audit,
        joined(&[r(0), r(1), r(0)]),
        Ins::Audit,
        ret(1),
    ];
    after(5, twice, |m, got| {
        let v = got.as_ref().expect("it returns").as_cell().expect("a cell");
        assert!(m.rest.heap.string_is(v, b"newnewnewnew"));
        assert_eq!(m.rest.heap.made(), 2);
        the_only_cell_left(m, got);
    });
    let not_joined = vec![constant(0, bits), joined(&[r(0)]), ret(1)];
    after(5, not_joined, |_, got| {
        let stop = Stop::missing(Missing::Join(bits.view()));
        assert_eq!(got.err(), Some(stop));
    });
    // A string shows as itself, and a binary as a new string.
    after(5, vec![constant(0, new), shown(0), ret(1)], |m, got| {
        assert_eq!(got.map(Value::bits), Ok(new.bits()));
        assert_eq!(m.rest.heap.made(), 0);
    });
    after(5, vec![constant(0, bits), shown(0), ret(1)], |m, got| {
        let v = got.as_ref().expect("it returns").as_cell().expect("a cell");
        assert!(m.rest.heap.string_is(v, b"<<5:size(3)>>"));
        the_only_cell_left(m, got);
    });
    // From register to global and back, over itself and dropped.
    let moved = |n, to, moved| Ins::Move {
        dst: Dst(r(to)),
        src: Arg { reg: r(n), moved },
    };
    let slot = GlobalSlot(0);
    let kept = vec![
        constant(0, new),
        moved(0, 1, false),
        moved(1, 2, true),
        Ins::Audit,
        Ins::SetGlobal {
            slot,
            src: Arg::shared(r(2)),
        },
        Ins::SetGlobal {
            slot,
            src: Arg::shared(r(0)),
        },
        drop_of(0),
        drop_of(0),
        drop_of(2),
        Ins::Audit,
        Ins::GetGlobal {
            dst: Dst(r(3)),
            slot,
        },
        Ins::Audit,
        ret(3),
    ];
    after(5, kept, |m, got| {
        assert_eq!(got.map(Value::bits), Ok(new.bits()));
        assert_eq!((m.rest.heap.made(), m.rest.heap.live()), (0, 0));
    });
}

/// A test of a string goes on for the literal it names and for a cell with the same bytes,
/// and jumps for everything else.
#[test]
fn a_test_of_a_string_passes_for_its_bytes_alone() {
    let (_, [text, binary, longer]) = literals();
    let body = vec![
        Ins::JumpUnlessStr {
            src: Src(r(0)),
            text,
            to: pc(3),
        },
        int(1, 1),
        ret(1),
        int(1, 2),
        ret(1),
    ];
    let tested = |given: &dyn Fn(&mut Heap) -> Value, want| {
        after_given(
            5,
            body.clone(),
            |heap| Some(given(heap)),
            |m, got| {
                assert_eq!(got.map(|v| v.small_int()), Ok(Some(want)));
                assert_eq!(m.rest.heap.live(), 0);
            },
        );
    };
    tested(&|_| Value::frozen(text), 1);
    for (bytes, want) in [("new", 1), ("", 2), ("newt", 2), ("new\0", 2), ("nex", 2)] {
        tested(
            &|heap| Value::cell(heap.string(bytes.as_bytes()).expect("room")),
            want,
        );
    }
    tested(
        &|heap| Value::cell(crate::binary::make(heap, b"new", 24).expect("room")),
        2,
    );
    let others = [
        Value::frozen(longer),
        Value::frozen(binary),
        Value::NIL,
        Value::EMPTY_ARRAY,
        Value::int(0).expect("small"),
        Value::float(0.0),
        Value::func(FuncIdx(0)),
        Value::nullary(SOME_VARIANT),
    ];
    for v in others {
        tested(&|_| v, 2);
    }
}

/// The wide forms of the calls do what the others do, with their arguments in
/// a list. Here a function calls itself once, passing the array it was given,
/// and returns what it was passed the second time.
#[test]
fn a_call_with_its_arguments_in_a_list_passes_them() {
    let list = crate::code::ArgList(0);
    let (to, own) = (EntryPc(START), Room(7));
    // A first run has `Nil` in `r1`, and a second has been told apart by the
    // global it finds set.
    let first = [
        Ins::GetGlobal {
            dst: Dst(r(1)),
            slot: GlobalSlot(0),
        },
        Ins::JumpUnlessInt {
            src: Src(r(1)).into(),
            n: IntCase::new(1),
            to: pc(3),
        },
        ret(0),
        int(1, 1),
        Ins::SetGlobal {
            slot: GlobalSlot(0),
            src: Arg::shared(r(1)),
        },
    ];
    let calls = [
        Ins::CallWide {
            dst: Dst(r(2)),
            to,
            args: CallList(0),
            own,
        },
        Ins::CallSelfWide {
            dst: Dst(r(2)),
            to,
            args: list,
            own,
        },
    ];
    for call in calls {
        let body: Vec<_> = first
            .iter()
            .copied()
            .chain([call, Ins::Audit, ret(2)])
            .collect();
        let array = |heap: &mut Heap| Some(array::from_values(heap, &[Value::NIL]).expect("room"));
        after_given(5, body, array, the_only_cell_left);
    }
}

/// A call of a value that is not a function, is one the program does not have,
/// or takes another number of arguments stops and says so.
#[test]
fn a_call_of_a_value_that_cannot_be_called_so_stops() {
    let (dst, callee, own) = (Dst(r(2)), Arg::shared(r(1)), Room(7));
    let args = |n: u8| Args::new(&shared(&vec![r(0); usize::from(n)])).expect("a few");
    let call = |f: Value, n: u8| {
        let few = Args::new(&shared(&vec![r(0); usize::from(n)]));
        let few = few.into_iter().flat_map(|args| {
            let (back, gone) = (Back::new(own, dst), Default::default());
            let first = Ins::CallValueFew { back, callee, args };
            [first, Ins::TailCallValueFew { callee, args, gone }]
        });
        let calls = [
            Ins::CallValue {
                dst,
                callee,
                args: args(n),
                own,
            },
            Ins::TailCallValue {
                callee,
                args: args(n),
                gone: Default::default(),
            },
        ];
        let stops = calls.into_iter().chain(few).map(|call| {
            let mut stopped = None;
            after(5, vec![constant(1, f), call, ret(2)], |_, got| {
                stopped = got.map(|v| v.bits()).err();
            });
            stopped.expect("the call stops")
        });
        let mut stops: Vec<Stop> = stops.collect();
        assert_eq!(stops.len(), if n <= 2 { 4 } else { 2 });
        let first = stops.remove(0);
        assert!(stops.iter().all(|stop| *stop == first), "{stops:?}");
        first
    };
    let arity = |got| {
        Stop::broken(Broken::CallArity {
            func: "test.function".to_string(),
            got,
            want: 1,
        })
    };
    let this = Value::func(FuncIdx(0));
    assert_eq!(call(this, 0), arity(0));
    assert_eq!(call(this, 3), arity(3));
    let missing = FuncIdx(9);
    let stop = Stop::missing(Missing::NoFunc(missing));
    assert_eq!(call(Value::func(missing), 1), stop);
    let stop = Stop::broken(Broken::NotAFunction(View::Bool(true)));
    assert_eq!(call(Value::bool(true), 1), stop);
}

/// A function that writes a new string, `7`, into the one-element array
/// in `r1` at `index`. It returns the array the write made, from `r2`.
/// When the write misses it returns `after_miss` instead, and `r2` then
/// still holds the 7 it started with.
fn a_write(index: i64, moved: bool, value_moved: bool, after_miss: u8) -> Vec<Ins<Reg>> {
    let mut ins = an_array_in_r1().to_vec();
    ins.extend([
        int(2, 7),
        int(3, index),
        Ins::ToString {
            dst: Dst(r(4)).into(),
            a: Shared(r(2)),
        },
        write(3, 4, moved, value_moved, 7),
        ret(2),
        ret(after_miss),
    ]);
    ins
}

/// `r2` gets the array in `r1` with the value in `value` at the index in
/// `index`, or the run continues at `miss`.
fn write(index: u8, value: u8, moved: bool, value_moved: bool, miss: u32) -> Ins<Reg> {
    Ins::ArraySet {
        dst: Hit(r(2)),
        src: Arg { reg: r(1), moved },
        index: Src(r(index)).into(),
        value: Arg {
            reg: r(value),
            moved: value_moved,
        },
        miss: pc(miss),
    }
}

/// Element 0 of the array `v`.
fn first_of(m: &Machine<'_, '_>, v: Value) -> Option<Value> {
    let s = array::seq(&m.rest.heap, v)?;
    array::elements(&m.rest.heap, s)?.first().copied()
}

/// Element 0 of the array `v`, as text when it is a string.
fn first_text(m: &Machine<'_, '_>, v: Value) -> Option<String> {
    let first = first_of(m, v)?.as_cell()?;
    let mut out = Vec::new();
    m.rest.heap.read_string(first, &mut out);
    String::from_utf8(out).ok()
}

/// A write that takes the register of an array nothing else holds
/// changes it in place: the only cells made are the array's and the string's,
/// whether the value is taken or shared.
#[test]
fn a_write_that_takes_an_array_with_one_holder_makes_no_cell() {
    for value_moved in [true, false] {
        after(5, a_write(0, true, value_moved, 0), |m, got| {
            assert_eq!(m.rest.heap.made(), 2);
            let v = *got.as_ref().expect("the function returns");
            assert_eq!(first_text(m, v).as_deref(), Some("7"));
            the_only_cell_left(m, got);
        });
    }
}

/// A write that shares its array's register finds two holders and
/// copies the cell. The register's array is as it was.
#[test]
fn a_write_that_shares_its_array_copies_and_leaves_the_old_one_alone() {
    after(5, a_write(0, false, true, 0), |m, got| {
        assert_eq!(m.rest.heap.made(), 3);
        let v = *got.as_ref().expect("the function returns");
        assert_eq!(first_text(m, v).as_deref(), Some("7"));
        the_only_cell_left(m, got);
    });
    // The same write, with the old array kept to look at afterwards.
    let mut kept = a_write(0, false, true, 0);
    kept[6] = ret(1);
    after(5, kept, |m, got| {
        let v = *got.as_ref().expect("the function returns");
        let first = first_of(m, v);
        assert_eq!(first.map(|x| x.bits()), Some(Value::NIL.bits()));
        the_only_cell_left(m, got);
    });
}

/// A write at an index the array does not have continues at its miss
/// target. It has written nothing and taken nothing, however its
/// operands are marked: the array and the value are still in their
/// registers with one holder each, and the destination holds what it
/// held.
#[test]
fn a_write_that_misses_takes_nothing_and_writes_nothing() {
    for index in [1, -1, 1 << 40] {
        for moved in [true, false] {
            after(5, a_write(index, moved, moved, 1), |m, got| {
                assert_eq!(m.rest.heap.made(), 2, "index {index}");
                let v = *got.as_ref().expect("the function returns");
                let first = first_of(m, v);
                assert_eq!(first.map(|x| x.bits()), Some(Value::NIL.bits()));
                the_only_cell_left(m, got);
            });
            after(5, a_write(index, moved, moved, 4), |m, got| {
                let v = *got.as_ref().expect("the function returns");
                let is_new = |c| m.rest.heap.string_is(c, b"7");
                assert!(v.as_cell().is_some_and(is_new));
                the_only_cell_left(m, got);
            });
            after(5, a_write(index, moved, moved, 2), |m, got| {
                let bits = got.map(|v| v.bits());
                assert_eq!(bits, Ok(Value::int(7).expect("small").bits()));
                assert_eq!(m.rest.heap.live(), 0);
            });
        }
    }
}

/// The value may sit in the array's own register. The array is read
/// before the value is taken, so the write shares the array, finds two
/// holders, and puts the old array in a copy.
#[test]
fn a_write_of_the_array_into_itself_holds_the_old_array() {
    let mut ins = an_array_in_r1().to_vec();
    ins.extend([
        int(3, 0),
        write(3, 1, false, true, 5),
        ret(2),
        Ins::Bad { why: WhyId(0) },
    ]);
    after(5, ins, |m, got| {
        let v = *got.as_ref().expect("the function returns");
        let outer = v.as_cell().expect("an array");
        let inner = first_of(m, v).expect("the old array, as the element");
        let inner = inner.as_cell().expect("an array");
        assert_ne!(inner, outer);
        assert_eq!(m.rest.heap.unique(inner), Ok(true));
        let first = first_of(m, Value::cell(inner)).map(|x| x.bits());
        assert_eq!(first, Some(Value::NIL.bits()));
        the_only_cell_left(m, got);
    });
}

/// A function that writes -1 into the range `2..6` in `r1` at `index`,
/// and returns what is in `from`: `r2` for the array the write made, or
/// `r1` for the range. A miss returns the range.
fn a_write_to_a_range(index: i64, moved: bool, from: u8) -> Vec<Ins<Reg>> {
    vec![
        int(0, 2),
        int(4, 6),
        Ins::Range {
            dst: Dst(r(1)),
            start: Src(r(0)).into(),
            end: Src(r(4)).into(),
        },
        int(3, index),
        int(4, -1),
        write(3, 4, moved, false, 7),
        ret(from),
        ret(1),
    ]
}

/// The Ints in the array `v`, or none when it is a range.
fn stored_ints(m: &Machine<'_, '_>, v: Value) -> Option<Vec<i64>> {
    let s = m.rest.seq(v).ok()?;
    let int = |x: Value| match x.view() {
        View::Int(n) => Some(n),
        _ => None,
    };
    let elements = array::elements(&m.rest.heap, s)?;
    elements.into_iter().map(int).collect()
}

/// The two ends of the range `v`, or none when it is not a range.
fn range_ends(m: &Machine<'_, '_>, v: Value) -> Option<(i64, i64)> {
    match m.rest.seq(v) {
        Ok(Seq::Range { start, end }) => Some((start, end)),
        Ok(Seq::Empty | Seq::Flat(_) | Seq::Tree(_)) | Err(_) => None,
    }
}

/// A range stores no elements, so a write that does not miss builds its
/// elements into an array and writes into that, which is one cell beside the
/// range's own. The range is given up when the write takes its
/// register, and is still the range it was when the write shares it. A
/// miss builds nothing.
#[test]
fn a_write_to_a_range_builds_an_array_and_leaves_the_range_alone() {
    for moved in [true, false] {
        after(5, a_write_to_a_range(1, moved, 2), |m, got| {
            assert_eq!(m.rest.heap.made(), 2, "moved {moved}");
            let v = *got.as_ref().expect("the function returns");
            assert_eq!(stored_ints(m, v), Some(vec![2, -1, 4, 5]));
            the_only_cell_left(m, got);
        });
        for index in [4, -1] {
            after(5, a_write_to_a_range(index, moved, 2), |m, got| {
                assert_eq!(m.rest.heap.made(), 1, "index {index}");
                let v = *got.as_ref().expect("the function returns");
                assert_eq!(range_ends(m, v), Some((2, 6)));
                the_only_cell_left(m, got);
            });
        }
    }
    after(5, a_write_to_a_range(1, false, 1), |m, got| {
        let v = *got.as_ref().expect("the function returns");
        assert_eq!(range_ends(m, v), Some((2, 6)));
        the_only_cell_left(m, got);
    });
}

/// A write to something that is not an array, or at something that is
/// not an Int, stops the run and says what it found.
#[test]
fn a_write_to_what_is_not_an_array_or_at_what_is_not_an_int_stops() {
    let mut not_an_array = a_write(0, true, true, 0);
    not_an_array[1] = constant(1, Value::bool(true));
    after(5, not_an_array, |_, got| {
        let stopped = got.map(|v| v.bits());
        let want = Broken::NotAnArray(View::Bool(true));
        assert_eq!(stopped, Err(Stop::broken(want)));
    });
    let mut not_an_int = a_write(0, true, true, 0);
    not_an_int[3] = constant(3, Value::bool(false));
    after(5, not_an_int, |_, got| {
        let stopped = got.map(|v| v.bits());
        let want = Broken::Position(View::Bool(false));
        assert_eq!(stopped, Err(Stop::broken(want)));
    });
}

/// A write through a node that was freed while the array still pointed
/// at it stops the run as a wrong count, at the write.
#[test]
fn a_write_through_a_freed_node_stops_the_run_as_a_dead_cell() {
    let ins = vec![
        mv(1, 0, true),
        int(3, 33),
        write(3, 3, true, false, 4),
        ret(2),
        ret(1),
    ];
    let with_a_freed_leaf = |heap: &mut Heap| {
        let array = array::from_values(heap, &[Value::NIL; 34]).expect("room");
        // The tail is the fourth of the root's words.
        let root = array.as_cell().expect("a root");
        let tail = heap.data(root).get(3).copied().map(Value::from_bits);
        let leaf = tail.and_then(Value::as_cell).expect("a tail leaf");
        heap.release(leaf).expect("a live cell");
        Some(array)
    };
    after_given(5, ins, with_a_freed_leaf, |_, got| {
        let stopped = got.map(|v| v.bits());
        assert_eq!(stopped, Err(Stop::broken(Broken::DeadCell)));
    });
}

/// The array and map code reports a freed cell as a heap fault, and
/// the run stops with it as a wrong count, not as a full heap.
#[test]
fn a_push_onto_a_freed_array_stops_the_run_as_a_dead_cell() {
    after_running(HOLDS_A_CELL, |m, _| {
        let cell = held_by_a_global(m);
        m.rest.heap.release(cell).expect("the global's reference");
        let freed = Stored::Tree(cell);
        let pushed = array::push(&mut m.rest.heap, freed, Value::NIL, End::Back);
        let pushed = pushed.map(Value::bits).map_err(fault);
        assert_eq!(pushed, Err(Stop::broken(Broken::DeadCell)));
        assert_eq!(fault(Fault::Full), Stop::HeapFull);
    });
}

/// A run that goes past the code's end, or whose last frame returns to
/// nothing, stops and says so. So does one that counts its frames past a link
/// that leads to none.
#[test]
fn a_run_that_leaves_the_code_stops() {
    let body = vec![Ins::Jump { to: pc(1) }];
    after(5, body, |_, got| {
        let stopped = got.map(|v| v.bits());
        let func = "test.function".to_string();
        assert_eq!(stopped, Err(Stop::broken(Broken::RanPastEnd { func })));
    });
    on_a_machine(|m| {
        let at = started(m, Link::new(0, Back::new(Room(9), Dst(RESULT))));
        let got = m.goes_on(at).map(|v| v.bits());
        assert_eq!(got, Err(Stop::broken(Broken::NoWindow)));
    });
    let depth = Ins::StackDepth { dst: Dst(r(1)) };
    let halt = Ins::Halt { src: Taken(r(1)) };
    let code = function(0, 5, vec![depth, halt]);
    for (below, want) in [
        (0, Ok(Value::int(1).expect("small").bits())),
        (9, Err(Stop::broken(Broken::NoWindow))),
    ] {
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let mut m = Machine::new(code, &mut host);
        let at = started(&mut m, Link::new(0, Back::new(Room(below), Dst(RESULT))));
        assert_eq!(m.goes_on(at).map(|v| v.bits()), want, "{below}");
    }
}

/// Start a frame at the bottom of `m`'s stack, which returns where `link`
/// says, and give where to run it from.
fn started(m: &mut Machine<'_, '_>, link: Link) -> At {
    m.start_with_nils();
    m.grow(0).expect("room");
    window(&mut m.stack, 0).expect("a window").start(link);
    At {
        pc: START as usize,
        base: 0,
    }
}

/// Run `check` on a machine that has run nothing, to call small functions on
/// by hand.
fn on_a_machine(check: impl FnOnce(&mut Machine<'_, '_>)) {
    after(5, vec![ret(0)], |m, got| {
        assert_eq!(got.map(|v| v.bits()), Ok(Value::NIL.bits()));
        check(m);
    });
}

/// A function that does `ins` and returns what it left in `dst`.
fn stores(ins: Ins<Reg>, dst: u8) -> &'static Checked {
    function(2, 5, vec![ins, ret(dst)])
}

/// A function that returns whether `ins` fell through, for an instruction
/// that jumps to 3 or does not.
fn falls_through(ins: Ins<Reg>) -> &'static Checked {
    let answer = |b: bool| constant(2, Value::bool(b));
    function(2, 5, vec![ins, answer(true), ret(2), answer(false), ret(2)])
}

/// Call `code`'s function and empty the registers again. A run that stops
/// leaves what they held.
fn call(m: &mut Machine<'_, '_>, code: &'static Checked, args: &[Value]) -> Result<Value, Stop> {
    m.rest.runs(code);
    let got = m.calls(&code.toplevels[0], args);
    assert_eq!(emptied(m), Ok(()));
    got
}

/// Give up what the stack holds.
fn emptied(m: &mut Machine<'_, '_>) -> Result<(), DeadCell> {
    for slot in &mut m.stack {
        let held = held_cell(std::mem::replace(slot, Value::NIL));
        held.map_or(Ok(()), |cell| m.rest.heap.release(cell))?;
    }
    Ok(())
}

/// What an instruction's answer should be, when the operands are numbers.
#[derive(Debug, PartialEq)]
enum Answer {
    Int(BigInt),
    Bits(u64),
}

/// Check that `got` is `want`, in the one form it has, and give it up.
fn is(m: &mut Machine<'_, '_>, got: Result<Value, Stop>, want: &Answer, what: &dyn Fn() -> String) {
    let v = got.unwrap_or_else(|stop| panic!("{}: {stop:?}", what()));
    match want {
        Answer::Int(n) => {
            let small = n.to_i64().and_then(Value::int).is_some();
            assert_eq!(v.small_int().is_some(), small, "{}: its form", what());
            let number = int::read(&m.rest.heap, v).expect("an Int").big();
            assert_eq!(number, *n, "{}", what());
        }
        Answer::Bits(bits) => assert_eq!(v.bits(), *bits, "{}: {v:?}", what()),
    }
    assert_eq!(m.rest.release(v), Ok(()));
    assert_eq!(m.rest.heap.live(), 0, "{}: cells left", what());
}

/// Every instruction in the list of a family that writes the register `dst`,
/// with its operator. A comparison comes with the jump it becomes too.
macro_rules! of_pairs {
    ([] $($name:ident $op:path),*) => {
        |dst: u8| vec![$((
            Ins::$name { dst: Dst(r(dst)), a: Src(r(0)).into(), b: Src(r(1)).into() },
            $op,
        )),*]
    };
}
macro_rules! with_constant {
    ([] $($name:ident $op:path),*) => {
        |k, dst: u8| vec![$((
            Ins::$name { dst: Dst(r(dst)), a: Src(r(0)).into(), k },
            $op,
        )),*]
    };
}
macro_rules! compare_pairs {
    ([] $($name:ident $jump:ident $op:path),*) => {
        |dst: u8| vec![$((
            Ins::$name { dst: Dst(r(dst)), a: Src(r(0)).into(), b: Src(r(1)).into() },
            Ins::$jump { a: Src(r(0)).into(), b: Src(r(1)).into(), to: pc(3) },
            $op,
        )),*]
    };
}
macro_rules! compare_with_constant {
    ([] $($name:ident $jump:ident $op:path),*) => {
        |k, dst: u8| vec![$((
            Ins::$name { dst: Dst(r(dst)), a: Src(r(0)).into(), k },
            Ins::$jump { a: Src(r(0)).into(), k, to: pc(3) },
            $op,
        )),*]
    };
}

/// The registers an instruction may write: both its operands' and another,
/// or its one operand's and another.
const OVER_TWO: [u8; 3] = [0, 1, 2];
const OVER_ONE: [u8; 2] = [0, 2];

/// Ints at every edge there is: both ends of the small range and just past
/// them, one word and past it, two words and past those.
fn edge_ints() -> Vec<BigInt> {
    let each = [
        BigInt::from(0),
        BigInt::from(1),
        BigInt::from(2),
        BigInt::from(7),
        BigInt::from(1 << 13),
        BigInt::from(69_069),
        BigInt::from(1 << 25),
        BigInt::from(1_i64 << 49),
        BigInt::from((1_i64 << 50) - 1),
        BigInt::from(1_i64 << 50),
        BigInt::from((1_i64 << 50) + 1),
        BigInt::from(i64::MAX),
        BigInt::from(u64::MAX),
        BigInt::from(u64::MAX) + 1,
        BigInt::from(i128::MAX) + 1,
        BigInt::from(3) << 200,
    ];
    each.into_iter().flat_map(|n| [n.clone(), -n]).collect()
}

/// Two hundred Ints of every size from one bit to 120, from a generator that
/// gives the same ones each time.
fn some_ints() -> Vec<BigInt> {
    let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    (0..200u32)
        .map(|i| {
            let wide = BigInt::from(next()) << 64 | BigInt::from(next());
            let n: BigInt = wide >> (128 - (i % 120 + 1));
            if next() % 2 == 0 { n } else { -n }
        })
        .collect()
}

fn small_ints(of: &[BigInt]) -> Vec<(SmallInt, BigInt)> {
    let small = |n: &BigInt| n.to_i64().and_then(SmallInt::new);
    of.iter()
        .filter_map(|n| Some((small(n)?, n.clone())))
        .collect()
}

/// What `a op b` is, worked out on `num-bigint`'s numbers here.
fn exact(op: Arith, a: &BigInt, b: &BigInt) -> Answer {
    Answer::Int(match op {
        Arith::Add => a + b,
        Arith::Sub => a - b,
        Arith::Mul => a * b,
        Arith::Div => a.checked_div(b).unwrap_or_default(),
        Arith::Rem if b.sign() == num_bigint::Sign::NoSign => a.clone(),
        Arith::Rem => a % b,
    })
}

fn truth(b: bool) -> Answer {
    Answer::Bits(Value::bool(b).bits())
}

/// Each Int instruction gives what `num-bigint` gives, in the number's one
/// form, with a small or a big Int on either side, whichever register it
/// writes, and leaves no cell behind.
fn int_instructions_agree(xs: &[BigInt], pairs: &[(BigInt, BigInt)]) {
    on_a_machine(|m| {
        let value = |m: &mut Machine<'_, '_>, n: &BigInt| {
            bigint::value(&mut m.rest.heap, n.clone()).expect("room")
        };
        let mut two = Vec::new();
        for dst in OVER_TWO {
            for (ins, op) in int_arith!(of_pairs)(dst) {
                two.push((stores(ins, dst), format!("{op:?} into r{dst}"), Ok(op)));
            }
            for (stored, _, op) in int_compare!(compare_pairs)(dst) {
                two.push((stores(stored, dst), format!("{op:?} into r{dst}"), Err(op)));
            }
        }
        for (_, jump, op) in int_compare!(compare_pairs)(2) {
            two.push((falls_through(jump), format!("jump unless {op:?}"), Err(op)));
        }
        for (a, b) in pairs {
            for (body, name, op) in &two {
                let args = [value(m, a), value(m, b)];
                let want = match op {
                    Ok(op) => exact(*op, a, b),
                    Err(op) => truth(op.holds(a.cmp(b))),
                };
                let got = call(m, body, &args);
                is(m, got, &want, &|| format!("{a} {name} {b}"));
            }
        }
        for (k, n) in small_ints(xs) {
            let mut one = Vec::new();
            let mut compares = Vec::new();
            for dst in OVER_ONE {
                if let Some(by) = Amount::new(k) {
                    for (ins, op) in int_step!(with_constant)(by, dst) {
                        one.push((stores(ins, dst), dst, op, false));
                    }
                }
                for (ins, op) in int_arith_k!(with_constant)(k, dst) {
                    one.push((stores(ins, dst), dst, op, false));
                }
                for (ins, op) in int_arith_k_first!(with_constant)(k, dst) {
                    one.push((stores(ins, dst), dst, op, true));
                }
                for (stored, jump, op) in int_compare_k!(compare_with_constant)(k.word(), dst) {
                    compares.push((stores(stored, dst), falls_through(jump), dst, op));
                }
            }
            for x in xs {
                for (body, dst, op, k_first) in &one {
                    let (a, b) = if *k_first { (&n, x) } else { (x, &n) };
                    let args = [value(m, x), Value::NIL];
                    let got = call(m, body, &args);
                    is(m, got, &exact(*op, a, b), &|| {
                        format!("{a} {op:?} {b} into r{dst}")
                    });
                }
                for (stored, jump, dst, op) in &compares {
                    let want = truth(op.holds(x.cmp(&n)));
                    for body in [stored, jump] {
                        let args = [value(m, x), Value::NIL];
                        let got = call(m, body, &args);
                        is(m, got, &want, &|| format!("{x} {op:?} {n} into r{dst}"));
                    }
                }
            }
        }
        for dst in OVER_ONE {
            let neg = Ins::IntNeg {
                dst: Dst(r(dst)),
                a: Src(r(0)).into(),
            };
            let body = stores(neg, dst);
            for x in xs {
                let args = [value(m, x), Value::NIL];
                let got = call(m, body, &args);
                is(m, got, &Answer::Int(-x), &|| format!("-{x} into r{dst}"));
            }
        }
    });
}

#[test]
fn int_instructions_are_right_at_every_edge() {
    let xs = edge_ints();
    let pairs: Vec<_> = xs
        .iter()
        .flat_map(|a| xs.iter().map(|b| (a.clone(), b.clone())))
        .collect();
    int_instructions_agree(&xs, &pairs);
}

#[test]
fn int_instructions_are_right_on_numbers_of_every_size() {
    let xs = some_ints();
    let pairs: Vec<_> = xs.iter().cloned().zip(xs.iter().rev().cloned()).collect();
    int_instructions_agree(&xs[..40], &pairs);
}

/// Floats at every edge, as [`edge_ints`] is for Ints.
fn edge_floats() -> Vec<f64> {
    let each = [
        0.0,
        f64::from_bits(1),
        f64::MIN_POSITIVE,
        1e-300,
        0.1,
        1.0,
        1.5,
        2.0,
        7.5,
        1e300,
        f64::MAX,
    ];
    each.into_iter().flat_map(|x| [x, -x]).collect()
}

/// What `a op b` is for two Floats, by the rules of `docs/semantics.md`.
fn ruled(op: Arith, a: f64, b: f64) -> Answer {
    let x = match op {
        Arith::Add => a + b,
        Arith::Sub => a - b,
        Arith::Mul => a * b,
        Arith::Div if b == 0.0 => 0.0,
        Arith::Div => a / b,
        Arith::Rem if b == 0.0 => a,
        Arith::Rem => a % b,
    };
    Answer::Bits(x.clamp(-f64::MAX, f64::MAX).to_bits())
}

/// Each Float instruction follows the rules, bit for bit, so a divide by zero
/// is 0.0, an answer too large is the largest Float, and a zero keeps its
/// sign.
#[test]
fn float_instructions_are_right_at_every_edge() {
    on_a_machine(|m| {
        let xs = edge_floats();
        let mut two = Vec::new();
        for dst in OVER_TWO {
            for (ins, op) in float_arith!(of_pairs)(dst) {
                two.push((stores(ins, dst), format!("{op:?} into r{dst}"), Ok(op)));
            }
            for (stored, _, op) in float_compare!(compare_pairs)(dst) {
                two.push((stores(stored, dst), format!("{op:?} into r{dst}"), Err(op)));
            }
        }
        for (_, jump, op) in float_compare!(compare_pairs)(2) {
            two.push((falls_through(jump), format!("jump unless {op:?}"), Err(op)));
        }
        let holds = |op: Order, a: f64, b: f64| {
            truth(match op {
                Order::Lt => a < b,
                Order::Le => a <= b,
                Order::Gt => a > b,
                Order::Ge => a >= b,
            })
        };
        for &a in &xs {
            for &b in &xs {
                let args = [Value::float(a), Value::float(b)];
                for (body, name, op) in &two {
                    let want = match op {
                        Ok(op) => ruled(*op, a, b),
                        Err(op) => holds(*op, a, b),
                    };
                    let got = call(m, body, &args);
                    is(m, got, &want, &|| format!("{a:e} {name} {b:e}"));
                }
            }
        }
        for &n in &xs {
            let k = Float::new(n);
            let mut one = Vec::new();
            let mut compares = Vec::new();
            for dst in OVER_ONE {
                for (ins, op) in float_arith_k!(with_constant)(k, dst) {
                    one.push((stores(ins, dst), dst, op, false));
                }
                for (ins, op) in float_arith_k_first!(with_constant)(k, dst) {
                    one.push((stores(ins, dst), dst, op, true));
                }
                for (stored, jump, op) in float_compare_k!(compare_with_constant)(k, dst) {
                    compares.push((stores(stored, dst), falls_through(jump), dst, op));
                }
            }
            for &x in &xs {
                let args = [Value::float(x), Value::NIL];
                for (body, dst, op, k_first) in &one {
                    let (a, b) = if *k_first { (n, x) } else { (x, n) };
                    let got = call(m, body, &args);
                    is(m, got, &ruled(*op, a, b), &|| {
                        format!("{a:e} {op:?} {b:e} into r{dst}")
                    });
                }
                for (stored, jump, dst, op) in &compares {
                    for body in [stored, jump] {
                        let got = call(m, body, &args);
                        is(m, got, &holds(*op, x, n), &|| {
                            format!("{x:e} {op:?} {n:e} into r{dst}")
                        });
                    }
                }
            }
        }
        for dst in OVER_ONE {
            let neg = Ins::FloatNeg {
                dst: Dst(r(dst)),
                a: Src(r(0)),
            };
            let body = stores(neg, dst);
            for &x in &xs {
                let got = call(m, body, &[Value::float(x), Value::NIL]);
                is(m, got, &Answer::Bits((-x).to_bits()), &|| {
                    format!("-{x:e} into r{dst}")
                });
            }
        }
    });
}

/// A `match` on a Float goes on where the two are equal, so a zero of either sign fits the other.
/// What is no Float fits none.
#[test]
fn a_float_is_matched_by_what_is_equal() {
    on_a_machine(|m| {
        for x in edge_floats() {
            let (src, to) = (Src(r(0)), pc(3));
            let body = falls_through(Ins::JumpUnlessFloat { src, x, to });
            for y in edge_floats() {
                let got = call(m, body, &[Value::float(y), Value::NIL]);
                is(m, got, &truth(x == y), &|| format!("{y:e} for {x:e}"));
            }
            for v in one_of_each_kind(&mut m.rest.heap) {
                if !matches!(v.view(), View::Float(_)) {
                    let got = call(m, body, &[v, Value::NIL]).map(Value::bits);
                    assert_eq!(got, Ok(Value::bool(false).bits()), "{v:?} for {x:e}");
                }
            }
            assert_eq!(m.rest.heap.live(), 0);
        }
    });
}

#[test]
fn an_int_of_any_size_becomes_a_float() {
    on_a_machine(|m| {
        let into = |dst: u8| {
            let from_int = Ins::FloatFromInt {
                dst: Dst(r(dst)),
                a: Src(r(0)).into(),
            };
            stores(from_int, dst)
        };
        for body in OVER_ONE.map(into) {
            for n in edge_ints() {
                let v = bigint::value(&mut m.rest.heap, n.clone()).expect("room");
                let want = n.to_f64().expect("a Float");
                let got = call(m, body, &[v, Value::NIL]);
                is(m, got, &Answer::Bits(want.to_bits()), &|| format!("{n}"));
            }
        }
        let huge: BigInt = BigInt::from(1) << 2000;
        let v = bigint::value(&mut m.rest.heap, huge).expect("room");
        let got = call(m, into(0), &[v, Value::NIL]);
        is(m, got, &Answer::Bits(f64::MAX.to_bits()), &|| {
            "2^2000".into()
        });
    });
}

/// A value of every kind, as an operand of the wrong kind can be. The string,
/// the tuple and the big Int are cells with one reference.
fn one_of_each_kind(heap: &mut Heap) -> Vec<Value> {
    vec![
        Value::NIL,
        Value::bool(false),
        Value::bool(true),
        Value::EMPTY_ARRAY,
        Value::func(FuncIdx(7)),
        Value::nullary(SOME_VARIANT),
        Value::float(1.5),
        Value::float(-0.0),
        Value::int(0).expect("small"),
        Value::int(-(1 << 50)).expect("small"),
        Value::cell(heap.string(b"text").expect("room")),
        Value::cell(heap.tuple(&[Value::NIL]).expect("room")),
        Value::cell(heap.big_int(&(BigInt::from(1) << 70)).expect("room")),
    ]
}

/// Call `body` with a value of each kind in each operand, and a number `with`
/// in the other, for an instruction that takes only what `takes` says. It
/// must stop with `stop`, which names the value, and leave every cell to its
/// one holder. `operands` is how many the instruction reads.
fn stops_on_the_wrong_kind(
    m: &mut Machine<'_, '_>,
    body: &'static Checked,
    operands: usize,
    with: Value,
    takes: fn(&Heap, Value) -> bool,
    stop: fn(View) -> Stop,
) {
    let kinds = one_of_each_kind(&mut m.rest.heap).len();
    m.rest.heap = Heap::default();
    for kind in 0..kinds {
        for wrong in 0..operands {
            let all = one_of_each_kind(&mut m.rest.heap);
            let v = all[kind];
            for other in all.iter().filter(|o| o.bits() != v.bits()) {
                assert_eq!(m.rest.release(*other), Ok(()));
            }
            if takes(&m.rest.heap, v) {
                assert_eq!(m.rest.release(v), Ok(()));
                continue;
            }
            let mut args = [with, with];
            args[wrong] = v;
            let view = v.view();
            let got = call(m, body, &args).map(|v| v.bits());
            assert_eq!(got, Err(stop(view)), "{:?} on {view:?}", body.ins[1]);
            assert_eq!(m.rest.heap.live(), 0, "{:?} on {view:?}", body.ins[1]);
        }
    }
}

/// An Int instruction stops on any operand that is no Int, and a Float one on
/// any that is no Float, whichever side it is on. A Float instruction reads
/// its operands' words unchecked, so this is what shows that its test of the
/// answer catches every kind of word.
#[test]
fn every_operator_instruction_stops_on_an_operand_of_the_wrong_kind() {
    on_a_machine(|m| {
        let is_int = |heap: &Heap, v: Value| match v.view() {
            View::Int(_) => true,
            View::Cell(c) => heap.kind(c) == Some(Kind::BigInt),
            View::Float(_)
            | View::Nil
            | View::Bool(_)
            | View::EmptyArray
            | View::Func(_)
            | View::Nullary(_)
            | View::Frozen(_) => false,
        };
        let is_float = |_: &Heap, v: Value| matches!(v.view(), View::Float(_));
        let no_int = |v| Stop::broken(Broken::IntOperation(v));
        let no_float = |v| Stop::broken(Broken::FloatOperation(v));
        let (seven, half) = (Value::int(7).expect("small"), Value::float(0.5));
        let (small, held) = (SmallInt::new(7).expect("small"), Float::new(0.5));

        let mut ints: Vec<(&'static Checked, usize)> = Vec::new();
        ints.extend(
            int_arith!(of_pairs)(2)
                .into_iter()
                .map(|(i, _)| (stores(i, 2), 2)),
        );
        for by in [0, 1, 1 << 49] {
            let steps = int_step!(with_constant)(Amount::of(by), 2);
            ints.extend(steps.into_iter().map(|(i, _)| (stores(i, 2), 1)));
        }
        ints.extend(
            int_arith_k!(with_constant)(small, 2)
                .into_iter()
                .map(|(i, _)| (stores(i, 2), 1)),
        );
        ints.extend(
            int_arith_k_first!(with_constant)(small, 2)
                .into_iter()
                .map(|(i, _)| (stores(i, 2), 1)),
        );
        for (stored, jump, _) in int_compare!(compare_pairs)(2) {
            ints.extend([(stores(stored, 2), 2), (falls_through(jump), 2)]);
        }
        for (stored, jump, _) in int_compare_k!(compare_with_constant)(small.word(), 2) {
            ints.extend([(stores(stored, 2), 1), (falls_through(jump), 1)]);
        }
        let (dst, a) = (Dst(r(2)), Src(r(0)));
        ints.push((stores(Ins::IntNeg { dst, a: a.into() }, 2), 1));
        ints.push((stores(Ins::FloatFromInt { dst, a: a.into() }, 2), 1));
        assert_eq!(ints.len(), 5 + 6 + 3 + 1 + 8 + 12 + 2);
        for (body, operands) in ints {
            stops_on_the_wrong_kind(m, body, operands, seven, is_int, no_int);
        }

        let mut floats: Vec<(&'static Checked, usize)> = Vec::new();
        floats.extend(
            float_arith!(of_pairs)(2)
                .into_iter()
                .map(|(i, _)| (stores(i, 2), 2)),
        );
        floats.extend(
            float_arith_k!(with_constant)(held, 2)
                .into_iter()
                .map(|(i, _)| (stores(i, 2), 1)),
        );
        floats.extend(
            float_arith_k_first!(with_constant)(held, 2)
                .into_iter()
                .map(|(i, _)| (stores(i, 2), 1)),
        );
        for (stored, jump, _) in float_compare!(compare_pairs)(2) {
            floats.extend([(stores(stored, 2), 2), (falls_through(jump), 2)]);
        }
        for (stored, jump, _) in float_compare_k!(compare_with_constant)(held, 2) {
            floats.extend([(stores(stored, 2), 1), (falls_through(jump), 1)]);
        }
        floats.push((stores(Ins::FloatNeg { dst, a }, 2), 1));
        assert_eq!(floats.len(), 5 + 4 + 2 + 4 + 8 + 1);
        for (body, operands) in floats {
            stops_on_the_wrong_kind(m, body, operands, half, is_float, no_float);
        }

        let is_bool = |_: &Heap, v: Value| matches!(v.view(), View::Bool(_));
        let truth = Value::bool(true);
        let not = stores(Ins::Not { dst, a }, 2);
        let no_not = |v| Stop::broken(Broken::NotOnNonBool(v));
        stops_on_the_wrong_kind(m, not, 1, truth, is_bool, no_not);
        let branch = falls_through(Ins::JumpIfFalse { cond: a, to: pc(3) });
        let no_branch = |v| Stop::missing(Missing::Branch(v));
        stops_on_the_wrong_kind(m, branch, 1, truth, is_bool, no_branch);
        for b in [true, false] {
            for (body, want) in [(not, !b), (branch, b)] {
                let got = call(m, body, &[Value::bool(b), Value::NIL]);
                is(m, got, &Answer::Bits(Value::bool(want).bits()), &|| {
                    format!("{b}")
                });
            }
        }
    });
}

/// Call `instr` with `args` on a heap that is full once it holds them, for an
/// answer that needs a cell. It must stop with `HeapFull` and leave each
/// operand with one holder.
fn finds_the_heap_full(m: &mut Machine<'_, '_>, ins: Ins<Reg>, dst: u8, args: [&BigInt; 2]) {
    let what = format!("{ins:?} on {args:?}");
    let mut room = Heap::default();
    let hold = |heap: &mut Heap| args.map(|n| bigint::value(heap, n.clone()).expect("room"));
    hold(&mut room);
    m.rest.heap = Heap::limited(room.words_used());
    let args = hold(&mut m.rest.heap);
    let held = m.rest.heap.live();
    let code = stores(ins, dst);
    m.rest.runs(code);
    let got = m.calls(&code.toplevels[0], &args).map(|v| v.bits());
    assert_eq!(got, Err(Stop::HeapFull), "{what}");
    assert_eq!(m.rest.heap.live(), held, "{what}");
    assert_eq!(emptied(m), Ok(()), "{what}");
    assert_eq!(m.rest.heap.live(), 0, "{what}");
}

/// An Int instruction whose answer needs a cell, on a heap with no room for
/// one, stops and leaves its operands as they were, whichever register it was
/// to write.
#[test]
fn an_int_answer_with_no_room_stops_and_keeps_its_operands() {
    on_a_machine(|m| {
        let top = BigInt::from((1_i64 << 50) - 1);
        let bottom = BigInt::from(-(1_i64 << 50));
        let (one, big) = (BigInt::from(1), BigInt::from(3) << 200);
        let k = SmallInt::new(1).expect("small");
        for over in OVER_TWO {
            let (dst, a, b) = (Dst(r(over)), Src(r(0)), Src(r(1)));
            finds_the_heap_full(
                m,
                Ins::IntAdd {
                    dst,
                    a: a.into(),
                    b: b.into(),
                },
                over,
                [&top, &one],
            );
            finds_the_heap_full(
                m,
                Ins::IntAdd {
                    dst,
                    a: a.into(),
                    b: b.into(),
                },
                over,
                [&big, &big],
            );
            finds_the_heap_full(
                m,
                Ins::IntMul {
                    dst,
                    a: a.into(),
                    b: b.into(),
                },
                over,
                [&big, &top],
            );
        }
        for over in OVER_ONE {
            let (dst, a) = (Dst(r(over)), Src(r(0)));
            for n in [&top, &big] {
                finds_the_heap_full(
                    m,
                    Ins::IntAddK {
                        dst,
                        a: a.into(),
                        k: Amount::of(1),
                    },
                    over,
                    [n, &one],
                );
            }
            finds_the_heap_full(
                m,
                Ins::IntRSubK {
                    dst,
                    k,
                    a: a.into(),
                },
                over,
                [&bottom, &one],
            );
            for n in [&bottom, &big] {
                finds_the_heap_full(m, Ins::IntNeg { dst, a: a.into() }, over, [n, &one]);
            }
        }
    });
}

/// Registers enough for a recursion of [`DEEP`] that ends, so that one that does not
/// stops.
const DEEP_STACK: usize = 1 << 16;

/// A recursion through each kind of call there is, with the kinds it is to be
/// loaded as and what it prints for `N` of 30. Each holds a string or an array
/// through it, so that a call that counted twice, or not at all, shows.
const DEEP: [(&[&str], &str, &str); 14] = [
    (
        &["Call1", "Call0"],
        "fn leaf() String { if N < 0 { leaf() } else { \"${N}\" } }\n\
         fn down(n Int) String { if n == 0 { \"${leaf()}\" } else { \"${down(n - 1)}.\" } }\n\
         pub fn main() { println(string::length(down(N))) }\n",
        "32\n",
    ),
    (
        &["Call1Share"],
        "fn down(xs Array(Int)) Int {\n\
         \tmatch xs {\n\t\t[] -> 0\n\t\t[_, ..t] -> part(t) + array::length(xs)\n\t}\n}\n\
         fn never(f b) a { never(f) }\n\
         fn part(xs Array(Int)) Int {\n\
         \tif N < 0 { never(down) } else { down(xs) + array::length(xs) }\n}\n\
         pub fn main() { println(down([..{ 0..N }, 1])) }\n",
        "961\n",
    ),
    (
        &["Call2"],
        "fn down(s String, n Int) Int {\n\
         \tif n == 0 { string::length(s) } else { down(\"${s}x\", n - 1) + 1 }\n}\n\
         pub fn main() { println(down(\"\", N)) }\n",
        "60\n",
    ),
    (
        &["Call2Share"],
        "fn down(s String, n Int) String {\n\
         \tif n == 0 { s } else { down(s, n - 1) + s }\n}\n\
         pub fn main() { println(string::length(down(\"ab\", N))) }\n",
        "62\n",
    ),
    (
        &["Call3", "Call3Share"],
        "fn down(s String, t String, n Int) Int {\n\
         \tif n == 0 { 0 } else { down(t, s, n - 1) + last(s, n, n) }\n}\n\
         fn last(s String, a Int, b Int) Int {\n\
         \tif a == 0 { string::length(s) + b } else { last(\"${s}y\", 0, 0) + 1 }\n}\n\
         pub fn main() { println(down(\"ab\", \"c\", N)) }\n",
        "105\n",
    ),
    (
        &["Call"],
        "fn down(s String, n Int, a Int, b Int, t String) Int {\n\
         \tif n == 0 { a + b + string::length(t) } else { down(s, n - 1, b, a, \"${t}z\") + string::length(s) }\n}\n\
         pub fn main() { println(down(\"ab\", N, 1, 2, \"\")) }\n",
        "93\n",
    ),
    (
        &["Call4"],
        "fn down(s String, n Int, a Int, b Int) Int {\n\
         \tif n == 0 { a + b + string::length(s) } else { down(\"${s}z\", n - 1, b, a) + 1 }\n}\n\
         pub fn main() { println(down(\"ab\", N, 1, 2)) }\n",
        "65\n",
    ),
    (
        &["CallWide"],
        "fn down(s String, n Int, a Int, b Int, t String, c Int, d Int) Int {\n\
         \tif n == 0 { a + b + c + d + string::length(t) } else { down(s, n - 1, b, a, \"${t}z\", d, c) + string::length(s) }\n}\n\
         pub fn main() { println(down(\"ab\", N, 1, 2, \"\", 3, 4)) }\n",
        "100\n",
    ),
    (
        &["CallSelf", "RetClosure", "GetCapture"],
        "pub fn main() {\n\
         \tkept = \"${N}\"\n\
         \tdown = fn(s, n) { if n == 0 { \"${s}${kept}\" } else { \"${down(s, n - 1)}${s}\" } }\n\
         \tprintln(string::length(down(\"ab\", N)))\n}\n",
        "64\n",
    ),
    (
        &["CallSelfWide"],
        "pub fn main() {\n\
         \tkept = \"${N}\"\n\
         \tdown = fn(s, n, a, b, c, d, e) {\n\
         \t\tif n == 0 { \"${s}${kept}\" } else { \"${down(s, n - 1, b, c, d, e, a)}${s}\" }\n\t}\n\
         \tprintln(string::length(down(\"ab\", N, 1, 2, 3, 4, 5)))\n}\n",
        "64\n",
    ),
    (
        &["CallValue"],
        "fn down(f fn(String, Int, Int) String, n Int) Int {\n\
         \tif n == 0 { 0 } else { down(fn(s, a, b) f(\"${s}.\", b, a), n - 1) + string::length(f(\"\", n, n)) }\n}\n\
         pub fn main() {\n\tkept = \"ab\"\n\tprintln(down(fn(s, _a, _b) \"${s}${kept}\", N))\n}\n",
        "495\n",
    ),
    (
        &["CallValueFew"],
        "fn down(f fn(String) String, n Int) Int {\n\
         \tif n == 0 { 0 } else { down(fn(s) f(\"${s}.\"), n - 1) + string::length(f(\"\")) }\n}\n\
         pub fn main() {\n\tkept = \"ab\"\n\tprintln(down(fn(s) \"${s}${kept}\", N))\n}\n",
        "495\n",
    ),
    (
        &["CallValueWide"],
        "fn down(f fn(Int, Int, Int, Int, Int, Int, String) String, n Int) String {\n\
         \tif n == 0 { \"${f(1, 2, 3, 4, 5, 6, \"x\")}\" } else {\n\t\tdown(fn(a, b, c, d, e, g, s) \"${f(b, c, d, e, g, a, \"${s}.\")}\", n - 1)\n\t}\n}\n\
         pub fn main() {\n\tkept = \"ab\"\n\
         \tprintln(string::length(down(fn(a, b, c, d, e, g, s) \"${s}${kept}${a + b + c + d + e + g}\", N)))\n}\n",
        "35\n",
    ),
    (
        &["CallValueFew"],
        "fn down(n Int) Array(String) {\n\
         \tif n == 0 { [\"a\"] } else {\n\
         \t\tarray::map([\"${n}\"], fn(s) \"${array::length(down(n - 1))}${folded(n)}${s}\")\n\t}\n}\n\
         fn folded(n Int) Int {\n\
         \tmap::fold(map::set(map::new(), \"k${n}\", n), 0, fn(acc, _k, v) acc + v)\n}\n\
         pub fn main() { println(down(N)) }\n",
        "[13030]\n",
    ),
];

fn deep_source(body: &str, n: usize) -> String {
    let imports = "import scarlet/array\nimport scarlet/map\nimport scarlet/string\n";
    format!("{imports}{}", body.replace('N', &n.to_string()))
}

/// What a run of `src` on a stack of no more than `limit` registers came to,
/// with how many it had at its end and what it printed. Whether it ends or
/// stops, every reference count is right then.
fn on_a_stack_of(code: &'static Checked, limit: usize) -> (Result<(), Stop>, usize, String) {
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(code, &mut host);
    m.stack_limit = limit;
    let ended = m.run();
    let len = m.stack.len();
    let ended = match ended {
        Ok(ended) => {
            assert!(ended_on(&m.stack), "a frame's registers outlived it");
            m.finish(ended, Audit::AtEnd)
        }
        Err(stop) => {
            // Only a debug build tells what a call took that then had no room.
            if POISONS {
                assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()), "{stop:?}");
            }
            Err(stop.into())
        }
    };
    drop(m);
    let out = String::from_utf8(std::mem::take(host.out())).expect("UTF-8");
    (ended, len, out)
}

/// The program of `src`, which is never freed and so has nothing behind its last instruction.
fn loaded(src: &str, audit: Audit) -> &'static Checked {
    Box::leak(Box::new(filled(src, audit).unfilled()))
}

/// The program of `src`, as a run has it.
fn filled(src: &str, audit: Audit) -> Checked {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{src}: {:?}", result.diagnostics());
    let program = result.into_runnable().expect("a clean compile is runnable");
    let checked = crate::checked(&program).expect("its counts balance");
    crate::code::load(checked, audit).expect("the program loads")
}

/// A recursion that goes deeper than the stack it starts with has room made
/// for it, in front of every kind of call, and nothing about it changes: it
/// prints what it would, and no cell is left. The stack is made longer a
/// little at a time, so any of its calls may be the one that asks.
#[test]
fn a_recursion_through_any_kind_of_call_makes_the_stack_longer() {
    for (kinds, body, out) in DEEP {
        let code = loaded(&deep_source(body, 30), Audit::Never);
        for kind in kinds {
            let loaded = code.ins.iter().any(|ins| ins.op().name() == *kind);
            assert!(loaded, "{kind}: {body}");
        }
        let (ended, _, printed) = on_a_stack_of(code, DEEP_STACK);
        assert_eq!((ended, printed.as_str()), (Ok(()), out), "{body}");

        let code = loaded(&deep_source(body, 1000), Audit::Never);
        let (ended, len, _) = on_a_stack_of(code, DEEP_STACK);
        assert_eq!(ended, Ok(()), "{body}");
        assert!(len > 1200, "{len}: {body}");
    }
}

/// A call that finds no room stops the run as a full stack, having shared and
/// written nothing: every count is right, whichever call it was and whatever it
/// was to pass. With one register more it goes one call further, until the run
/// has the room it needs.
#[test]
fn a_call_with_no_room_stops_with_every_count_right() {
    for (_, body, out) in DEEP {
        let code = loaded(&deep_source(body, 30), Audit::Never);
        let (mut stopped, mut limit) = (0, WINDOW);
        loop {
            let (ended, len, printed) = on_a_stack_of(code, limit);
            assert!(len <= limit && limit < DEEP_STACK / 8, "{len} of {limit}");
            match ended {
                Ok(()) => {
                    assert_eq!(printed, out, "{limit}: {body}");
                    break;
                }
                Err(stop) => assert_eq!(stop, Stop::StackFull, "{limit}: {body}"),
            }
            stopped += 1;
            limit += 1;
        }
        // Each of 15 frames has a link and a closure at least.
        assert!(stopped > 25, "{stopped}: {body}");
    }
    // Below a window not even the first frame is opened.
    let code = loaded("pub fn main() { println(1) }\n", Audit::Never);
    let (ended, len, _) = on_a_stack_of(code, WINDOW - 1);
    assert_eq!((ended, len), (Err(Stop::StackFull), 0));
}

/// The same recursions, with the heap checked in front of every instruction.
#[test]
fn a_recursion_is_right_at_every_instruction() {
    for (_, body, _) in DEEP {
        let src = deep_source(body, 12);
        let plain = on_a_stack_of(loaded(&src, Audit::Never), DEEP_STACK);
        assert_eq!(plain.0, Ok(()), "{body}");
        let checked = on_a_stack_of(loaded(&src, Audit::EachInstruction), DEEP_STACK);
        assert_eq!(plain, checked, "{body}");
    }
}

/// A stack longer than its limit is a full stack, and so is one past what a
/// frame's place can be numbered in. What was there is as it was. What the stack
/// does when the system has no memory to give is not tested here.
#[test]
fn a_stack_past_its_limit_is_full() {
    // The longest frame above the last that has room starts at a number of 32 bits.
    let last = u32::try_from(MAX_STACK - WINDOW).expect("32 bits");
    assert!(last.checked_add(u32::from(u16::MAX)).is_some());
    on_a_machine(|m| {
        let len = m.stack.len();
        for base in [u32::MAX, u32::MAX - 254, last + 1] {
            assert_eq!(m.grow(base), Err(Stop::StackFull), "{base}");
        }
        assert_eq!(m.stack.len(), len);
        // A stack is longer by a sixteenth than was asked for, but never past
        // its limit, and a window that fits is not asked for again.
        m.stack_limit = 1000;
        assert_eq!(m.grow(100), Ok(Grown::Longer));
        assert_eq!(m.stack.len(), 356 + 356 / 16);
        assert_eq!(m.grow(744), Ok(Grown::Longer));
        assert_eq!(m.stack.len(), 1000);
        assert_eq!(m.grow(745), Err(Stop::StackFull));
        for base in [0, 100, 744] {
            assert_eq!(m.grow(base), Ok(Grown::HadRoom), "{base}");
        }
        assert_eq!(m.stack.len(), 1000);
        assert!(ended_on(&m.stack));
    });
}

/// A loop of every kind of tail call, with what it prints. Each is also given
/// something of its own to hold in a turn.
const LOOPS: &[(&str, &str)] = &[
    // Nothing moves, and the turn leaves a big Int behind.
    (
        "fn go(n Int, acc Int) Int {\n\
         \tif n == 0 { acc } else { go(n - 1, { acc + n * 9223372036854775807 } % 1000) }\n}\n\
         pub fn main() { println(go(N, 0) < 1000) }\n",
        "True\n",
    ),
    // The same, of a loop that ends in a call of a narrower function.
    (
        "fn go(n Int, a Int, b Int, acc Int) Int {\n\
         \tif n == 0 { done(acc) } else {\n\
         \t\tx = n * 9223372036854775807\n\
         \t\ty = x + a\n\
         \t\tif x > y { go(n - 1, b, a, acc) } else { go(n - 1, a, b, acc + 1) }\n\t}\n}\n\
         fn done(acc Int) Int { if acc > 0 { 1 } else { 0 } }\n\
         pub fn main() { println(go(N, 1, 2, 0)) }\n",
        "1\n",
    ),
    // Two functions that go round, each of which leaves big Ints in a loop of
    // its own and in as many registers as one instruction gives up.
    (
        "fn go(n Int, k Int, acc Int) Int {\n\
         \tif n == 0 { acc } else {\n\
         \t\tif k == 0 { back(n - 1, acc) } else {\n\
         \t\t\tu = n * 9223372036854775807\n\
         \t\t\tv = u + k\n\
         \t\t\tw = v + n\n\
         \t\t\tx = w * 3\n\
         \t\t\tif u < v + w + x { go(n, k - 1, acc + 1) } else { go(n, k - 2, acc) }\n\t\t}\n\t}\n}\n\
         fn back(n Int, acc Int) Int {\n\
         \tu = n * 9223372036854775807\n\
         \tv = u + acc\n\
         \tw = v * 5\n\
         \tif u + v < w { go(n, 3, acc) } else { go(n, 2, acc) }\n}\n\
         pub fn main() { println(go(N / 4, 3, 0) > 0) }\n",
        "True\n",
    ),
    // Every kind of move, of values made each turn.
    (
        "fn go(n Int, a String, b String, c Array(Int), d Array(Int)) Int {\n\
         \tif n == 0 { string::length(a) + array::length(c) } else { go(n - 1, b, \"${n % 10}\", d, [n]) }\n}\n\
         pub fn main() { println(go(N, \"x\", \"y\", [], [])) }\n",
        "2\n",
    ),
    (
        "fn go(n Int, a String, b String, c String, d String, e String) String {\n\
         \tif n == 0 { \"${a}${a}\" } else { go(n - 1, b, c, d, e, \"${n % 10}\") }\n}\n\
         pub fn main() { println(string::length(go(N, \"a\", \"b\", \"c\", \"d\", \"e\"))) }\n",
        "2\n",
    ),
    (
        "fn go(n Int, a String, b String) String {\n\
         \tif n == 0 { a } else { if n % 3 == 0 { go(n - 1, b, a) } else { go(n - 1, \"${n % 10}\", a) } }\n}\n\
         pub fn main() { println(string::length(go(N, \"a\", \"b\"))) }\n",
        "1\n",
    ),
    // A value to several parameters.
    (
        "fn go(n Int, a String, b String, c String) Int {\n\
         \tif n == 0 { string::length(\"${a}${b}\") } else { go(n - 1, c, c, \"${n % 10}\") }\n}\n\
         pub fn main() { println(go(N, \"a\", \"b\", \"c\")) }\n",
        "2\n",
    ),
    // Two functions and three, of other widths.
    (
        "fn a(n Int, s String) Int { if n == 0 { string::length(s) } else { b(n - 1, s, \"${n % 10}\") } }\n\
         fn b(n Int, s String, t String) Int {\n\
         \tif n == 0 { string::length(s) } else { c(n - 1, t, s, [n, n], \"${s}\") }\n}\n\
         fn c(n Int, s String, t String, xs Array(Int), u String) Int {\n\
         \tif n == 0 { array::length(xs) + string::length(\"${s}${t}${u}\") } else { a(n - 1, s) }\n}\n\
         pub fn main() { println(a(N, \"x\") > 0) }\n",
        "True\n",
    ),
    // A closure's to itself, and one through a value that keeps its closure and
    // one that does not.
    (
        "pub fn main() {\n\
         \tkept = \"${N}\"\n\
         \tgo = fn(n, s) { if n == 0 { string::length(\"${s}${kept}\") > 0 } else { go(n - 1, \"${n % 10}\") } }\n\
         \tprintln(go(N, \"\"))\n}\n",
        "True\n",
    ),
    (
        "fn go(f fn(fn(Int) Int, Int) Int, n Int) Int { f(fn(x) x + n, n - 1) }\n\
         pub fn main() {\n\
         \tkept = [1]\n\
         \tkeeper = fn(g, n) { if n <= 0 { g(1) + array::length(kept) } else { go(keeper, n) } }\n\
         \tprintln(go(keeper, N))\n\
         \tprintln(go(plain, N))\n}\n\
         fn plain(g fn(Int) Int, n Int) Int { if n <= 0 { g(1) } else { go(plain, n) } }\n",
        "3\n2\n",
    ),
    (
        "fn wide(f fn(Int, Int, Int, Int, Int, Int, String) Int, n Int, s String) Int {\n\
         \tif n == 0 { string::length(s) } else { f(n - 1, 1, 2, 3, 4, 5, \"${n % 10}\") }\n}\n\
         fn back(n Int, _a Int, _b Int, _c Int, _d Int, _e Int, s String) Int { wide(back, n, s) }\n\
         pub fn main() { println(wide(back, N, \"x\")) }\n",
        "1\n",
    ),
    // What a match took apart.
    (
        "type L {\n\tCons(h String, t L)\n\tEnd\n}\n\
         fn go(n Int, l L, acc L) Int {\n\
         \tmatch l {\n\
         \t\tCons(h, t) -> go(n, t, Cons(h, acc))\n\
         \t\tEnd -> if n == 0 { 1 } else { go(n - 1, acc, End) }\n\t}\n}\n\
         pub fn main() { println(go(N / 4, Cons(\"a\", Cons(\"b\", End)), End)) }\n",
        "1\n",
    ),
];

/// A loop of any kind of tail call takes one frame and no more heap for more
/// turns.
#[test]
fn a_loop_of_any_kind_takes_no_more_for_more_turns() {
    for (body, want) in LOOPS {
        let room = |turns: usize| {
            let code = loaded(&deep_source(body, turns), Audit::AtEnd);
            let (ended, len, out) = on_a_stack_of(code, MAX_STACK);
            assert_eq!((ended, out.as_str()), (Ok(()), *want), "{body}");
            let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
            let mut m = Machine::new(code, &mut host);
            m.run().expect("it runs to its end");
            (len, m.rest.heap.words_carved())
        };
        // Both are a whole number of the turns that three functions take by turns.
        assert_eq!(room(3_000), room(60_000), "{body}");
    }
}

/// The same loops with every count checked before each instruction.
#[test]
fn a_loop_of_any_kind_is_right_at_every_instruction() {
    for (body, want) in LOOPS {
        let code = loaded(&deep_source(body, 24), Audit::EachInstruction);
        let (ended, _, out) = on_a_stack_of(code, MAX_STACK);
        assert_eq!((ended, out.as_str()), (Ok(()), *want), "{body}");
    }
}

/// A function that does `first` in its first run and `second` in its second,
/// which is told apart by the global it finds set.
fn runs_twice(reads: ReadsClosure, first: &[Ins<Reg>], second: &[Ins<Reg>]) -> &'static Checked {
    let until = u32::try_from(second.len()).expect("a short function");
    let told_apart = [
        Ins::GetGlobal {
            dst: Dst(r(1)),
            slot: GlobalSlot(0),
        },
        Ins::JumpUnlessInt {
            src: Src(r(1)).into(),
            n: IntCase::new(1),
            to: pc(2 + until),
        },
    ];
    let set = [
        int(1, 1),
        Ins::SetGlobal {
            slot: GlobalSlot(0),
            src: Arg::shared(r(1)),
        },
    ];
    let body = [&told_apart[..], second, &set, first].concat();
    function_that(reads, 1, 5, body)
}

/// The calls of the value in `r0`, each of which passes it to itself and leaves
/// its result in `r2`, when it is one that comes back.
fn calls_of_a_value() -> [Ins<Reg>; 6] {
    let (dst, callee, own) = (Dst(r(2)), Arg::shared(r(0)), Room(7));
    let (args, few, list) = (
        Args::new(&shared(&[r(0)])).expect("one"),
        Args::new(&shared(&[r(0)])).expect("one"),
        crate::code::ArgList(2),
    );
    [
        Ins::CallValueFew {
            back: Back::new(own, dst),
            callee,
            args: few,
        },
        Ins::TailCallValueFew {
            callee,
            args: few,
            gone: Default::default(),
        },
        Ins::CallValue {
            dst,
            callee,
            own,
            args,
        },
        Ins::CallValueWide {
            dst,
            callee,
            own,
            args: list,
        },
        Ins::TailCallValue {
            callee,
            args,
            gone: Default::default(),
        },
        Ins::TailCallValueWide {
            callee,
            args: list,
            gone: Default::default(),
        },
    ]
}

/// The return of a function that reads `reads` of its closure.
fn back(reads: ReadsClosure, src: u8) -> Ins<Reg> {
    let src = Taken(r(src));
    if reads.keeps() {
        Ins::RetClosure {
            src,
            gone: Default::default(),
        }
    } else {
        Ins::Ret { src }
    }
}

/// Run `code`'s function on a new machine, with what `given` makes in its heap.
fn on_a_new_machine(
    code: &'static Checked,
    given: impl FnOnce(&mut Heap) -> Value,
    check: impl FnOnce(&mut Machine<'_, '_>, Value, Result<Value, Stop>),
) {
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(code, &mut host);
    let given = given(&mut m.rest.heap);
    let got = m.calls(&code.toplevels[0], &[given]);
    check(&mut m, given, got);
}

/// A closure of the function these tests run, over `captures`.
fn closure_over(heap: &mut Heap, captures: &[Value]) -> Value {
    Value::cell(heap.closure(FuncIdx(0), captures).expect("room"))
}

/// A call of a closure whose function reads none of it passes no closure on, so
/// the frame has none to give up, and is the plain function where it names itself. One
/// whose function keeps it holds a reference to it for as long as the frame
/// runs, and is that closure.
#[test]
fn a_frame_holds_its_closure_when_its_function_keeps_it() {
    let all = [ReadsClosure::Nothing, ReadsClosure::Captures];
    for reads in all {
        for call in calls_of_a_value() {
            let dst = Dst(r(3));
            let itself = match reads {
                ReadsClosure::Captures => Ins::GetSelf { dst },
                ReadsClosure::Nothing => Ins::Const {
                    dst,
                    value: Value::func(FuncIdx(0)),
                },
            };
            let second = [Ins::Audit, itself, Ins::Audit, back(reads, 3)];
            let first = [call, Ins::Audit, back(reads, 2)];
            let code = runs_twice(reads, &first, &second);
            let closure = |heap: &mut Heap| closure_over(heap, &[Value::NIL]);
            on_a_new_machine(code, closure, |m, closure, got| {
                let v = got.expect("it returns");
                let want = if reads.keeps() {
                    closure
                } else {
                    Value::func(FuncIdx(0))
                };
                assert_eq!(v.bits(), want.bits(), "{call:?} {reads:?}");
                assert!(ended_on(&m.stack));
                assert_eq!(m.rest.release(v), Ok(()));
                assert_eq!(m.rest.heap.live(), 0, "{call:?} {reads:?}");
            });
        }
    }
}

/// A call that takes the value it calls leaves nothing in the register. What the frame keeps
/// is the closure with that reference, and one that keeps nothing has given it up.
#[test]
fn a_call_takes_the_value_that_it_calls() {
    for reads in [ReadsClosure::Nothing, ReadsClosure::Captures] {
        for moved in [true, false] {
            let code = runs_twice(reads, &[back(reads, 2)], &[back(reads, 2)]);
            let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
            let mut m = Machine::new(code, &mut host);
            m.grow(0).expect("room");
            let closure = closure_over(&mut m.rest.heap, &[Value::NIL]);
            let mut win = window(&mut m.stack, 0).expect("a window");
            win.run_as(closure);
            let callee = Arg {
                reg: CLOSURE,
                moved,
            };
            let (_, runs_as) = m.rest.callee(win.lend(), callee, 1).expect("it is called");
            let left = !moved;
            if POISONS {
                assert_eq!(held_cell(win.get(CLOSURE)).is_some(), left, "{reads:?}");
            }
            let kept = runs_as.as_cell().is_some();
            assert_eq!(kept, reads.keeps(), "{moved}");
            let holders = usize::from(left) + usize::from(kept);
            assert_eq!(m.rest.heap.live(), holders.min(1), "{reads:?} {moved}");
            for v in [left, kept].into_iter().filter(|held| *held) {
                assert!(v && m.rest.release(closure).is_ok());
            }
            assert_eq!(m.rest.heap.live(), 0, "{reads:?} {moved}");
        }
    }
}

/// A read of a capture that the closure does not have stops the run and names
/// the function, and so does one in a function that runs as no closure. Every
/// count is right then.
#[test]
fn a_read_of_a_capture_that_is_not_there_stops() {
    let reads = ReadsClosure::Captures;
    for (closure, index, there) in [
        (true, 0, true),
        (true, 1, false),
        (true, u32::MAX, false),
        (false, 0, false),
        (false, 1, false),
    ] {
        let make = |heap: &mut Heap| match closure {
            true => closure_over(heap, &[Value::bool(true)]),
            false => Value::func(FuncIdx(0)),
        };
        for call in calls_of_a_value() {
            let read = Ins::GetCapture {
                dst: Dst(r(3)),
                at: CaptureAt::new(index),
            };
            let code = runs_twice(reads, &[call, back(reads, 2)], &[read, back(reads, 3)]);
            on_a_new_machine(code, make, |m, _, got| {
                let want = if there {
                    Ok(Value::bool(true).bits())
                } else {
                    let func = "test.function".to_string();
                    Err(Stop::broken(Broken::NoCapture { func, index }))
                };
                assert_eq!(got.map(|v| v.bits()), want, "{call:?} {index}");
                assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()));
            });
        }
    }
}

/// An instruction that makes a cell, and what it is.
struct Maker {
    ins: Ins<Reg>,
    /// The list it names, if it names one.
    lists: Lists<Reg>,
    kind: Kind,
    /// What it hands to the cell, in order.
    given: Vec<Arg<Reg>>,
}

impl Maker {
    /// A function that does the instruction and then stops, so that what it
    /// left in its registers can be looked at.
    fn code(&self) -> &'static Checked {
        let stop = Ins::Bad { why: WhyId(0) };
        let (reads, values) = (ReadsClosure::Nothing, 254);
        let body = vec![self.ins, stop];
        let lists = Lists {
            regs: self.lists.regs.clone(),
            args: self.lists.args.clone(),
            dsts: Vec::new(),
            sets: self.lists.sets.clone(),
            ..Lists::default()
        };
        function_of(reads, 0, values, body, lists, as_wide_as_you_like().0)
    }

    /// How many words its cell has after its header: what it is given, a closure's
    /// function, and a short array's other slots and its window.
    fn holds(&self) -> usize {
        let n = self.given.len();
        if self.kind == Kind::ArrayFlat {
            return n.next_power_of_two().max(4) + 1;
        }
        n + usize::from(self.kind == Kind::Closure)
    }

    /// The registers of its operands.
    fn regs(&self) -> Vec<Reg> {
        self.given.iter().map(|a| a.reg).collect()
    }

    /// Whether the loader would have it write `dst`: no operand is there, or one that it takes.
    fn may_be(&self, dst: Reg) -> bool {
        let mut there = self.given.iter().filter(|a| a.reg == dst).peekable();
        there.peek().is_none() || there.any(|a| a.moved)
    }
}

/// A program's constructors, where the one of each number of fields is at that
/// place, and its variant is its place.
fn as_wide_as_you_like() -> (Ctors, Vec<Ctor>) {
    let mut numbering = Numbering::default();
    let ctors = (0..=400).map(|n| {
        let variant = VariantRef {
            variant_idx: u16::try_from(n).expect("a few"),
            ..SOME_VARIANT
        };
        numbering.add(variant, n).expect("few constructors")
    });
    let ctors = ctors.collect();
    (numbering.finish(), ctors)
}

/// Every instruction that makes a cell out of `regs`, writing `dst`. Of the
/// operands that name one register only the last may take it, as the loader has
/// it.
fn makers(dst: Reg, regs: &[Reg]) -> Vec<Maker> {
    let n = regs.len();
    let dst = Dst(dst);
    let func = FuncIdx(0);
    let mut made = Vec::new();
    let mut add = |ins: Ins<Reg>, kind, given: &[Arg<Reg>]| {
        let args = vec![given.into()];
        let regs = vec![given.iter().map(|a| a.reg).collect()];
        made.push(Maker {
            ins,
            lists: Lists {
                regs,
                args,
                dsts: Vec::new(),
                sets: Vec::new(),
                ..Lists::default()
            },
            kind,
            given: given.to_vec(),
        });
    };
    if n == 0 {
        let elements = Args::new(&[]).expect("room for none");
        add(Ins::Tuple { dst, elements }, Kind::Tuple, &[]);
        let elements = crate::code::ArgList(0);
        add(Ins::TupleWide { dst, elements }, Kind::Tuple, &[]);
        return made;
    }
    // Each with every operand taken that may be, none, and each in turn with the
    // ones around it the other way.
    let ctor = as_wide_as_you_like().1[n];
    let last = |i: usize| regs.iter().rposition(|r| *r == regs[i]) == Some(i);
    let taking = [
        |_: usize| true,
        |_: usize| false,
        |i: usize| i.is_multiple_of(2),
        |i: usize| !i.is_multiple_of(2),
    ];
    for takes in taking {
        let given: Vec<_> = (0..n)
            .map(|i| Arg {
                reg: regs[i],
                moved: takes(i) && last(i),
            })
            .collect();
        let fields = crate::code::ArgList(0);
        add(Ins::CtorWide { dst, ctor, fields }, Kind::Ctor, &given);
        let elements = crate::code::ArgList(0);
        add(Ins::TupleWide { dst, elements }, Kind::Tuple, &given);
        let captures = crate::code::ArgList(0);
        let closure = Ins::ClosureWide {
            dst,
            func,
            captures,
        };
        add(closure, Kind::Closure, &given);
        let few = Args::new(&given).map(|fields| Ins::Ctor { ctor, dst, fields });
        let tuple = Args::new(&given).map(|elements| Ins::Tuple { dst, elements });
        let closure = Args::new(&given).map(|captures| Ins::Closure {
            func,
            dst,
            captures,
        });
        let elements = crate::code::ArgList(0);
        let array = Args::new(&given).map(|elements| Ins::Array { dst, elements });
        if n <= flat::MOST {
            add(Ins::ArrayWide { dst, elements }, Kind::ArrayFlat, &given);
        }
        for (ins, kind) in [
            (few, Kind::Ctor),
            (tuple, Kind::Tuple),
            (closure, Kind::Closure),
            (array, Kind::ArrayFlat),
        ] {
            if let Some(ins) = ins {
                add(ins, kind, &given);
            }
        }
        // The form that takes each, where each may be taken.
        macro_rules! form {
            ($ctor:expr; $($name:ident)*) => {
                $(if let Ok(fields) = regs.try_into() && given.iter().all(|a| a.moved) {
                    let (ctor, fields) = ($ctor, <[Reg; _]>::map(fields, Taken));
                    add(Ins::$name { dst, ctor, fields }, Kind::Ctor, &given);
                })*
            };
        }
        let ready = ReadyCtor::new(ctor, regs.len());
        form!(ready; Ctor1 Ctor2 Ctor3 Ctor4 Ctor5 Ctor6);
        form!(ctor; Ctor7 Ctor8);
        macro_rules! tuple {
            ($($name:ident)*) => {
                $(if let Ok(elements) = regs.try_into() && given.iter().all(|a| a.moved) {
                    let elements = <[Reg; _]>::map(elements, Taken);
                    add(Ins::$name { dst, elements }, Kind::Tuple, &given);
                })*
            };
        }
        tuple!(Tuple2 Tuple3);
    }
    made
}

/// The operands a test of `n` of them uses: each in a register of its own, as
/// far as there are registers, one register for all of them, and two that come
/// by turns.
fn operand_registers(n: usize) -> Vec<Vec<Reg>> {
    let mut all = vec![(0..n).map(|i| r((i % 240) as u8)).collect::<Vec<_>>()];
    if n > 1 {
        all.push(vec![r(0); n]);
        all.push((0..n).map(|i| r(u8::from(i % 2 == 1))).collect());
    }
    all
}

/// Give registers `regs` a value each, every other one a new cell and the rest
/// numbers. Gives what each register of the frame then holds, where the others hold what
/// nothing may read.
fn hold(m: &mut Machine<'_, '_>, regs: &[Reg], cells: bool) -> Vec<Value> {
    let heap = &mut m.rest.heap;
    let mut registers = vec![Value::POISON; WINDOW];
    for (i, reg) in (0..).zip(regs) {
        let held = &mut registers[usize::from(reg.0)];
        if held.bits() == Value::POISON.bits() {
            *held = if cells && i % 2 == 0 {
                Value::cell(heap.owner(12, i))
            } else {
                Value::int(1000 + i64::from(reg.0)).expect("small")
            };
        }
    }
    registers
}

/// Run `code` from its start with `registers`, until it stops, and give what
/// it stopped with.
fn run_with(m: &mut Machine<'_, '_>, code: &'static Checked, registers: &[Value]) -> Stop {
    m.rest.runs(code);
    let at = started(m, Link::new(0, Back::new(Room(0), Dst(RESULT))));
    let held = usize::from(FIRST.0)..WINDOW;
    m.stack[held.clone()].copy_from_slice(&registers[held]);
    let stop = match m.go_on(at) {
        Ok(v) => panic!("it returned {v:?}"),
        Err(stopped) => stopped.stop,
    };
    // Where the instruction in front did all it does, and did not jump.
    if stop == Stop::broken(Broken::NoArm)
        && let Some(end) = code.ins.iter().skip(at.pc).position(stops)
    {
        let pc = at.pc + end - 1;
        forget_taken(&mut m.stack, At { pc, ..at }, code, true);
    }
    stop
}

fn stops(ins: &Ins<Reg>) -> bool {
    matches!(ins, Ins::Bad { .. })
}

/// [`forget_taken`], for the one instruction of `code`, which stopped when it had done all else.
fn forget_all_but_its_end(m: &mut Machine<'_, '_>, code: &Code) {
    let at = At {
        pc: START as usize,
        base: 0,
    };
    forget_taken(&mut m.stack, at, code, true);
}

/// The same of each of `regs`, which an instruction that stopped had taken from.
fn forget(m: &mut Machine<'_, '_>, regs: &[Reg]) {
    for r in regs {
        let slot = &mut m.stack[usize::from(r.0)];
        if !POISONS && slot.as_cell().is_some() {
            *slot = Value::POISON;
        }
    }
}

/// Have the registers that the instruction at `at` took from, or gave up, hold what a debug build
/// has there already, so that a test can tell them from those that hold something. It has written
/// what it writes when it `wrote`.
fn forget_taken(stack: &mut [Value], at: At, code: &Code, wrote: bool) {
    if POISONS {
        return;
    }
    let (mut taken, mut written) = (RegSet::default(), RegSet::default());
    code.ins[at.pc].operands(&code.lists, &mut |r, role| {
        if role.gives_away() {
            taken.add(r);
        } else if role.writes() && wrote {
            written.add(r);
        }
    });
    let mut taken = taken.without(&written);
    let mut win = window(stack, at.base).expect("a window");
    while let Some(r) = taken.take_highest() {
        if win.get(r).as_cell().is_some() {
            win.set(r, Value::POISON);
        }
    }
}

/// What a run of `maker` is to leave in the registers but `dst`, which held
/// `registers`: those that a cell was taken from hold what nothing may read.
fn left_in(maker: &Maker, registers: &[Value]) -> Vec<u64> {
    let mut left: Vec<u64> = registers.iter().map(|v| v.bits()).collect();
    let taken = maker.given.iter().filter(|a| a.moved).map(|a| a.reg);
    for reg in taken {
        let reg = usize::from(reg.0);
        if registers[reg].as_cell().is_some() {
            left[reg] = Value::POISON.bits();
        }
    }
    left
}

/// Run `maker` with its operands, some of them cells if `cells`, on a heap that
/// already holds `beside` more and has a freed cell of the size it needs if
/// `freed`, and check everything it did.
fn makes(
    m: &mut Machine<'_, '_>,
    code: &'static Checked,
    maker: &Maker,
    dst: Reg,
    at: (bool, usize),
) {
    let (cells, beside) = at;
    for freed in [false, true] {
        let what = format!("{:?} {cells} {freed} {beside}", maker.ins);
        m.rest.heap = Heap::new(code.ctors.clone(), code.frozen.clone());
        m.rest.globals = (0..beside)
            .map(|_| Value::cell(m.rest.heap.tuple(&[]).expect("room")))
            .collect();
        let registers = hold(m, &maker.regs(), cells);
        let space = freed.then(|| a_freed_cell(&mut m.rest.heap, maker.holds()));
        let made = m.rest.heap.made();
        let stop = run_with(m, code, &registers);
        assert_eq!(stop, Stop::broken(Broken::NoArm), "{what}");
        assert_eq!(m.rest.heap.made(), made + 1, "{what}");
        let cell = is_made(m, maker, dst, &registers, &what);
        if let Some(space) = space {
            assert_eq!(cell.place(), space.place(), "{what}");
        }
        all_given_up(m);
    }
}

/// A cell of `size` values that has been freed.
fn a_freed_cell(heap: &mut Heap, size: usize) -> Cell {
    let cell = heap.tuple(&vec![Value::NIL; size]).expect("room");
    heap.release(cell).expect("a live cell");
    cell
}

/// Check that `maker`, run with `registers`, left in `dst` the cell it says,
/// and what it should in every other register, with every count right. Gives
/// the cell.
fn is_made(m: &Machine<'_, '_>, maker: &Maker, dst: Reg, registers: &[Value], what: &str) -> Cell {
    let heap = &m.rest.heap;
    let regs = maker.regs();
    let cell = m.stack[usize::from(dst.0)].as_cell().expect("a cell");
    assert!(heap.is(cell, maker.kind), "{what}");
    assert_eq!(heap.unique(cell), Ok(true), "{what}");
    let want: Vec<u64> = regs
        .iter()
        .map(|r| registers[usize::from(r.0)].bits())
        .collect();
    let held: Vec<u64> = if maker.kind == Kind::Closure {
        assert_eq!(heap.closure_func(cell), Some(FuncIdx(0)), "{what}");
        heap.captures(cell).map(Value::bits).collect()
    } else if maker.kind == Kind::ArrayFlat {
        let s = array::seq(heap, Value::cell(cell)).expect("an array");
        let elements = array::elements(heap, s).expect("no range");
        elements.into_iter().map(Value::bits).collect()
    } else {
        heap.values(cell).map(Value::bits).collect()
    };
    assert_eq!(held, want, "{what}");
    let is_ctor = (maker.kind == Kind::Ctor).then(|| as_wide_as_you_like().1[regs.len()]);
    assert_eq!(heap.ctor_of(cell), is_ctor, "{what}");
    let left = left_in(maker, registers);
    for (i, (got, want)) in m.stack.iter().zip(&left).enumerate().skip(2) {
        if i != usize::from(dst.0) {
            assert_eq!(got.bits(), *want, "{what}: register {i}");
        }
    }
    assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()), "{what}");
    cell
}

/// Give up everything the registers and the globals hold, which is everything
/// there is.
fn all_given_up(m: &mut Machine<'_, '_>) {
    assert_eq!(emptied(m), Ok(()));
    for v in std::mem::take(&mut m.rest.globals) {
        m.rest.release(v).expect("every count is right");
    }
    assert_eq!(m.rest.heap.live(), 0);
}

/// Every instruction that makes a cell makes the one it says, holding its
/// operands in order, whatever it shares and takes and whichever register it
/// writes: one of its own, or an operand. What it takes leaves its register,
/// what it shares stays, the value its register held is given up, and every
/// count is right. It is the same in the space of a freed cell, at the end of
/// the arena, where the arena has to be made longer, and in a box.
#[test]
fn every_instruction_that_makes_a_cell_makes_it_of_its_operands() {
    let forms = [
        "Ctor1",
        "Ctor2",
        "Ctor3",
        "Ctor4",
        "Ctor5",
        "Ctor6",
        "Ctor7",
        "Ctor8",
        "Ctor",
        "CtorWide",
        "Tuple2",
        "Tuple3",
        "Tuple",
        "TupleWide",
        "Closure",
        "ClosureWide",
        "Array",
        "ArrayWide",
    ];
    let mut ran: Vec<&str> = Vec::new();
    on_a_machine(|m| {
        for n in (0..=9).chain([16, 17, 20, 32, 33, 252, 253, 254, 300]) {
            for regs in operand_registers(n) {
                let ends = [regs.first(), regs.last()];
                let dsts = ends.into_iter().flatten().copied().chain([r(250)]);
                for dst in dsts {
                    for maker in makers(dst, &regs).into_iter().filter(|m| m.may_be(dst)) {
                        ran.push(maker.ins.op().name());
                        let code = maker.code();
                        for cells in [false, true] {
                            makes(m, code, &maker, dst, (cells, 0));
                        }
                        // With more and more beside it, so that the arena is
                        // full somewhere on the way.
                        let more = if n < 4 { 1..9 } else { 0..0 };
                        for beside in more {
                            makes(m, code, &maker, dst, (beside % 2 == 0, beside));
                        }
                    }
                }
            }
        }
    });
    for form in forms {
        assert!(ran.contains(&form), "{form}");
    }
}

/// An instruction that makes a cell on a heap with no room for it stops with a
/// full heap and has done nothing: each register holds what it held, and every
/// count is right. It is the same where the arena is full, where a box is too
/// long, and where a box fits and the stub beside it does not.
#[test]
fn a_cell_with_no_room_leaves_every_operand_as_it_was() {
    on_a_machine(|m| {
        for n in (0..=9).chain([16, 17, 20, 32, 33, 252, 253, 254, 300]) {
            for regs in operand_registers(n) {
                let ends = [regs.first(), regs.last()];
                let dsts = ends.into_iter().flatten().copied().chain([r(250)]);
                for dst in dsts {
                    for maker in makers(dst, &regs).into_iter().filter(|m| m.may_be(dst)) {
                        refuses(m, &maker);
                    }
                }
            }
        }
    });
}

/// Run `maker` on a heap with less room than its cell needs, every amount of it
/// for a short cell, and for a long one the amounts at each end, and check that
/// it changed nothing.
fn refuses(m: &mut Machine<'_, '_>, maker: &Maker) {
    let regs = maker.regs();
    let code = maker.code();
    let needs = words_of(maker.holds());
    m.rest.heap = Heap::default();
    hold(m, &regs, true);
    let held = m.rest.heap.words_used().max(1);
    let ends = |room: &usize| needs < 12 || *room < 4 || *room > needs - 5;
    for room in (0..needs).filter(ends) {
        let what = format!("{:?} in {room}", maker.ins);
        m.rest.heap = Heap::limited(held + room);
        let registers = hold(m, &regs, true);
        let before = (
            m.rest.heap.made(),
            m.rest.heap.live(),
            m.rest.heap.words_used(),
        );
        assert_eq!(run_with(m, code, &registers), Stop::HeapFull, "{what}");
        let heap = &m.rest.heap;
        let after = (heap.made(), heap.live(), heap.words_used());
        assert_eq!(after, before, "{what}");
        is_untouched(m, &registers, &what);
        assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()), "{what}");
        all_given_up(m);
    }
}

/// How many words a cell of `holds` values needs: a long one's, with its stub,
/// are one more.
fn words_of(holds: usize) -> usize {
    let size = holds + 1;
    if size > 254 { size + 1 } else { size.max(2) }
}

/// Check that each register holds what it did.
fn is_untouched(m: &Machine<'_, '_>, registers: &[Value], what: &str) {
    for (i, (got, want)) in m.stack.iter().zip(registers).enumerate().skip(2) {
        assert_eq!(got.bits(), want.bits(), "{what}: register {i}");
    }
}

/// A value whose count is at its end, or past it, is handed to a new cell like
/// any other, wherever it is among the operands. A share of one at its end
/// leaves it never counted, and a take leaves its count alone. With no room for
/// the cell, what was added is given back and nothing else.
#[test]
fn a_cell_is_given_a_value_whose_count_is_at_its_end() {
    on_a_machine(|m| {
        for n in (1..=9).chain([20, 253, 254, 300]) {
            let regs = &operand_registers(n)[0];
            for maker in makers(r(250), regs) {
                let code = maker.code();
                let places = regs
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| n < 10 || *i == 0 || *i == n - 1 || *i == 239);
                for (_, at) in places {
                    let shares = maker.given.iter().filter(|a| a.reg == *at && !a.moved);
                    let shares = i32::try_from(shares.count()).expect("a few");
                    for (held, full) in [
                        (Some(i32::MAX), false),
                        (None, false),
                        (Some(i32::MAX - shares), true),
                        (None, true),
                    ] {
                        let what = format!("{:?} {at:?} {held:?} {full}", maker.ins);
                        let mut room = Heap::default();
                        room.tuple(&[Value::NIL]).expect("room");
                        m.rest.heap = if full {
                            Heap::limited(room.words_used())
                        } else {
                            Heap::new(code.ctors.clone(), code.frozen.clone())
                        };
                        let cell = m.rest.heap.tuple(&[Value::NIL]).expect("room");
                        let mut registers = vec![Value::NIL; WINDOW];
                        registers[usize::from(at.0)] = Value::cell(cell);
                        m.rest.heap.say_held(cell, held.unwrap_or(i32::MIN));
                        let stop = run_with(m, code, &registers);
                        let heap = &mut m.rest.heap;
                        let holders = if full {
                            assert_eq!(stop, Stop::HeapFull, "{what}");
                            assert_eq!(heap.held_by(cell), held, "{what}");
                            1
                        } else {
                            assert_eq!(stop, Stop::broken(Broken::NoArm), "{what}");
                            let after = held.filter(|_| shares == 0);
                            assert_eq!(heap.held_by(cell), after, "{what}");
                            // The register's own, which is the cell's if it was
                            // taken, and one for each share.
                            1 + shares
                        };
                        heap.say_held(cell, holders);
                        assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()), "{what}");
                        all_given_up(m);
                    }
                }
            }
        }
    });
}

/// A freed cell among the values that are shared stops the instruction that
/// was to make a cell of them, wherever it is among them. Nothing is made, and
/// nothing is written or taken.
#[test]
fn a_freed_value_among_the_operands_stops_the_instruction() {
    on_a_machine(|m| {
        for n in (1..=9).chain([20, 253, 300]) {
            let regs = &operand_registers(n)[0];
            for maker in makers(r(250), regs) {
                let code = maker.code();
                let shared = maker.given.iter().filter(|a| !a.moved).map(|a| a.reg);
                let mut dead: Vec<Reg> = shared.collect();
                if n > 9 {
                    let ends = [dead.first(), dead.last()];
                    dead = ends.into_iter().flatten().copied().collect();
                }
                for dead in dead {
                    let what = format!("{:?} of {dead:?}", maker.ins);
                    m.rest.heap = Heap::new(code.ctors.clone(), code.frozen.clone());
                    let mut registers = vec![Value::NIL; WINDOW];
                    for reg in regs {
                        registers[usize::from(reg.0)] = Value::int(5).expect("small");
                    }
                    let cell = a_freed_cell(&mut m.rest.heap, 1);
                    let before = (m.rest.heap.made(), m.rest.heap.live());
                    registers[usize::from(dead.0)] = Value::cell(cell);
                    let stop = run_with(m, code, &registers);
                    assert_eq!(stop, Stop::broken(Broken::DeadCell), "{what}");
                    let after = (m.rest.heap.made(), m.rest.heap.live());
                    assert_eq!(after, before, "{what}");
                    is_untouched(m, &registers, &what);
                }
            }
        }
    });
}

/// An instruction that takes a cell apart.
struct Opener {
    ins: Ins<Reg>,
    /// Where each field goes, when it goes anywhere.
    dsts: Vec<Option<Reg>>,
    code: &'static Checked,
}

/// Where the tests of these instructions put the cell.
const OPENED: Reg = Reg(FIRST.0 + 250);

/// Every instruction that takes a cell in [`OPENED`] apart, each field to its
/// place in `dsts`. Each is in a function that then stops.
fn openers(dsts: &[Option<Reg>]) -> Vec<Opener> {
    let ctor = as_wide_as_you_like().1[dsts.len()];
    let src = Taken(OPENED);
    let fields: Vec<MaybeDst<Reg>> = dsts.iter().copied().map(MaybeDst::new).collect();
    let mut made = Vec::new();
    let mut add = |ins: Ins<Reg>| {
        let lists = Lists {
            regs: Vec::new(),
            args: Vec::new(),
            dsts: vec![fields.clone().into()],
            sets: Vec::new(),
            ..Lists::default()
        };
        let body = vec![ins, Ins::Bad { why: WhyId(0) }];
        let ctors = as_wide_as_you_like().0;
        made.push(Opener {
            ins,
            dsts: dsts.to_vec(),
            code: function_of(ReadsClosure::Nothing, 0, 254, body, lists, ctors),
        });
    };
    let dsts = crate::code::DstList(0);
    let layout = Layout::new(ctor, fields.len());
    let like = layout;
    add(Ins::OpenWide { dsts, src, like });
    let all: Option<Vec<Dst<Reg>>> = fields.iter().map(|dst| dst.dst().copied()).collect();
    let all = all.unwrap_or_default();
    macro_rules! form {
        ($dsts:expr, $like:expr; $($name:ident)*) => {
            $(if let Some(dsts) = $dsts {
                let like = $like;
                add(Ins::$name { dsts, src, like });
            })*
        };
    }
    let alone = layout.unshared();
    form!(all[..].try_into().ok(), alone; Open1 Open2 Open3 Open4 Open5 Open6);
    form!(all[..].try_into().ok(), layout; Open7 Open8);
    form!(Fields::new(&fields), alone; OpenSome2 OpenSome3 OpenSome4 OpenSome5 OpenSome6);
    form!(Fields::new(&fields), layout; OpenSome7 OpenSome8);
    made
}

/// Where the `n` fields of a cell go, for a test: each to a register of its own,
/// as far as there are registers, with the cell's own register first, last or
/// not among them, all to one register, to two by turns, and with some of them
/// going nowhere.
/// `n` fields in as many registers, as far as there are any.
fn in_registers(n: usize) -> Vec<Option<Reg>> {
    let reg = |i: usize| u8::try_from(i).ok().filter(|i| *i < 240).map(r);
    (0..n).map(reg).collect()
}

fn field_registers(n: usize) -> Vec<Vec<Option<Reg>>> {
    let apart = in_registers(n);
    let with = |i: usize, dst: Option<Reg>| {
        let mut dsts = apart.clone();
        dsts[i] = dst;
        dsts
    };
    let only = |keep: &dyn Fn(usize) -> bool| -> Vec<_> {
        let each = apart.iter().enumerate();
        each.map(|(i, dst)| dst.filter(|_| keep(i))).collect()
    };
    let mut all = vec![
        with(0, Some(OPENED)),
        with(n - 1, Some(OPENED)),
        vec![Some(r(0)); n],
        vec![Some(OPENED); n],
        (0..n).map(|i| Some(r(u8::from(i % 2 == 1)))).collect(),
        with(0, None),
        with(n - 1, None),
        only(&|i| i % 2 == 0),
        only(&|i| i % 2 == 1),
        only(&|i| i == n / 2),
        only(&|_| false),
    ];
    let mut both = with(0, None);
    both[n - 1] = Some(OPENED);
    all.push(both);
    all.push(apart);
    // No instruction writes a register twice.
    all.retain(|dsts| {
        let mut regs: Vec<u8> = dsts.iter().flatten().map(|dst| dst.0).collect();
        let len = regs.len();
        regs.sort_unstable();
        regs.dedup();
        regs.len() == len
    });
    all
}

/// Who else holds a cell that is taken apart.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Else {
    Nothing,
    /// A global.
    Global,
    /// Nothing, but there is a stale word of it in the register that the first field with one
    /// goes to, or the last.
    FirstDst,
    LastDst,
    /// So many that it is never counted again.
    Everyone,
    /// One fewer than that.
    Almost,
}

/// A frame with a constructor in [`OPENED`] whose fields are cells and numbers by
/// turns, every other cell held by a global too. Every register a field goes to
/// holds what nothing may read. `beside` is who else holds the constructor. Gives
/// the cell, its fields and what each register of the frame holds.
fn to_open(
    m: &mut Machine<'_, '_>,
    opener: &Opener,
    beside: Else,
) -> (Cell, Vec<Value>, Vec<Value>) {
    let n = opener.dsts.len();
    m.rest.heap = Heap::new(opener.code.ctors.clone(), opener.code.frozen.clone());
    m.rest.globals = Vec::new();
    let heap = &mut m.rest.heap;
    let mut fields = Vec::new();
    for i in 0..n {
        fields.push(if i % 3 == 2 {
            Value::int(5000 + i as i64).expect("small")
        } else {
            let field = Value::cell(heap.owner(12, i as u64));
            if i % 3 == 1 {
                m.rest.globals.push(heap.own(field).expect("a live cell"));
            }
            field
        });
    }
    let ctor = as_wide_as_you_like().1[n];
    let cell = heap.ctor(ctor, &fields).expect("room");
    let mut registers = vec![Value::POISON; WINDOW];
    let held = Value::cell(cell);
    match beside {
        Else::Nothing => {}
        Else::Global => m.rest.globals.push(heap.own(held).expect("a live cell")),
        Else::FirstDst | Else::LastDst => {
            let mut dsts = opener.dsts.iter().flatten().filter(|dst| **dst != OPENED);
            let dst = match beside {
                Else::FirstDst => dsts.next(),
                _ => dsts.next_back(),
            };
            if let Some(dst) = dst {
                registers[usize::from(dst.0)] = held;
            }
        }
        Else::Everyone => heap.say_held(cell, i32::MIN),
        Else::Almost => heap.say_held(cell, i32::MAX),
    }
    registers[usize::from(OPENED.0)] = held;
    (cell, fields, registers)
}

/// What taking the cell apart is to leave in the registers: each field in its
/// own, and nothing to read in the cell's.
fn opened(opener: &Opener, fields: &[Value], registers: &[Value]) -> Vec<u64> {
    let mut left: Vec<u64> = registers.iter().map(|v| v.bits()).collect();
    left[usize::from(OPENED.0)] = Value::POISON.bits();
    for (dst, v) in opener.dsts.iter().zip(fields) {
        if let Some(dst) = dst {
            left[usize::from(dst.0)] = v.bits();
        }
    }
    left
}

fn holds(m: &Machine<'_, '_>, want: &[u64], what: &str) {
    for (i, (got, want)) in m.stack.iter().zip(want).enumerate().skip(2) {
        assert_eq!(got.bits(), *want, "{what}: register {i}");
    }
}

/// Run `check` with every instruction that takes a cell apart, over fields that
/// go to every mix of registers.
fn each_opener(widths: impl Iterator<Item = usize>, mut check: impl FnMut(&Opener)) {
    for n in widths {
        for dsts in field_registers(n) {
            openers(&dsts).iter().for_each(&mut check);
        }
    }
}

/// Every instruction that takes a cell apart puts each field in its register and
/// takes from the cell's, whichever registers those are. What a register held is
/// not looked at, and the cell's one reference is given up. A cell that had no other is
/// freed, and a field that goes nowhere goes with it. Any other keeps its fields
/// and each register has a reference of its own. The space of one that was freed
/// is the next cell's of its size.
#[test]
fn every_instruction_that_takes_a_cell_apart_gives_each_field_its_register() {
    let mut ran: Vec<&str> = Vec::new();
    let alone = [Else::Nothing];
    let held = [
        Else::Global,
        Else::FirstDst,
        Else::LastDst,
        Else::Everyone,
        Else::Almost,
    ];
    on_a_machine(|m| {
        each_opener((1..=9).chain([20, 252, 253, 254, 300]), |opener| {
            ran.push(opener.ins.op().name());
            for (beside, freed) in alone
                .iter()
                .flat_map(|b| [(*b, false), (*b, true)])
                .chain(held.iter().map(|b| (*b, false)))
            {
                let what = format!("{:?} {:?} {beside:?} {freed}", opener.ins, opener.dsts);
                let (cell, fields, registers) = to_open(m, opener, beside);
                if freed {
                    a_freed_cell(&mut m.rest.heap, fields.len());
                }
                let before = m.rest.heap.held_by(cell);
                let made = m.rest.heap.made();
                let stop = run_with(m, opener.code, &registers);
                assert_eq!(stop, Stop::broken(Broken::NoArm), "{what}");
                assert_eq!(m.rest.heap.made(), made, "{what}");
                holds(m, &opened(opener, &fields, &registers), &what);
                let in_dst = matches!(beside, Else::FirstDst | Else::LastDst);
                let gone = beside == Else::Nothing || in_dst;
                if gone {
                    assert_eq!(m.rest.heap.held_by(cell), Some(0), "{what}");
                } else {
                    let now = m.rest.heap.held_by(cell);
                    assert_eq!(now, before.map(|n| n - 1), "{what}");
                    let still: Vec<_> = m.rest.heap.values(cell).map(Value::bits).collect();
                    let want: Vec<_> = fields.iter().map(|v| v.bits()).collect();
                    assert_eq!(still, want, "{what}");
                    // It has the holders a test gives it, for the rest of it.
                    if beside != Else::Global {
                        m.rest.heap.say_held(cell, 1);
                        m.rest.globals.push(Value::cell(cell));
                    }
                }
                assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()), "{what}");
                if beside == Else::Nothing {
                    let next = m.rest.heap.tuple(&vec![Value::NIL; fields.len()]);
                    let next = next.expect("room");
                    assert_eq!(next.place(), cell.place(), "{what}");
                    m.rest.release(Value::cell(next)).expect("a live cell");
                }
                all_given_up(m);
            }
        });
    });
    for form in [
        "Open1",
        "Open2",
        "Open3",
        "Open4",
        "Open5",
        "Open6",
        "Open7",
        "Open8",
        "OpenSome2",
        "OpenSome3",
        "OpenSome4",
        "OpenSome5",
        "OpenSome6",
        "OpenSome7",
        "OpenSome8",
        "OpenWide",
    ] {
        assert!(ran.contains(&form), "{form}");
    }
}

/// Only the constructor that the instruction names is taken apart. Any other
/// value, and any other cell, whether something else holds it or not, stops it
/// where it stands, with every register and every count as they were. So does a
/// freed cell.
#[test]
fn only_the_constructor_named_is_taken_apart() {
    on_a_machine(|m| {
        for n in (1..=9).chain([20, 253, 254, 300]) {
            for opener in openers(&field_registers(n)[7]) {
                let (_, _, registers) = to_open(m, &opener, Else::Nothing);
                let at = usize::from(OPENED.0);
                m.rest.release(registers[at]).expect("a live cell");
                let heap = &mut m.rest.heap;
                let ctors = as_wide_as_you_like().1;
                let same = heap.tuple(&vec![Value::NIL; n]).expect("room");
                let other = heap.ctor(ctors[n + 1], &vec![Value::NIL; n]).expect("room");
                let fewer = heap.ctor(ctors[n], &vec![Value::NIL; n - 1]).expect("room");
                let more = heap.ctor(ctors[n], &vec![Value::NIL; n + 1]).expect("room");
                let long = heap.ctor(ctors[n], &[Value::NIL; 350]).expect("room");
                let mut cells = vec![same, other, fewer, more, long];
                cells.extend(a_cell_of_each_kind(heap).into_iter().map(|(cell, _)| cell));
                let plain = [
                    Value::int(3).expect("small"),
                    Value::float(0.5),
                    Value::NIL,
                    Value::bool(true),
                    Value::EMPTY_ARRAY,
                    Value::func(FuncIdx(0)),
                    Value::nullary(SOME_VARIANT),
                ];
                let wrong: Vec<Value> = cells.into_iter().map(Value::cell).collect();
                let wrong = wrong.iter().flat_map(|v| [(*v, 1), (*v, 2)]);
                for (v, holders) in wrong.chain(plain.map(|v| (v, 0))) {
                    let what = format!("{:?} of {v:?} held {holders}", opener.ins);
                    if let Some(cell) = v.as_cell() {
                        m.rest.heap.say_held(cell, holders);
                    }
                    let mut registers = registers.clone();
                    registers[at] = v;
                    let live = m.rest.heap.live();
                    let stop = run_with(m, opener.code, &registers);
                    let want = Stop::broken(Broken::OpenedOther(v.view()));
                    assert_eq!(stop, want, "{what}");
                    is_untouched(m, &registers, &what);
                    assert_eq!(m.rest.heap.live(), live, "{what}");
                    if let Some(cell) = v.as_cell() {
                        assert_eq!(m.rest.heap.held_by(cell), Some(holders), "{what}");
                    }
                }
                let ctor = as_wide_as_you_like().1[n];
                let dying = m.rest.heap.ctor(ctor, &vec![Value::NIL; n]).expect("room");
                let freed = m.rest.heap.ctor(ctor, &vec![Value::NIL; n]).expect("room");
                m.rest.release(Value::cell(freed)).expect("a live cell");
                m.rest.heap.say_held(dying, -7);
                for cell in [dying, freed] {
                    let what = format!("{:?} of {cell:?}", opener.ins);
                    let mut registers = registers.clone();
                    registers[at] = Value::cell(cell);
                    let live = m.rest.heap.live();
                    let stop = run_with(m, opener.code, &registers);
                    assert_eq!(stop, Stop::broken(Broken::DeadCell), "{what}");
                    is_untouched(m, &registers, &what);
                    assert_eq!(m.rest.heap.live(), live, "{what}");
                }
            }
        }
    });
}

/// A freed cell among the fields of a cell that something else holds stops the
/// instruction, when the field has a register to go to. The cell is in its
/// register still, with the reference it had. An instruction with its registers
/// inside it has changed nothing else either. One with them in a list has written
/// those before, and so has any instruction when the cell is never counted. A
/// field that goes nowhere is not looked at.
#[test]
fn a_freed_field_of_a_held_cell_stops_the_instruction() {
    on_a_machine(|m| {
        each_opener((1..=9).chain([20, 254]), |opener| {
            let n = opener.dsts.len();
            let places = (0..n).filter(|i| n < 10 || *i < 2 || *i > n - 3);
            for (at, beside) in places.flat_map(|at| [(at, Else::Global), (at, Else::Everyone)]) {
                let what = format!("{:?} {:?} {at} {beside:?}", opener.ins, opener.dsts);
                let (cell, mut fields, registers) = to_open(m, opener, beside);
                let holders = m.rest.heap.held_by(cell);
                let dead = a_freed_cell(&mut m.rest.heap, 1);
                let slot = &mut m.rest.heap.data_mut(cell)[at];
                *slot = Value::cell(dead).bits();
                let old = std::mem::replace(&mut fields[at], Value::cell(dead));
                m.rest.release(old).expect("a live cell");
                let stop = run_with(m, opener.code, &registers);
                let left = if opener.dsts[at].is_some() {
                    assert_eq!(stop, Stop::broken(Broken::DeadCell), "{what}");
                    let lost = &mut m.stack[usize::from(OPENED.0)];
                    let lost = held_cell(std::mem::replace(lost, Value::cell(cell)));
                    if let Some(field) = lost.filter(|field| *field != cell) {
                        m.rest.heap.release(field).expect("a live cell");
                    }
                    assert_eq!(m.rest.heap.held_by(cell), holders, "{what}");
                    let in_a_list = matches!(opener.ins, Ins::OpenWide { .. });
                    let written = if in_a_list || holders.is_none() {
                        at
                    } else {
                        0
                    };
                    let before = Opener {
                        dsts: opener.dsts[..written].to_vec(),
                        ..*opener
                    };
                    let mut left = opened(&before, &fields, &registers);
                    left[usize::from(OPENED.0)] = Value::cell(cell).bits();
                    left
                } else {
                    assert_eq!(stop, Stop::broken(Broken::NoArm), "{what}");
                    let now = m.rest.heap.held_by(cell);
                    assert_eq!(now, holders.map(|n| n - 1), "{what}");
                    opened(opener, &fields, &registers)
                };
                holds(m, &left, &what);
                m.rest.heap.data_mut(cell)[at] = Value::NIL.bits();
                if holders.is_none() {
                    counted_again(m, cell);
                }
                assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()), "{what}");
                all_given_up(m);
            }
        });
    });
}

/// A live field that is never counted, such as a big Int that the program spells, goes to its register
/// like any other when something else holds the cell. It is as it was, and each of the others that goes
/// to a register has one reference more.
#[test]
fn a_field_that_is_never_counted_goes_to_its_register() {
    on_a_machine(|m| {
        each_opener((1..=9).chain([20]), |opener| {
            let n = opener.dsts.len();
            let all = |_: usize| true;
            let mut picks: Vec<Box<dyn Fn(usize) -> bool>> = vec![Box::new(all)];
            for at in 0..n {
                picks.push(Box::new(move |i| i == at));
            }
            for (pick, beside) in picks
                .iter()
                .flat_map(|pick| [(pick, Else::Global), (pick, Else::Everyone)])
            {
                let what = format!("{:?} {:?} {beside:?}", opener.ins, opener.dsts);
                let (cell, fields, registers) = to_open(m, opener, beside);
                let holders = m.rest.heap.held_by(cell);
                for (i, v) in fields.iter().enumerate() {
                    if let Some(field) = v.as_cell().filter(|_| pick(i)) {
                        m.rest.heap.say_held(field, i32::MIN);
                    }
                }
                let stop = run_with(m, opener.code, &registers);
                assert_eq!(stop, Stop::broken(Broken::NoArm), "{what}");
                holds(m, &opened(opener, &fields, &registers), &what);
                let now = m.rest.heap.held_by(cell);
                assert_eq!(now, holders.map(|n| n - 1), "{what}");
                for (i, (v, dst)) in fields.iter().zip(&opener.dsts).enumerate() {
                    let Some(field) = v.as_cell() else { continue };
                    // The cell, the global of every other one, and the register.
                    let hold = 1 + i32::from(i % 3 == 1) + i32::from(dst.is_some());
                    let want = (!pick(i)).then_some(hold);
                    assert_eq!(m.rest.heap.held_by(field), want, "{what} {i}");
                    m.rest.heap.say_held(field, hold);
                }
                if holders.is_none() {
                    counted_again(m, cell);
                }
                assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()), "{what}");
                all_given_up(m);
            }
        });
    });
}

/// Give `cell`, which was never counted, as many holders as hold it: a global,
/// and [`OPENED`] when it is still there.
fn counted_again(m: &mut Machine<'_, '_>, cell: Cell) {
    m.rest.globals.push(Value::cell(cell));
    let still = m.stack[usize::from(OPENED.0)].as_cell() == Some(cell);
    m.rest.heap.say_held(cell, 1 + i32::from(still));
}

/// A freed cell that the instruction only moves, as a field of a cell that nothing
/// else holds, is not looked at. It is in its register, and the next that takes a
/// reference to it stops.
#[test]
fn a_freed_field_that_only_moves_is_not_looked_at() {
    on_a_machine(|m| {
        each_opener((1..=9).chain([20, 254, 300]), |opener| {
            let n = opener.dsts.len();
            let Some(at) = opener.dsts.iter().rposition(Option::is_some) else {
                return;
            };
            let what = format!("{:?} {:?} {at}", opener.ins, opener.dsts);
            let (cell, mut fields, registers) = to_open(m, opener, Else::Nothing);
            let dead = a_freed_cell(&mut m.rest.heap, 1);
            m.rest.heap.data_mut(cell)[at] = Value::cell(dead).bits();
            let old = std::mem::replace(&mut fields[at], Value::cell(dead));
            m.rest.release(old).expect("a live cell");
            let stop = run_with(m, opener.code, &registers);
            assert_eq!(stop, Stop::broken(Broken::NoArm), "{what}");
            assert_eq!(m.rest.heap.held_by(cell), Some(0), "{what}");
            holds(m, &opened(opener, &fields, &registers), &what);
            let dst = opener.dsts[at].expect("it has a register");
            assert_eq!(m.rest.heap.share(dead), Err(DeadCell), "{what} {n}");
            m.stack[usize::from(dst.0)] = Value::NIL;
            all_given_up(m);
        });
    });
}

/// A freed cell that the instruction has only to give up, as a field that goes nowhere, stops it
/// once everything is in its place.
#[test]
fn a_freed_cell_that_is_given_up_stops_the_instruction_at_its_end() {
    let stop_at = Stop::broken(Broken::DeadCell);
    on_a_machine(|m| {
        each_opener((1..=9).chain([20, 254]), |opener| {
            let n = opener.dsts.len();
            for at in (0..n).filter(|i| n < 10 || *i < 2 || *i > n - 3) {
                for beside in [Else::Nothing, Else::Global] {
                    let what = format!("{:?} {:?} {at} {beside:?}", opener.ins, opener.dsts);
                    let (cell, mut fields, registers) = to_open(m, opener, beside);
                    let dead = Value::cell(a_freed_cell(&mut m.rest.heap, 1));
                    match opener.dsts[at] {
                        None if beside == Else::Nothing => {
                            m.rest.heap.data_mut(cell)[at] = dead.bits();
                            let old = std::mem::replace(&mut fields[at], dead);
                            m.rest.release(old).expect("a live cell");
                        }
                        Some(_) | None => {
                            all_given_up_of(m, &registers);
                            continue;
                        }
                    }
                    let stop = run_with(m, opener.code, &registers);
                    assert_eq!(stop, stop_at, "{what}");
                    forget_all_but_its_end(m, opener.code);
                    holds(m, &opened(opener, &fields, &registers), &what);
                    assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()), "{what}");
                    all_given_up(m);
                }
            }
        });
    });
}

/// [`all_given_up`], of what `registers` hold, when nothing ran.
fn all_given_up_of(m: &mut Machine<'_, '_>, registers: &[Value]) {
    started(m, Link::new(0, Back::new(Room(0), Dst(RESULT))));
    let held = usize::from(FIRST.0)..WINDOW;
    m.stack[held.clone()].copy_from_slice(&registers[held]);
    all_given_up(m);
}

/// Something the host holds is let go of when the cell it is in is taken apart,
/// when its field goes nowhere and nothing else holds the cell. Otherwise it is
/// not.
#[test]
fn a_handle_in_a_field_that_goes_nowhere_is_let_go_of() {
    on_a_machine(|m| {
        for (n, at) in [
            (1, 0),
            (2, 0),
            (2, 1),
            (5, 3),
            (9, 8),
            (254, 100),
            (300, 299),
        ] {
            let wide = at >= 240;
            for (beside, wanted, want) in [
                (Else::Nothing, false, vec![41]),
                (Else::Nothing, !wide, if wide { vec![41] } else { vec![] }),
                (Else::Global, false, vec![]),
            ] {
                let mut dsts = in_registers(n);
                if !wanted {
                    dsts[at] = None;
                }
                for opener in openers(&dsts) {
                    let what = format!("{:?} {at} {beside:?} {wanted}", opener.ins);
                    let (cell, _, registers) = to_open(m, &opener, beside);
                    let handle = m.rest.heap.make(Kind::Handle, &[41]).expect("room");
                    let slot = &mut m.rest.heap.data_mut(cell)[at];
                    let old = std::mem::replace(slot, Value::cell(handle).bits());
                    let old = Value::from_bits(old);
                    m.rest.release(old).expect("a live cell");
                    let stop = run_with(m, opener.code, &registers);
                    assert_eq!(stop, Stop::broken(Broken::NoArm), "{what}");
                    assert_eq!(m.rest.heap.take_released(), want, "{what}");
                    all_given_up(m);
                }
            }
        }
    });
}

/// Check the heap against every register that holds something, the globals, `os.env`'s map and
/// `last`.
fn check(stack: &[Value], rest: &Rest<'_, '_>, last: Value) -> Result<(), Stop> {
    let held = stack.iter().copied();
    let held = held.filter(|v| v.bits() != Value::POISON.bits());
    let roots = held.chain(std::iter::once(last));
    Ok(rest.heap.audit(roots.chain(held_outside(rest)))?)
}

/// A frame that ends with a reference which nothing says ends leaves a cell that nothing holds,
/// and a write over one does too. An audited run fails where it has ended. What is given up twice
/// stops the instruction that does it.
#[test]
fn an_audit_finds_what_nothing_gave_up() {
    let back = |gone: &[u8]| {
        let mut regs = crate::code::RegSet::default();
        gone.iter().for_each(|n| regs.add(r(*n)));
        Ins::RetDrop {
            src: Taken(r(1)),
            gone: crate::code::Gone::of(&mut regs),
        }
    };
    let nil = |reg| Ins::Const {
        dst: Dst(reg),
        value: Value::NIL,
    };
    let over = |reg| Ins::ConstOver {
        dst: crate::code::Over(reg),
        value: Value::NIL,
    };
    let dropped = Ins::Drop { reg: Dead(r(0)) };
    let dead = Err(Stop::broken(Broken::DeadCell));
    for (first, gone, ends) in [
        (nil(r(2)), &[0][..], Some(true)),
        (over(r(0)), &[], Some(true)),
        (dropped, &[], Some(true)),
        (nil(r(2)), &[], Some(false)),
        (nil(r(0)), &[], Some(false)),
        (dropped, &[0], None),
    ] {
        let body = vec![first, nil(r(1)), back(gone)];
        let lists = Lists::default();
        let code = code_of(ReadsClosure::Nothing, 1, 5, body, lists, ctors().0);
        let code = &Checked::trust(code);
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let mut m = Machine::new(code, &mut host);
        let cell = m.rest.heap.tuple(&[Value::NIL]).expect("room");
        let last = m.calls(&code.toplevels[0], &[Value::cell(cell)]);
        let Some(balances) = ends else {
            assert_eq!(last.map(Value::bits), dead, "{first:?} {gone:?}");
            continue;
        };
        let ended = Ended {
            last: last.expect("it returns"),
        };
        let found = m.finish(ended, Audit::AtEnd);
        assert_eq!(found.is_ok(), balances, "{first:?} {gone:?} {found:?}");
        let fault = matches!(found, Err(Stop::BadProgram(_)));
        assert_eq!(fault, !balances);
    }
}

/// An audit takes the registers that the loader says hold a reference for holders, in the frame
/// that is running and in those that called it. It finds a cell where the loader says that there
/// is none, and makes what is stale in the running frame something that nothing can read.
#[test]
fn an_audit_goes_by_the_maps() {
    let source = "fn never(f b) a { never(f) }\n\
                  fn g(s String, n Int) String {\n\
                  if n > 3 { s } else if n < 0 { never(f) } else { f(s, n + 1) + \"c\" } }\n\
                  fn f(s String, n Int) String { t = n < 2\n\tu = g(\"\", n)\n\tif t { s + u } else { u } }\n\
                  pub fn main() {\n\tprintln(f(\"x\", 0))\n}\n";
    let code = loaded(source, Audit::EachInstruction);
    let func = |name: &str| {
        let mut all = (&code.funcs).into_iter();
        all.find(|e| e.name == name).expect("a function")
    };
    let (f, g) = (func("main.f"), func("main.g"));
    let is_call = |pc: &usize| match code.ins[*pc] {
        Ins::Call2 { to, .. } | Ins::Call2Share { to, .. } => to.index() == g.pc.index(),
        _ => false,
    };
    let call = (f.pc.index()..f.end.index()).find(is_call).expect("a call");
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(code, &mut host);
    m.grow(1000).expect("room");
    let start = |m: &mut Machine<'_, '_>, base: u32, link| {
        window(&mut m.stack, base).expect("a window").start(link);
    };
    start(&mut m, 0, Link::new(0, Back::new(Room(0), Dst(RESULT))));
    let up = f.own.below();
    start(
        &mut m,
        up,
        Link::new(call + 1, Back::new(f.own, Dst(RESULT))),
    );
    let here = At {
        pc: g.pc.index() + 1,
        base: up,
    };
    let map = |pc: usize| code.map_at(pc).expect("a map");
    let fill = |m: &mut Machine<'_, '_>| {
        let links = [0, up as usize];
        for at in (0..m.stack.len()).filter(|at| !links.contains(at)) {
            m.stack[at] = Value::int(7).expect("small");
        }
    };
    // Of a register of the two frames: its place in its own, and the map of that.
    let of = |at: usize| match at.checked_sub(up as usize) {
        Some(r) if r < 256 => Some((Reg(r as u8), map(g.pc.index()))),
        Some(_) => None,
        None => Some((Reg(at as u8), map(call))),
    };
    fill(&mut m);
    assert_eq!(check_running(&mut m.stack, &m.rest, here), Ok(()));
    let cell = Value::cell(m.rest.heap.tuple(&[Value::NIL]).expect("room"));
    let nowhere = check_running(&mut m.stack, &m.rest, here);
    assert!(
        matches!(nowhere, Err(Stop::BadProgram(_))),
        "nothing holds it"
    );
    let (mut holders, mut plain, mut stale) = (0, 0, 0);
    let links = [0, up as usize];
    for at in (0..m.stack.len()).filter(|at| !links.contains(at)) {
        fill(&mut m);
        m.stack[at] = cell;
        let found = check_running(&mut m.stack, &m.rest, here);
        match of(at) {
            Some((r, map)) if map.held.has(r) => {
                holders += 1;
                assert_eq!(found, Ok(()), "{at}");
            }
            Some((r, map)) if map.plain.has(r) => {
                plain += 1;
                let apart = Stop::broken(Broken::HeldApart(cell.view()));
                assert_eq!(found, Err(apart), "{at}");
            }
            of => {
                stale += 1;
                assert_eq!(found, nowhere, "{at}");
                // The frames below are the callers' to write, and those above are nobody's yet.
                let running = of.is_some() && at > up as usize;
                let made = m.stack[at].bits() == Value::POISON.bits();
                assert_eq!(made, running, "{at}");
            }
        }
    }
    // The caller's string, and the callee's, and its Int, which may be a big one.
    assert!(
        holders == 3 && plain >= 1 && stale > 300,
        "{holders} {plain} {stale}"
    );
    // A link to an instruction that has no map is told apart from a frame that is not there.
    start(&mut m, up, Link::new(1, Back::new(f.own, Dst(RESULT))));
    let no_map = Err(Stop::broken(Broken::NoMap { at: 0 }));
    fill(&mut m);
    assert_eq!(check_running(&mut m.stack, &m.rest, here), no_map);
}

impl<'c> Rest<'c, '_> {
    /// Run `code` from here on.
    fn runs(&mut self, code: &'c Checked) {
        (self.code, self.tables) = (code, &code.lists.tables);
    }
}

impl Machine<'_, '_> {
    /// [`Machine::go_on`], for a test that does not ask where a run stopped.
    fn goes_on(&mut self, at: At) -> Result<Value, Stop> {
        let got = self.go_on(at).map_err(Stop::from);
        self.forget_stale(at.pc..usize::MAX, &got);
        got
    }

    /// The same of [`Machine::call`].
    fn calls(&mut self, entry: &Entry, args: &[Value]) -> Result<Value, Stop> {
        self.start_with_nils();
        // Those that a test leaves out.
        let params = usize::from(FIRST.0)..usize::from(FIRST.0) + entry.params;
        self.stack[params].fill(Value::NIL);
        let got = self.call(entry, args).map_err(Stop::from);
        self.forget_stale(entry.pc.index()..entry.end.index(), &got);
        got
    }

    /// Make each register that the run of the function in `func` has left stale what a debug build
    /// has there already, so that a test can tell it from one that holds something. A frame that
    /// has returned holds nothing, and at a [`Ins::Bad`] the maps say what is held.
    fn forget_stale(&mut self, func: std::ops::Range<usize>, got: &Result<Value, Stop>) {
        if POISONS {
            return;
        }
        let code = self.rest.code;
        let mut kept = RegSet::default();
        if let Err(stop) = got {
            let is = |ins: &Ins<Reg>| matches!(ins, Ins::Bad { why } if code.why(*why) == *stop);
            let at = (0..code.ins.len()).find(|at| func.contains(at) && is(&code.ins[*at]));
            let Some(map) = at.and_then(|at| code.map_at(at)) else {
                return;
            };
            kept = map.held.with(&map.plain);
        }
        for (r, v) in self.stack.iter_mut().enumerate().skip(1) {
            let held = u8::try_from(r).is_ok_and(|r| kept.has(Reg(r)));
            if v.as_cell().is_some() && !held {
                *v = Value::POISON;
            }
        }
    }

    /// Have the first registers be `Nil`s, for a function that gives back one that it never
    /// wrote.
    fn start_with_nils(&mut self) {
        if self.stack.is_empty() {
            self.grow(0).expect("room");
            self.stack.fill(Value::NIL);
        }
    }
}

/// An audit asks of what is lent to a frame that something holds it.
#[test]
fn an_audit_finds_what_is_lent_and_held_by_nothing() {
    let source = "import scarlet/array\n\
                  type L {\n\tC(h Int, t L)\n\tN\n}\n\
                  fn size(l L, n Int) Int { match l {\n\tC(_, t) -> size(t, n + 1)\n\tN -> n\n} }\n\
                  fn both(l L) (Int, L) { (size(l, 0), l) }\n\
                  fn made(n Int) L { if n == 0 { N } else { C(n, made(n - 1)) } }\n\
                  pub fn main() {\n\tprintln(both(made(array::length([1, 2]))).0)\n}\n";
    let code = loaded(source, Audit::EachInstruction);
    let lent = |pc: &usize| code.map_at(*pc).is_some_and(|map| map.lent.len() > 0);
    let pc = (0..code.ins.len()).find(lent).expect("something is lent");
    let map = code.map_at(pc).expect("a map");
    let mut lent = (0..=u8::MAX).map(Reg).filter(|r| map.lent.has(*r));
    let at = lent.next().expect("a register");
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(code, &mut host);
    m.grow(1000).expect("room");
    m.stack.fill(Value::int(7).expect("small"));
    let here = At {
        pc: pc + 1,
        base: 0,
    };
    let cell = m.rest.heap.tuple(&[Value::NIL]).expect("room");
    m.stack[usize::from(at.0)] = Value::cell(cell);
    let to = cell.place();
    let fault = Stop::broken(Broken::Audit(AuditFault::Lent { to }));
    let nowhere = check_running(&mut m.stack, &m.rest, here);
    assert_eq!(nowhere, Err(fault));
    m.rest.globals.push(Value::cell(cell));
    assert_eq!(check_running(&mut m.stack, &m.rest, here), Ok(()));
    m.rest.globals.clear();
    m.rest.heap.release(cell).expect("live");
    let fault = Stop::broken(Broken::Audit(AuditFault::Lent { to }));
    let gone = check_running(&mut m.stack, &m.rest, here);
    assert_eq!(gone, Err(fault));
}

/// A return of parts puts each where the call in front of where the run goes on says, and gives
/// up one that has no place there. One that goes on behind anything else stops the run.
#[test]
fn a_return_of_parts_goes_where_its_call_says() {
    let seven = Value::int(7).expect("small");
    let srcs = Takens::new(&[r(0), r(1)]).expect("two");
    let back = Ins::RetParts {
        srcs,
        gone: crate::code::Gone::default(),
    };
    let dsts = Parts::new(&[MaybeDst::new(None), MaybeDst::new(Some(r(1)))]).expect("two");
    let body = vec![
        Ins::CallParts {
            dsts,
            own: Room(6),
            to: EntryPc(START + 2),
            args: CallList(0),
        },
        ret(1),
        Ins::Const {
            dst: Dst(r(1)),
            value: seven,
        },
        back,
    ];
    let run = |body| {
        let code = function_that(ReadsClosure::Nothing, 1, 4, body);
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let mut m = Machine::new(code, &mut host);
        let cell = m.rest.heap.string(b"a part").expect("room");
        let got = m.calls(&code.toplevels[0], &[Value::cell(cell)]);
        (got.map(|v| v.bits()), m.rest.heap.live())
    };
    assert_eq!(run(body), (Ok(seven.bits()), 0));
    let (got, _) = run(vec![back]);
    assert_eq!(got, Err(Stop::broken(Broken::Results)));
}

/// A return of parts to a call that takes back another number of them stops the run.
#[test]
fn a_return_of_other_parts_than_its_call_takes_stops() {
    let srcs = Takens::new(&[r(0), r(1)]).expect("two");
    let back = Ins::RetParts {
        srcs,
        gone: crate::code::Gone::default(),
    };
    let three = [Some(r(1)), Some(r(2)), Some(r(3))].map(MaybeDst::new);
    let body = vec![
        Ins::CallParts {
            dsts: Parts::new(&three).expect("three"),
            own: Room(6),
            to: EntryPc(START + 2),
            args: CallList(0),
        },
        ret(1),
        Ins::Const {
            dst: Dst(r(1)),
            value: Value::NIL,
        },
        back,
    ];
    let code = function_that(ReadsClosure::Nothing, 1, 4, body);
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(code, &mut host);
    let got = m.calls(&code.toplevels[0], &[Value::NIL]);
    assert_eq!(got.map(|v| v.bits()), Err(Stop::broken(Broken::Results)));
}

/// A wide return of more parts than a return has room for stops the run, though its call takes as
/// many.
#[test]
fn a_return_of_more_parts_than_there_is_room_for_stops() {
    let nine: Vec<Reg> = (0..9).map(r).collect();
    let lists = Lists {
        calls: vec![Box::new([CallArg::takes(r(0))])],
        dsts: vec![nine.iter().map(|x| MaybeDst::new(Some(*x))).collect()],
        regs: vec![nine.into()],
        ..Lists::default()
    };
    let body = vec![
        Ins::CallPartsWide {
            dsts: crate::code::DstList(0),
            own: Room(12),
            to: EntryPc(START + 2),
            args: CallList(0),
        },
        ret(1),
        Ins::RetPartsWide {
            srcs: crate::code::TakenList(0),
            gone: crate::code::Gone::default(),
        },
    ];
    let code = function_of(ReadsClosure::Nothing, 1, 12, body, lists, ctors().0);
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(code, &mut host);
    let got = m.calls(&code.toplevels[0], &[Value::NIL]);
    assert_eq!(got.map(|v| v.bits()), Err(Stop::broken(Broken::Results)));
}
