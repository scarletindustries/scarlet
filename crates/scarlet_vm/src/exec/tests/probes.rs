//! The instructions that ask for what may not be there.

use super::*;
use crate::code::{MaybeAnyHit, MaybeHit};

/// Where the tests put the operands, and a result that has a register of its own.
const FROM: Reg = Reg(FIRST.0);
const AT: Reg = Reg(FIRST.0 + 1);
const TO: Reg = Reg(FIRST.0 + 2);
const WITH: Reg = Reg(FIRST.0 + 3);
const AWAY: Reg = Reg(FIRST.0 + 4);

/// A function that does `ins` and then stops, where it says whether that jumped. Each of its
/// registers may hold something, so `ins` gives up what it writes over, where it can.
pub(super) fn asks(ins: Ins<Reg>) -> &'static Checked {
    let hit = Ins::Bad { why: WhyId(0) };
    let miss = Ins::Bad { why: WhyId(9) };
    function_that(ReadsClosure::Nothing, 20, 20, vec![ins, hit, miss])
}

/// What the instruction of [`asks`] does with `r`.
fn roles_of(code: &Checked, r: Reg) -> Vec<String> {
    let mut roles = Vec::new();
    code.ins[START as usize].operands(&code.lists, &mut |of, role| {
        if of == r {
            roles.push(format!("{role:?}"));
        }
    });
    roles
}

/// Whether the instruction of [`asks`] gives up what is in `r`, or takes it, when it writes it.
fn is_over(code: &Checked, r: Reg) -> bool {
    let gone = |role: &String| {
        role.contains("over: true") || role.contains("moved: true") || role.starts_with("End")
    };
    roles_of(code, r)
        .iter()
        .any(|role| gone(role) || role == "Take")
}

/// Whether the loader would have the instruction of [`asks`] write `dst`, when that holds
/// something.
pub(super) fn may_write(code: &Checked, dst: Reg) -> bool {
    is_over(code, dst)
}

/// Something for `r` to hold, which is no operand: a cell, when the instruction of [`asks`] gives
/// it up, and otherwise what nothing may read.
pub(super) fn old_in(code: &Checked, heap: &mut Heap, r: Reg) -> Value {
    match roles_of(code, r).is_empty() || is_over(code, r) {
        true => a_cell(heap, 77),
        false => Value::POISON,
    }
}

const MISS: u32 = 2;

pub(super) fn miss() -> Pc {
    pc(MISS)
}

/// Whether a run of [`asks`] found something.
pub(super) fn found(stop: &Stop) -> bool {
    if *stop == Stop::broken(Broken::NoArm) {
        return true;
    }
    assert_eq!(*stop, Stop::broken(Broken::NoPlace));
    false
}

pub(super) fn small(n: i64) -> Value {
    Value::int(n).expect("small")
}

/// `map`, which nothing else holds, with `k` bound to `v`, whose references pass to it.
pub(super) fn with(heap: &mut Heap, map: Cell, k: Value, v: Value) -> Cell {
    let sole = map::Sole::of(heap, map).expect("the only holder");
    sole.set(heap, k, v).expect("room")
}

pub(super) fn a_cell(heap: &mut Heap, n: u64) -> Value {
    Value::cell(heap.owner(12, n))
}

fn big(heap: &mut Heap, n: &BigInt) -> Value {
    Value::cell(heap.big_int(n).expect("room"))
}

/// The registers, by what each is to hold. Any other that a test writes holds Nil, and those past
/// them what nothing may read.
pub(super) fn registers(held: &[(Reg, Value)]) -> Vec<Value> {
    let mut all = vec![Value::POISON; WINDOW];
    all[..=20].fill(Value::NIL);
    for (reg, v) in held {
        all[usize::from(reg.0)] = *v;
    }
    all
}

/// Every reference there is, from the registers and the globals, is counted.
pub(super) fn counted(m: &Machine<'_, '_>, what: &str) {
    assert_eq!(check(&m.stack, &m.rest, Value::NIL), Ok(()), "{what}");
}

/// The registers of the frame but `dst` hold `want`, and those in `gone` that held a cell hold
/// what nothing may read.
pub(super) fn rest_is(
    m: &Machine<'_, '_>,
    want: &[Value],
    dst: Option<Reg>,
    gone: &[Reg],
    what: &str,
) {
    for (i, v) in want.iter().enumerate().skip(usize::from(FIRST.0)) {
        if dst.is_some_and(|dst| usize::from(dst.0) == i) {
            continue;
        }
        let taken = gone.iter().any(|g| usize::from(g.0) == i);
        let taken = taken && v.as_cell().is_some();
        let want = if taken { Value::POISON } else { *v };
        assert_eq!(m.stack[i].bits(), want.bits(), "{what}: r{i}");
    }
}

pub(super) fn in_register(m: &Machine<'_, '_>, r: Reg) -> Value {
    m.stack[usize::from(r.0)]
}

/// Give up everything the test holds, after which the heap is empty.
pub(super) fn all_given_up(m: &mut Machine<'_, '_>, what: &str) {
    assert_eq!(emptied(m), Ok(()), "{what}");
    for v in std::mem::take(&mut m.rest.globals) {
        m.rest.release(v).expect("live");
    }
    assert_eq!(m.rest.heap.live(), 0, "{what}");
}

/// What an array is made of.
#[derive(Debug, Clone, Copy)]
pub(super) enum Of {
    /// Cells and numbers by turns.
    Both(usize),
    /// The same, with the first one in its root.
    Front(usize),
    /// The same, behind a number that is in its head and that it has lost.
    Behind(usize),
    Range(i64, i64),
}

pub(super) const ARRAYS: [Of; 19] = [
    Of::Both(0),
    Of::Both(1),
    Of::Both(2),
    Of::Both(31),
    Of::Both(32),
    Of::Both(33),
    Of::Both(65),
    Of::Both(1100),
    Of::Front(33),
    Of::Front(65),
    Of::Front(1100),
    Of::Behind(33),
    Of::Behind(65),
    Of::Behind(1100),
    Of::Range(-3, 5),
    Of::Range(4, 4),
    Of::Range(9, 2),
    Of::Range((1 << 50) - 2, (1 << 50) + 2),
    Of::Range(i64::MAX - 3, i64::MAX),
];

/// Cells and numbers by turns. Every other cell holds one that holds one.
fn some_of_both(heap: &mut Heap, n: usize) -> Vec<Value> {
    (0..n as u64)
        .map(|i| match i % 4 {
            0 => {
                let mut v = a_cell(heap, i);
                for _ in 0..2 {
                    v = Value::cell(heap.tuple(&[v]).expect("room"));
                }
                v
            }
            2 => a_cell(heap, i),
            _ => small(i as i64),
        })
        .collect()
}

pub(super) fn len_of_kind(of: Of) -> usize {
    match of {
        Of::Both(n) | Of::Front(n) | Of::Behind(n) => n,
        Of::Range(start, end) => usize::try_from(end.saturating_sub(start)).unwrap_or(0),
    }
}

/// The tree `whole` without its first element, whose reference goes on.
pub(super) fn behind_one(heap: &mut Heap, whole: Value) -> Value {
    let cell = whole.as_cell().expect("a tree");
    let found = array::uncons(heap, cell, false).expect("room");
    found.expect("an element").1
}

/// The array, and each of its elements, as a word it holds or the number it is.
pub(super) fn array_of_kind(heap: &mut Heap, of: Of) -> (Value, Vec<Result<Value, i64>>) {
    match of {
        Of::Front(n) => {
            let (whole, items) = array_of_kind(heap, Of::Both(n));
            let left = behind_one(heap, whole);
            heap.release(left.as_cell().expect("a tree")).expect("live");
            (whole, items)
        }
        Of::Behind(n) => {
            let items = some_of_both(heap, n);
            let all = [&[small(-5)], items.as_slice()].concat();
            let whole = array::from_values(heap, &all).expect("room");
            let left = behind_one(heap, whole);
            heap.release(whole.as_cell().expect("a tree"))
                .expect("live");
            (left, items.into_iter().map(Ok).collect())
        }
        Of::Both(n) => {
            let items = some_of_both(heap, n);
            let whole = array::from_values(heap, &items).expect("room");
            (whole, items.into_iter().map(Ok).collect())
        }
        Of::Range(start, end) => {
            let whole = array::range(heap, start, end).expect("room");
            (whole, (start..end.max(start)).map(Err).collect())
        }
    }
}

/// Whether `v` is the element.
pub(super) fn is_element(m: &Machine<'_, '_>, v: Value, want: &Result<Value, i64>) -> bool {
    match want {
        Ok(word) => word.bits() == v.bits(),
        Err(n) => match v.view() {
            View::Int(got) => got == *n,
            View::Cell(c) => m.rest.heap.read_big_int(c) == BigInt::from(*n),
            _ => false,
        },
    }
}

/// Every element of the array `v`.
pub(super) fn elements(m: &mut Machine<'_, '_>, v: Value) -> Vec<Value> {
    let s = m.rest.seq(v).expect("an array");
    let n = usize::try_from(s.len(&m.rest.heap)).expect("short");
    let mut at = |i: usize| m.rest.index(v, small(i as i64)).expect("live");
    (0..n).map(|i| at(i).expect("there")).collect()
}

pub(super) fn is_array(m: &mut Machine<'_, '_>, v: Value, want: &[Result<Value, i64>], what: &str) {
    let got = elements(m, v);
    assert_eq!(got.len(), want.len(), "{what}");
    let empty = v.bits() == Value::EMPTY_ARRAY.bits();
    assert_eq!(empty, want.is_empty(), "{what}");
    for (got, want) in got.iter().zip(want) {
        assert!(is_element(m, *got, want), "{what}");
    }
    for v in got {
        m.rest.release(v).expect("live");
    }
}

/// Indices at and around the ends of an array of `n`, and far from both.
fn indices(n: usize) -> Vec<BigInt> {
    let n = n as i64;
    let mut all: Vec<BigInt> = [-1, 0, 1, n / 2, n - 1, n, n + 1, 1 << 40, -(1 << 50)]
        .map(BigInt::from)
        .to_vec();
    all.push((BigInt::from(1) << 50) - 1);
    let far: BigInt = BigInt::from(1) << 70;
    all.extend([far.clone(), -far]);
    all.sort();
    all.dedup();
    all
}

pub(super) fn number(heap: &mut Heap, n: &BigInt) -> Value {
    match n.to_i64().and_then(Value::int) {
        Some(v) => v,
        None => big(heap, n),
    }
}

fn index(n: &BigInt, len: usize) -> Option<usize> {
    n.to_usize().filter(|i| *i < len)
}

/// A read finds the element and no other, puts it in its register with a reference of
/// its own, and changes nothing else. When it is put nowhere, and where there is none,
/// nothing at all changes. So it is of every array, with any index, with the result in
/// a register of its own, the array's or the index's, held elsewhere or not.
#[test]
fn a_read_finds_the_element_or_goes_on_at_its_miss() {
    for of in ARRAYS {
        let len = len_of_kind(of);
        for at in indices(len) {
            for dst in [None, Some(AWAY), Some(FROM), Some(AT)] {
                for held in [false, true] {
                    let what = format!("{of:?}[{at}] to {dst:?}, held {held}");
                    let code = asks(Ins::ArrayGet {
                        dst: MaybeAnyHit::new(dst),
                        src: Src(FROM),
                        index: Src(AT).into(),
                        miss: miss(),
                    });
                    on_a_machine(|m| {
                        let heap = &mut m.rest.heap;
                        let (xs, items) = array_of_kind(heap, of);
                        let i = number(heap, &at);
                        let old = old_in(code, heap, AWAY);
                        if held {
                            m.rest.globals.push(heap.own(xs).expect("live"));
                        }
                        let regs = registers(&[(FROM, xs), (AT, i), (AWAY, old)]);
                        let made = heap.made();
                        let stop = run_with(m, code, &regs);
                        let want = index(&at, len);
                        assert_eq!(found(&stop), want.is_some(), "{what}");
                        let wrote = dst.filter(|_| want.is_some());
                        rest_is(m, &regs, wrote, &[], &what);
                        let mut new = 0;
                        if let (Some(dst), Some(i)) = (wrote, want) {
                            let got = in_register(m, dst);
                            assert!(is_element(m, got, &items[i]), "{what}");
                            new = usize::from(items[i].is_err() && got.as_cell().is_some());
                        }
                        assert_eq!(m.rest.heap.made() - made, new, "{what}");
                        counted(m, &what);
                        all_given_up(m, &what);
                    });
                }
            }
        }
    }
}

/// A slice finds the elements from the one index up to the other, when both are in the
/// array and in order, and makes nothing otherwise, or when it is put nowhere. One that
/// takes an array of 32 or fewer that nothing else holds makes no cell, unless it leaves a
/// quarter of the slots or less, which then go to one of fewer. What goes on
/// holding the array holds it as it was, and where there is no slice nothing is taken.
#[test]
fn a_slice_finds_the_elements_or_goes_on_at_its_miss() {
    let mut in_place = 0;
    for of in ARRAYS {
        let len = len_of_kind(of);
        let indices = indices(len);
        for (n, from) in indices.iter().enumerate() {
            for (k, to) in indices.iter().enumerate() {
                let some = [AWAY, FROM, AT, TO][(n + k) % 4];
                for dst in [None, Some(AWAY), Some(FROM), Some(some)] {
                    for bits in 0..4u8 {
                        let [moved, held] = [0, 1].map(|i| bits >> i & 1 == 1);
                        in_place += a_slice_of(of, len, [from, to], dst, [moved, held]);
                    }
                }
            }
        }
    }
    assert!(in_place > 40, "{in_place}");
}

/// Gives how many it made in place.
fn a_slice_of(
    of: Of,
    len: usize,
    [from, to]: [&BigInt; 2],
    dst: Option<Reg>,
    [moved, held]: [bool; 2],
) -> usize {
    let what = format!("{of:?}[{from}..{to}] to {dst:?}, takes {moved}, held {held}");
    let code = asks(Ins::ArraySlice {
        dst: MaybeHit::new(dst),
        src: Arg { reg: FROM, moved },
        start: Src(AT).into(),
        end: Src(TO).into(),
        miss: miss(),
    });
    let mut in_place = 0;
    if dst.is_some_and(|dst| dst != AWAY && !may_write(code, dst)) {
        return 0;
    }
    on_a_machine(|m| {
        let heap = &mut m.rest.heap;
        let (xs, items) = array_of_kind(heap, of);
        let (a, b) = (number(heap, from), number(heap, to));
        let old = old_in(code, heap, AWAY);
        if held {
            m.rest.globals.push(heap.own(xs).expect("live"));
        }
        let regs = registers(&[(FROM, xs), (AT, a), (TO, b), (AWAY, old)]);
        let made = heap.made();
        let stop = run_with(m, code, &regs);
        let ends = index(from, len + 1).zip(index(to, len + 1));
        let want = ends.filter(|(a, b)| a <= b);
        assert_eq!(found(&stop), want.is_some(), "{what}");
        let wrote = dst.filter(|_| want.is_some());
        let taken = moved && want.is_some();
        let gone = if taken { vec![FROM] } else { Vec::new() };
        rest_is(m, &regs, wrote, &gone, &what);
        match (wrote, want) {
            (Some(dst), Some((a, b))) => {
                let got = in_register(m, dst);
                counted(m, &what);
                is_array(m, got, &items[a..b], &what);
                let short = matches!(of, Of::Both(n) if n <= 32);
                if short && moved && !held {
                    let slots = |n: usize| n.next_power_of_two().clamp(4, 32);
                    let few = b > a && (b - a) * 4 <= slots(len) && slots(b - a) < slots(len);
                    let cells = m.rest.heap.made() - made;
                    assert_eq!(cells, usize::from(few), "{what}");
                    in_place += usize::from(!few && b - a > 0 && b - a < len);
                }
            }
            _ => assert_eq!(m.rest.heap.made(), made, "{what}"),
        }
        if held || (!moved && wrote != Some(FROM)) {
            is_array(m, xs, &items, &what);
        }
        counted(m, &what);
        all_given_up(m, &what);
    });
    in_place
}

/// A write finds the array with the value in its place, and nothing else changes: not
/// the array, when a register or anything else goes on holding it, and no register but
/// those it takes from. A write that takes an array that nothing else holds makes no
/// cell. Where there is no such index nothing is written and nothing is taken. The
/// value may be the array itself, and the result in any register that is then free.
#[test]
fn a_write_finds_the_array_or_goes_on_at_its_miss() {
    for of in ARRAYS {
        let len = len_of_kind(of);
        for at in indices(len) {
            for bits in 0..8u8 {
                let [src, value, held] = [0, 1, 2].map(|i| bits >> i & 1 == 1);
                for (itself, space) in [(false, false), (false, true), (true, false), (true, true)]
                {
                    for dst in [AWAY, FROM, AT, WITH] {
                        let what = format!(
                            "{of:?}[{at}] to {dst:?}, takes {src} {value}, held {held}, itself {itself}, \
                             space {space}"
                        );
                        let how = [src, value, held, itself, space];
                        a_write_of(of, len, &at, how, dst, &what);
                    }
                }
            }
        }
    }
}

fn a_write_of(
    of: Of,
    len: usize,
    at: &BigInt,
    [src, value, held, itself, space]: [bool; 5],
    dst: Reg,
    what: &str,
) {
    // Of two operands in one register only the last may take it.
    if itself && src && value {
        return;
    }
    let with = if itself { FROM } else { WITH };
    let code = asks(Ins::ArraySet {
        dst: Hit(dst),
        src: Arg {
            reg: FROM,
            moved: src,
        },
        index: Src(AT).into(),
        value: Arg {
            reg: with,
            moved: value,
        },
        miss: miss(),
    });
    if dst != AWAY && !may_write(code, dst) {
        return;
    }
    on_a_machine(|m| {
        let heap = &mut m.rest.heap;
        let (xs, mut items) = array_of_kind(heap, of);
        let i = number(heap, at);
        let (old, new) = (old_in(code, heap, AWAY), a_cell(heap, 78));
        if held {
            m.rest.globals.push(heap.own(xs).expect("live"));
        }
        if space {
            leave_space(heap, of);
        }
        let regs = registers(&[(FROM, xs), (AT, i), (AWAY, old), (WITH, new)]);
        let made = heap.made();
        let stop = run_with(m, code, &regs);
        let want = index(at, len);
        assert_eq!(found(&stop), want.is_some(), "{what}");
        let Some(i) = want else {
            rest_is(m, &regs, None, &[], what);
            assert_eq!(m.rest.heap.made(), made, "{what}");
            counted(m, what);
            all_given_up(m, what);
            return;
        };
        let mut gone = Vec::new();
        gone.extend(src.then_some(FROM));
        gone.extend(value.then_some(with));
        rest_is(m, &regs, Some(dst), &gone, what);
        counted(m, what);
        let tree = !matches!(of, Of::Range(..));
        let alone = src && !held && !itself && tree;
        assert_eq!(alone, m.rest.heap.made() == made, "{what}");
        let before = items.clone();
        items[i] = Ok(if itself { xs } else { new });
        let got = in_register(m, dst);
        is_array(m, got, &items, what);
        // What went on holding the array holds it as it was.
        if held || (!src && dst != FROM) {
            is_array(m, xs, &before, what);
        }
        counted(m, what);
        all_given_up(m, what);
    });
}

/// Free the cells of an array like those that a test makes, so that there is the space of freed cells
/// for what is made of one.
fn leave_space(heap: &mut Heap, of: Of) {
    let of = match of {
        // A range is made an array of its elements.
        Of::Range(..) => Of::Both(len_of_kind(of)),
        Of::Both(_) | Of::Front(_) | Of::Behind(_) => of,
    };
    for (spare, _) in [0; 2].map(|_| array_of_kind(heap, of)) {
        if let Some(cell) = spare.as_cell() {
            heap.release(cell).expect("live");
        }
    }
}

/// A swap finds the array with two elements in each other's place, which may be one, and nothing else
/// changes, as with a write. One that nothing reads gives up the array when it has both.
#[test]
fn a_swap_finds_the_array_or_goes_on_at_its_miss() {
    for of in ARRAYS {
        let len = len_of_kind(of);
        // One of the longest is enough.
        if len > 100 && !matches!(of, Of::Behind(_)) {
            continue;
        }
        // What there is at an end, what there is not, and one that is the other.
        let n = BigInt::from(len);
        let few = |at: &BigInt| [at.clone(), &n - 1, n.clone(), BigInt::from(1) << 70];
        for at in indices(len) {
            for other in few(&at) {
                for bits in 0..8u8 {
                    let how = [0, 1, 2].map(|i| bits >> i & 1 == 1);
                    for dst in [Some(AWAY), Some(FROM), Some(TO), None] {
                        a_swap_of(of, len, [&at, &other], how, dst);
                    }
                }
            }
        }
    }
}

/// A swap that nothing reads, of an array that ends there, gives up the first of its two elements
/// before the array's others, whichever it is.
#[test]
fn a_swap_that_nothing_reads_gives_up_its_first_element_first() {
    let code = asks(Ins::ArraySwap {
        dst: MaybeHit::new(None),
        src: Arg {
            reg: FROM,
            moved: true,
        },
        first: Src(AT).into(),
        second: Src(TO).into(),
        miss: miss(),
    });
    for len in [4, 40] {
        for (i, j) in [(0, 1), (1, 0), (2, len - 1), (len - 1, 2)] {
            on_a_machine(|m| {
                let heap = &mut m.rest.heap;
                let items: Vec<_> = (0..len).map(|n| a_cell(heap, n as u64)).collect();
                let xs = array::from_values(heap, &items).expect("room");
                let [at, to] = [i, j].map(|n| small(n as i64));
                let stop = run_with(m, code, &registers(&[(FROM, xs), (AT, at), (TO, to)]));
                assert!(found(&stop), "{len} {i} {j}");
                // The space that was freed last is the first to be had again.
                let mut first = None;
                for _ in 0..len + 2 {
                    let bits = a_cell(&mut m.rest.heap, 0).bits();
                    first = items.iter().position(|v| v.bits() == bits).or(first);
                }
                assert_eq!(first, Some(i), "{len} {i} {j}");
            });
        }
    }
}

fn a_swap_of(
    of: Of,
    len: usize,
    at: [&BigInt; 2],
    [src, held, space]: [bool; 3],
    dst: Option<Reg>,
) {
    let what = format!("{of:?} {at:?} to {dst:?}, takes {src}, held {held}, space {space}");
    let code = asks(Ins::ArraySwap {
        dst: MaybeHit::new(dst),
        src: Arg {
            reg: FROM,
            moved: src,
        },
        first: Src(AT).into(),
        second: Src(TO).into(),
        miss: miss(),
    });
    if dst.is_some_and(|dst| dst != AWAY && !may_write(code, dst)) {
        return;
    }
    on_a_machine(|m| {
        let heap = &mut m.rest.heap;
        let (xs, mut items) = array_of_kind(heap, of);
        let [i, j] = at.map(|n| number(heap, n));
        let old = old_in(code, heap, AWAY);
        if held {
            m.rest.globals.push(heap.own(xs).expect("live"));
        }
        if space {
            leave_space(heap, of);
        }
        let regs = registers(&[(FROM, xs), (AT, i), (TO, j), (AWAY, old)]);
        let made = heap.made();
        let stop = run_with(m, code, &regs);
        let both = at.map(|n| index(n, len));
        let both = both[0].zip(both[1]);
        assert_eq!(found(&stop), both.is_some(), "{what}");
        let wrote = dst.filter(|_| both.is_some());
        let gone = (src && both.is_some()).then_some(FROM);
        rest_is(m, &regs, wrote, gone.as_slice(), &what);
        counted(m, &what);
        let before = items.clone();
        if let (Some(dst), Some((i, j))) = (wrote, both) {
            let stored = !matches!(of, Of::Range(..));
            // What is in the root is put in the head first.
            let front = matches!(of, Of::Front(_)) && (i == 0 || j == 0);
            let alone = src && !held && stored;
            let same = m.rest.heap.made() == made;
            assert!(same == alone || (front && alone), "{what}");
            if let Of::Range(-3, 5) = of {
                assert_eq!(m.rest.heap.made(), made + 1, "{what}");
            }
            items.swap(i, j);
            let got = in_register(m, dst);
            is_array(m, got, &items, &what);
        } else {
            assert_eq!(m.rest.heap.made(), made, "{what}");
        }
        if held || (!src && wrote != Some(FROM)) {
            is_array(m, xs, &before, &what);
        }
        counted(m, &what);
        all_given_up(m, &what);
    });
}

/// A lookup finds what the map has for a key that is equal, whatever cell it is, and
/// goes on at its miss for any other.
#[test]
fn a_lookup_finds_the_value_or_goes_on_at_its_miss() {
    // Two keys of each kind are equal, and no two kinds have one in common.
    let key = |heap: &mut Heap, n: u64| -> Value {
        let text = format!("key {n}, which is a long one");
        match n % 4 {
            0 => small(n as i64),
            1 => big(heap, &((BigInt::from(1) << 70) + n)),
            2 => Value::cell(heap.string(text.as_bytes()).expect("room")),
            _ => {
                let part = Value::cell(heap.string(text.as_bytes()).expect("room"));
                Value::cell(heap.tuple(&[small(n as i64), part]).expect("room"))
            }
        }
    };
    for size in [0u64, 1, 2, 4, 8, 40, 400] {
        for asked in [0, 1, 2, 3, 4, 5, 6, 7, size, size + 1, size + 2, size + 3] {
            for dst in [None, Some(AWAY), Some(FROM), Some(AT)] {
                let what = format!("{asked} of {size} to {dst:?}");
                let code = asks(Ins::MapGet {
                    dst: MaybeAnyHit::new(dst),
                    map: Src(FROM),
                    key: Src(AT).into(),
                    miss: miss(),
                });
                on_a_machine(|m| {
                    let heap = &mut m.rest.heap;
                    let mut map = map::empty(heap).expect("room");
                    let mut values = Vec::new();
                    for n in 0..size {
                        let k = key(heap, n);
                        let v = match n % 3 {
                            0 => small(n as i64),
                            _ => a_cell(heap, n),
                        };
                        map = with(heap, map, k, v);
                        values.push(v);
                    }
                    let k = key(heap, asked);
                    let old = old_in(code, heap, AWAY);
                    let regs = registers(&[(FROM, Value::cell(map)), (AT, k), (AWAY, old)]);
                    let made = heap.made();
                    let stop = run_with(m, code, &regs);
                    let want = usize::try_from(asked).ok().and_then(|n| values.get(n));
                    assert_eq!(found(&stop), want.is_some(), "{what}");
                    let wrote = dst.filter(|_| want.is_some());
                    rest_is(m, &regs, wrote, &[], &what);
                    if let (Some(dst), Some(want)) = (wrote, want) {
                        assert_eq!(in_register(m, dst).bits(), want.bits(), "{what}");
                    }
                    assert_eq!(m.rest.heap.made(), made, "{what}");
                    counted(m, &what);
                    all_given_up(m, &what);
                });
            }
        }
    }
}

/// A lookup into a register that holds nothing gives nothing up, whatever is left in it. What has moved
/// out of one is still there to see.
#[test]
fn a_lookup_leaves_what_has_moved_away_alone() {
    let hit = Ins::Bad { why: WhyId(0) };
    let get = Ins::MapGet {
        dst: MaybeAnyHit::new(Some(AWAY)),
        map: Src(FROM),
        key: Src(AT).into(),
        miss: miss(),
    };
    let body = vec![get, hit, Ins::Bad { why: WhyId(9) }];
    let code = function_that(ReadsClosure::Nothing, 2, 20, body);
    assert!(!is_over(code, AWAY));
    for k in [small(4), Value::NIL] {
        on_a_machine(|m| {
            let heap = &mut m.rest.heap;
            let map = map::empty(heap).expect("room");
            let map = with(heap, map, k, small(5));
            let moved = a_cell(heap, 9);
            m.rest.globals.push(moved);
            let regs = registers(&[(FROM, Value::cell(map)), (AT, k), (AWAY, moved)]);
            assert!(found(&run_with(m, code, &regs)));
            assert_eq!(in_register(m, AWAY).bits(), small(5).bits());
            let cell = moved.as_cell().expect("a cell");
            assert_eq!(m.rest.heap.held_by(cell), Some(1), "{k:?}");
            counted(m, "a lookup");
            all_given_up(m, "a lookup");
        });
    }
}

/// A probe of what is no array or no map, or at what is no Int, stops the run and says
/// what it found. It has changed nothing.
#[test]
fn a_probe_of_the_wrong_kind_stops() {
    let (src, index) = (Src(FROM), Src(AT));
    let taken = |moved| Arg { reg: FROM, moved };
    let some = |dst: bool| MaybeHit::new(dst.then_some(AWAY));
    let any = |dst: bool| MaybeAnyHit::new(dst.then_some(AWAY));
    for dst in [false, true] {
        let array = [
            Ins::ArrayGet {
                dst: any(dst),
                src,
                index: index.into(),
                miss: miss(),
            },
            Ins::ArraySlice {
                dst: some(dst),
                src: taken(dst),
                start: index.into(),
                end: Src(TO).into(),
                miss: miss(),
            },
            Ins::ArraySlice {
                dst: some(dst),
                src: taken(dst),
                start: Src(TO).into(),
                end: index.into(),
                miss: miss(),
            },
            Ins::ArraySet {
                dst: Hit(AWAY),
                src: Arg {
                    reg: FROM,
                    moved: dst,
                },
                index: index.into(),
                value: Arg {
                    reg: WITH,
                    moved: dst,
                },
                miss: miss(),
            },
            Ins::ArraySwap {
                dst: some(dst),
                src: taken(dst),
                first: index.into(),
                second: Src(TO).into(),
                miss: miss(),
            },
            Ins::ArraySwap {
                dst: some(dst),
                src: taken(dst),
                first: Src(TO).into(),
                second: index.into(),
                miss: miss(),
            },
        ];
        let lookup = Ins::MapGet {
            dst: any(dst),
            map: src,
            key: index.into(),
            miss: miss(),
        };
        let kinds = |m: &mut Machine<'_, '_>| one_of_each_kind(&mut m.rest.heap).len();
        for (ins, is_map) in array
            .map(|i| (i, false))
            .into_iter()
            .chain([(lookup, true)])
        {
            let code = asks(ins);
            on_a_machine(|m| {
                let n = kinds(m);
                m.rest.heap = Heap::default();
                for kind in 0..n {
                    for wrong in [FROM, AT] {
                        let what = format!("{ins:?} of kind {kind} in {wrong:?}");
                        let heap = &mut m.rest.heap;
                        let all = one_of_each_kind(heap);
                        let v = all[kind];
                        for other in all.iter().filter(|o| o.bits() != v.bits()) {
                            if let Some(c) = other.as_cell() {
                                heap.release(c).expect("live");
                            }
                        }
                        let of = match is_map {
                            true => Value::cell(map::empty(heap).expect("room")),
                            false => array_of_kind(heap, Of::Both(2)).0,
                        };
                        let mut held = [(FROM, of), (AT, small(0)), (TO, small(1)), (WITH, of)];
                        held[3].1 = a_cell(heap, 5);
                        let at = usize::from(wrong == AT);
                        let was = std::mem::replace(&mut held[at].1, v);
                        if let Some(c) = was.as_cell() {
                            heap.release(c).expect("live");
                        }
                        let regs = registers(&held);
                        let is_int = match v.view() {
                            View::Int(_) => true,
                            View::Cell(c) => m.rest.heap.is(c, Kind::BigInt),
                            _ => false,
                        };
                        let stop = run_with(m, code, &regs);
                        // Any value is a key, and any Int a place.
                        let fits = match wrong == FROM {
                            true => !is_map && v.view() == View::EmptyArray,
                            false => is_map || is_int,
                        };
                        match fits {
                            true => {
                                let nothing = wrong == FROM;
                                assert!(!(found(&stop) && nothing), "{what}");
                            }
                            false => {
                                let want = match (wrong == FROM, is_map) {
                                    (true, true) => Broken::NotAMap(v.view()),
                                    (true, false) => Broken::NotAnArray(v.view()),
                                    (false, _) => Broken::Position(v.view()),
                                };
                                assert_eq!(stop, Stop::broken(want), "{what}");
                                rest_is(m, &regs, None, &[], &what);
                            }
                        }
                        counted(m, &what);
                        assert_eq!(emptied(m), Ok(()), "{what}");
                        assert_eq!(m.rest.heap.live(), 0, "{what}");
                    }
                }
            });
        }
    }
}

/// A probe that finds a freed cell stops the run as a wrong count, where it would add
/// a reference to it.
#[test]
fn a_probe_that_finds_a_freed_cell_stops() {
    let code = asks(Ins::ArrayGet {
        dst: MaybeAnyHit::new(Some(AWAY)),
        src: Src(FROM),
        index: Src(AT).into(),
        miss: miss(),
    });
    let lookup = asks(Ins::MapGet {
        dst: MaybeAnyHit::new(Some(AWAY)),
        map: Src(FROM),
        key: Src(AT).into(),
        miss: miss(),
    });
    let cut = asks(Ins::ArraySlice {
        dst: MaybeHit::new(Some(AWAY)),
        src: Arg::shared(FROM),
        start: Src(AT).into(),
        end: Src(TO).into(),
        miss: miss(),
    });
    for (code, is_map) in [(code, false), (cut, false), (lookup, true)] {
        on_a_machine(|m| {
            let heap = &mut m.rest.heap;
            let lost = a_cell(heap, 1);
            let of = match is_map {
                true => {
                    let map = map::empty(heap).expect("room");
                    heap.own(lost).expect("live");
                    Value::cell(with(heap, map, small(0), lost))
                }
                false => array::from_values(heap, &[lost, Value::NIL]).expect("room"),
            };
            let cell = lost.as_cell().expect("a cell");
            while heap.unique(cell) != Err(DeadCell) {
                heap.release(cell).expect("live");
            }
            let regs = registers(&[(FROM, of), (AT, small(0)), (TO, small(1))]);
            let stop = run_with(m, code, &regs);
            assert_eq!(stop, Stop::broken(Broken::DeadCell));
            assert_eq!(in_register(m, AWAY).bits(), Value::NIL.bits());
        });
    }
}

/// An index below 0 is in no array: not in a range of nearly all the `i64`s, which is so long
/// that the index would be in it if it were taken for a number that is never below 0, and
/// not in a tree or in a short array, which no more than 2^36 elements fit in.
#[test]
fn an_index_below_0_is_in_no_array_however_long() {
    let below = [-1i64, -2, -3, -1000, -(1 << 49), -(1 << 50)];
    for len in [None, Some(3), Some(40), Some(1200)] {
        for at in below {
            for moved in [false, true] {
                let src = Arg { reg: FROM, moved };
                let value = Arg::shared(WITH);
                let (index, miss) = (Src(AT), miss());
                let all = [
                    Ins::ArrayGet {
                        dst: MaybeAnyHit::new(Some(AWAY)),
                        src: Src(FROM),
                        index: index.into(),
                        miss,
                    },
                    Ins::ArrayGet {
                        dst: MaybeAnyHit::new(None),
                        src: Src(FROM),
                        index: index.into(),
                        miss,
                    },
                    Ins::ArraySet {
                        dst: Hit(AWAY),
                        src,
                        index: index.into(),
                        value,
                        miss,
                    },
                    Ins::ArraySlice {
                        dst: MaybeHit::new(Some(AWAY)),
                        src,
                        start: index.into(),
                        end: index.into(),
                        miss,
                    },
                    Ins::ArraySwap {
                        dst: MaybeHit::new(Some(AWAY)),
                        src,
                        first: index.into(),
                        second: index.into(),
                        miss,
                    },
                ];
                for ins in all {
                    let code = asks(ins);
                    on_a_machine(|m| {
                        let heap = &mut m.rest.heap;
                        let seven = a_cell(heap, 7);
                        let cell = seven.as_cell().expect("a cell");
                        let whole = match len {
                            Some(len) => {
                                (1..len).for_each(|_| heap.share(cell).expect("live"));
                                array::from_values(heap, &vec![seven; len]).expect("room")
                            }
                            None => {
                                heap.release(cell).expect("live");
                                array::range(heap, i64::MIN + 1, i64::MAX).expect("room")
                            }
                        };
                        let given = [
                            (FROM, whole),
                            (AT, number(heap, &BigInt::from(at))),
                            (AWAY, old_in(code, heap, AWAY)),
                            (WITH, a_cell(heap, 78)),
                        ];
                        let regs = registers(&given);
                        let made = m.rest.heap.made();
                        let stop = run_with(m, code, &regs);
                        let what = format!("{ins:?} {len:?} {at}");
                        assert!(!found(&stop), "{what}");
                        rest_is(m, &regs, None, &[], &what);
                        assert_eq!(m.rest.heap.made(), made, "{what}");
                        counted(m, &what);
                        all_given_up(m, &what);
                    });
                }
            }
        }
    }
}
