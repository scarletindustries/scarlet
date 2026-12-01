//! The edits of a map, which change one in place that they take and nothing else holds.

use super::probes::{
    a_cell, all_given_up, asks, counted, found, in_register, may_write, old_in, registers, rest_is,
    small, with,
};
use super::*;
use crate::map;

const FROM: Reg = Reg(FIRST.0);
const AT: Reg = Reg(FIRST.0 + 1);
const WITH: Reg = Reg(FIRST.0 + 2);
const AWAY: Reg = Reg(FIRST.0 + 3);

/// Key `n`, which is a string for an odd one.
fn key(heap: &mut Heap, n: usize) -> Value {
    match n % 2 {
        0 => small(n as i64),
        _ => Value::cell(heap.string(format!("k{n}").as_bytes()).expect("room")),
    }
}

/// A map of so many keys, with a value for each, which are numbers and cells by turns.
fn a_map(heap: &mut Heap, size: usize) -> (Cell, Vec<(usize, Value)>) {
    let mut all = map::empty(heap).expect("room");
    let mut entries = Vec::new();
    for n in 0..size {
        let k = key(heap, n);
        let v = match n % 3 {
            0 => small(n as i64),
            _ => a_cell(heap, n as u64),
        };
        all = with(heap, all, k, v);
        entries.push((n, v));
    }
    (all, entries)
}

/// `map` has `entries`, each with its value, and no other.
fn holds(m: &mut Machine<'_, '_>, map: Cell, entries: &[(usize, Value)], what: &str) {
    let heap = &mut m.rest.heap;
    let size = map::size(heap, map).small_int();
    assert_eq!(size, i64::try_from(entries.len()).ok(), "{what}");
    assert_eq!(map::entries(heap, map).len(), entries.len(), "{what}");
    for (n, want) in entries {
        let k = key(heap, *n);
        let got = map::get(heap, map, k).map(Value::bits);
        assert_eq!(got, Some(want.bits()), "{what}: {n}");
        if let Some(c) = k.as_cell() {
            heap.release(c).expect("live");
        }
    }
}

/// What is done to a map.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Does {
    Set,
    Delete,
}

/// An edit, and what it takes.
#[derive(Debug, Clone, Copy)]
struct Edit {
    does: Does,
    dst: Reg,
    map: Arg<Reg>,
    key: Arg<Reg>,
    value: Arg<Reg>,
}

impl Edit {
    fn ins(self) -> Ins<Reg> {
        let Edit {
            does,
            dst,
            map,
            key,
            value,
        } = self;
        let dst = Dst(dst);
        match does {
            Does::Set => Ins::MapSet {
                dst,
                map,
                key,
                value,
            },
            Does::Delete => Ins::MapDelete {
                dst,
                map,
                key: Src(key.reg).into(),
            },
        }
    }

    /// The registers it takes from.
    fn gone(self) -> Vec<Reg> {
        let all = match self.does {
            Does::Set => vec![self.map, self.key, self.value],
            Does::Delete => vec![self.map],
        };
        all.iter().filter(|a| a.moved).map(|a| a.reg).collect()
    }
}

/// Every edit whose operands are in registers of their own, and whose result goes where the loader
/// may have it.
fn all_edits() -> Vec<Edit> {
    let mut all = Vec::new();
    for dst in [FROM, AT, WITH, AWAY] {
        for bits in 0..8u8 {
            let [map, key, value] = [(FROM, 1), (AT, 2), (WITH, 4)].map(|(reg, bit)| Arg {
                reg,
                moved: bits & bit != 0,
            });
            for does in [Does::Set, Does::Delete] {
                let edit = Edit {
                    does,
                    dst,
                    map,
                    key,
                    value,
                };
                if dst == AWAY || may_write(asks(edit.ins()), dst) {
                    all.push(edit);
                }
            }
        }
    }
    all
}

/// What else holds the map.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Held {
    Not,
    /// A global does.
    Map,
    /// A global holds another map of the same nodes.
    Nodes,
}

/// The map that the global holds, if one does.
fn hold_also(m: &mut Machine<'_, '_>, map: Cell, held: Held) -> Option<Cell> {
    let heap = &mut m.rest.heap;
    let other = match held {
        Held::Not => return None,
        Held::Map => {
            heap.share(map).expect("live");
            map
        }
        Held::Nodes => {
            // A set of what is there copies the way to it alone.
            let k = key(heap, 0);
            let v = map::get(heap, map, k).expect("a key of every map of one or more");
            heap.own(v).expect("live");
            map::set(heap, map, k, v).expect("room")
        }
    };
    m.rest.globals.push(Value::cell(other));
    Some(other)
}

/// An edit of a map of `size` at key `n`, which has room for `more` words when that is said.
/// Says whether there was room.
fn edited(edit: Edit, size: usize, n: usize, held: Held, more: Option<usize>) -> bool {
    let what = format!("{edit:?} of {size} at {n}, {held:?}, {more:?}");
    let code = asks(edit.ins());
    let mut room = false;
    on_a_machine(|m| {
        m.rest.heap = Heap::new(code.ctors.clone(), code.frozen.clone());
        m.rest.globals = Vec::new();
        let heap = &mut m.rest.heap;
        let (from, before) = a_map(heap, size);
        let (k, v, old) = (key(heap, n), a_cell(heap, 99), old_in(code, heap, AWAY));
        let other = hold_also(m, from, held);
        let regs = registers(&[(FROM, Value::cell(from)), (AT, k), (WITH, v), (AWAY, old)]);
        let mut after = before.clone();
        after.retain(|(at, _)| *at != n);
        if edit.does == Does::Set {
            after.push((n, v));
        }
        let heap = &mut m.rest.heap;
        let words = heap.data(from).len();
        let spare = map::Sole::spare(heap, from);
        let made = heap.made();
        if let Some(more) = more {
            let limit = heap.words_used() + more;
            heap.limit_to(limit);
        }
        let stop = run_with(m, code, &regs);
        m.rest.heap.limit_to(usize::MAX);
        let made = m.rest.heap.made() - made;
        if stop == Stop::HeapFull {
            assert!(more.is_some(), "{what}");
            // The map is where it was, and what else was taken has been given up.
            let mut gone = edit.gone();
            gone.retain(|r| *r != FROM);
            forget(m, &gone);
            rest_is(m, &regs, None, &gone, &what);
        } else {
            room = true;
            assert!(found(&stop), "{what}: {stop:?}");
            let got = in_register(m, edit.dst).as_cell().expect("a map");
            holds(m, got, &after, &what);
            rest_is(m, &regs, Some(edit.dst), &edit.gone(), &what);
            let alone = edit.map.moved && held != Held::Map;
            let there = before.iter().any(|(at, _)| *at == n);
            let same = alone || (edit.does == Does::Delete && !there);
            // One that is too small for what it is to hold has moved to a bigger cell. An entry
            // takes two words, and one that comes up takes one more than the child did.
            let small = spare < if edit.does == Does::Set { 2 } else { 1 };
            let moved = got != from && m.rest.heap.data(got).len() > words;
            assert!((got == from) == same || alone && small && moved, "{what}");
            // The nodes were edited in place too, and have room.
            if alone && held == Held::Not && there {
                assert_eq!(made, 0, "{what}");
            }
        }
        if let Some(other) = other {
            holds(m, other, &before, &what);
        }
        counted(m, &what);
        all_given_up(m, &what);
    });
    room
}

/// Every edit with every operand taken or not, and the result over each of them and over
/// none, gives the map that it should, and leaves what else holds it as it was. One that it
/// takes and nothing else holds is the same cell after, or a bigger one.
#[test]
fn an_edit_takes_what_it_says_and_gives_the_new_map() {
    let mut ran = 0;
    for edit in all_edits() {
        for size in [0usize, 1, 2, 6, 33, 90] {
            for n in [0, 1, size.saturating_sub(1), size, size + 1] {
                for held in [Held::Not, Held::Map, Held::Nodes] {
                    if held == Held::Nodes && size == 0 {
                        continue;
                    }
                    assert!(edited(edit, size, n, held, None));
                    ran += 1;
                }
            }
        }
    }
    assert!(ran > 3000, "{ran}");
}

/// An edit that the heap has no room for stops the run wherever that is found. Nothing that it
/// made or was given is left, and what else holds the map is as it was.
#[test]
fn an_edit_at_the_limit_leaves_nothing_behind() {
    let mut full = 0;
    for edit in all_edits() {
        for size in [0usize, 1, 6, 33] {
            for n in [0, 1, size, size + 1] {
                for held in [Held::Not, Held::Map, Held::Nodes] {
                    if held == Held::Nodes && size == 0 {
                        continue;
                    }
                    let mut more = 0;
                    while !edited(edit, size, n, held, Some(more)) {
                        full += 1;
                        // Every word near the first, and then some.
                        more += if more < 12 { 1 } else { 7 };
                        assert!(more < 2000, "{edit:?}");
                    }
                }
            }
        }
    }
    assert!(full > 3000, "{full}");
}

/// Run `ins` on a map of three, one of its keys and a cell, and look at what comes of it.
fn on_three(ins: Ins<Reg>, check: impl FnOnce(&mut Machine<'_, '_>, Cell, Stop)) {
    let code = asks(ins);
    on_a_machine(|m| {
        m.rest.heap = Heap::new(code.ctors.clone(), code.frozen.clone());
        m.rest.globals = Vec::new();
        let heap = &mut m.rest.heap;
        let (from, _) = a_map(heap, 3);
        let regs = registers(&[
            (FROM, Value::cell(from)),
            (AT, key(heap, 1)),
            (WITH, a_cell(heap, 9)),
        ]);
        let stop = run_with(m, code, &regs);
        check(m, from, stop);
    });
}

/// A map that is its own key or value, or both, is not taken as a map, and is the key or the
/// value as it was. What is one register for two operands is counted for each.
#[test]
fn a_map_may_be_its_own_key_and_value() {
    let (share, take) = (Arg::shared, Arg::moved);
    let mut ran = 0;
    for dst in [FROM, AT, WITH, AWAY] {
        for (map, key, value) in [
            (share(FROM), share(FROM), take(FROM)),
            (share(FROM), share(FROM), share(FROM)),
            (share(FROM), take(FROM), take(WITH)),
            (share(FROM), take(FROM), share(WITH)),
            (share(FROM), share(AT), take(FROM)),
            (share(FROM), take(AT), take(FROM)),
            (take(FROM), share(AT), take(AT)),
            (take(FROM), share(AT), share(AT)),
            (share(FROM), share(WITH), take(WITH)),
        ] {
            let what = format!("{dst:?} {map:?} {key:?} {value:?}");
            let dst = Dst(dst);
            let ins = Ins::MapSet {
                dst,
                map,
                key,
                value,
            };
            if dst.0 != AWAY && !may_write(asks(ins), dst.0) {
                continue;
            }
            ran += 1;
            on_three(ins, |m, from, stop| {
                assert!(found(&stop), "{what}: {stop:?}");
                let got = in_register(m, dst.0).as_cell().expect("a map");
                let new = [FROM, WITH].contains(&key.reg);
                let size = if new { 4 } else { 3 };
                let got_size = map::size(&m.rest.heap, got).small_int();
                assert_eq!(got_size, Some(size), "{what}");
                assert_eq!(got == from, map.moved, "{what}");
                if [key.reg, value.reg].contains(&FROM) {
                    let entries = map::entries(&m.rest.heap, got);
                    let own = |v: &Value| v.bits() == Value::cell(from).bits();
                    let keys = entries.iter().filter(|(k, _)| own(k)).count();
                    let values = entries.iter().filter(|(_, v)| own(v)).count();
                    assert_eq!(keys, usize::from(key.reg == FROM), "{what}");
                    assert_eq!(values, usize::from(value.reg == FROM), "{what}");
                }
                counted(m, &what);
                all_given_up(m, &what);
            });
        }
        // A map is not among its own keys.
        let ins = Ins::MapDelete {
            dst: Dst(dst),
            map: Arg::shared(FROM),
            key: Src(FROM).into(),
        };
        if dst != AWAY && !may_write(asks(ins), dst) {
            continue;
        }
        on_three(ins, |m, from, stop| {
            assert!(found(&stop), "{stop:?}");
            let got = in_register(m, dst).as_cell().expect("a map");
            assert_eq!(got, from);
            counted(m, "a map without itself");
            all_given_up(m, "a map without itself");
        });
    }
    assert!(ran > 15, "{ran}");
}

/// What is no map stops the run, and so does a map that was freed. Nothing is made, and what
/// the edit was to take is where it was.
#[test]
fn an_edit_of_what_is_no_map_stops_the_run() {
    for edit in all_edits() {
        let code = asks(edit.ins());
        for freed in [false, true] {
            on_a_machine(|m| {
                m.rest.heap = Heap::new(code.ctors.clone(), code.frozen.clone());
                m.rest.globals = Vec::new();
                let heap = &mut m.rest.heap;
                let of = match freed {
                    true => {
                        let (all, _) = a_map(heap, 3);
                        heap.release(all).expect("live");
                        Value::cell(all)
                    }
                    false => a_cell(heap, 3),
                };
                let (k, v) = (a_cell(heap, 4), a_cell(heap, 5));
                let regs = registers(&[(FROM, of), (AT, k), (WITH, v)]);
                let made = heap.made();
                let stop = run_with(m, code, &regs);
                let want = Stop::broken(Broken::NotAMap(of.view()));
                assert_eq!(stop, want, "{edit:?}");
                assert_eq!(m.rest.heap.made(), made);
                rest_is(m, &regs, None, &[], "no map");
                if freed {
                    m.stack[usize::from(FROM.0)] = Value::NIL;
                }
                counted(m, "no map");
                all_given_up(m, "no map");
            });
        }
    }
}

/// A key or a value that was freed and is shared stops the run. The other of the two has not
/// been lost.
#[test]
fn an_edit_with_a_freed_operand_stops_the_run() {
    for (key_freed, other_moved, held) in [
        (true, true, false),
        (true, false, true),
        (false, true, false),
        (false, false, false),
        (false, true, true),
    ] {
        let ins = Ins::MapSet {
            dst: Dst(AWAY),
            map: Arg {
                reg: FROM,
                moved: !held,
            },
            key: Arg {
                reg: AT,
                moved: !key_freed && other_moved,
            },
            value: Arg {
                reg: WITH,
                moved: key_freed && other_moved,
            },
        };
        let code = asks(ins);
        on_a_machine(|m| {
            m.rest.heap = Heap::new(code.ctors.clone(), code.frozen.clone());
            m.rest.globals = Vec::new();
            let heap = &mut m.rest.heap;
            let (all, before) = a_map(heap, 3);
            let (k, v) = (a_cell(heap, 4), a_cell(heap, 5));
            let lost = if key_freed { k } else { v };
            heap.release(lost.as_cell().expect("a cell")).expect("live");
            let regs = registers(&[(FROM, Value::cell(all)), (AT, k), (WITH, v)]);
            let stop = run_with(m, code, &regs);
            assert_eq!(stop, Stop::broken(Broken::DeadCell), "{ins:?}");
            holds(m, all, &before, "as it was");
            let gone = if key_freed { AT } else { WITH };
            // The key is taken first.
            if other_moved && !key_freed {
                forget(m, &[AT]);
            }
            m.stack[usize::from(gone.0)] = Value::NIL;
            counted(m, "a freed operand");
            all_given_up(m, "a freed operand");
        });
    }
}
