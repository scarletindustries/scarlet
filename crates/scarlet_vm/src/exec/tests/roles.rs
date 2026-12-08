//! What each instruction does with the registers it names, held against what its fields say of
//! them (`Role`).
//!
//! Programs run one instruction at a time, each in a copy of the program in which every other
//! instruction stops the run. So the registers are there to be looked at in front of it and behind
//! it. One that the instruction only looks at is as it was, one that it takes a cell from or gives
//! one up has what nothing may read, and one that it does not name is as it was. And the heap is
//! checked against what the loader says is held there: a reference that the instruction added or
//! gave up, and does not say so, makes some count wrong.
//!
//! The same programs run again with a cell of another's in every register that the loader says is
//! stale, in front of each instruction: those that a frame starts with, those that a value was
//! moved out of, and those that a callee left. What reads one as a value prints something else,
//! and what takes a reference to it or gives one up makes its count wrong.

use std::cell::Cell as Switch;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::sig::Fake;
use super::*;
use crate::code::{Leaves, Lists, Slot};

/// A program that is run a step at a time.
struct Steps<'f> {
    real: &'static Checked,
    /// The program, with every instruction one that stops the run.
    blank: Checked,
    stops: WhyId,
    host: Fake<'f>,
    stack: Vec<Value>,
    globals: Vec<Value>,
    env: Option<Cell>,
    heap: Heap,
    /// What is put in every stale register.
    ghost: Option<Value>,
}

/// What stops the run where an instruction is left out.
fn left_out() -> Stop {
    Stop::missing(Missing::Printing)
}

impl<'f> Steps<'f> {
    /// `load` gives the program, the same each time.
    fn new(load: &dyn Fn() -> Checked, host: Fake<'f>) -> Steps<'f> {
        let real: &'static Checked = Box::leak(Box::new(load()));
        let mut blank = load();
        let stops = blank.add_why(Why::Missing(Missing::Printing));
        blank.ins_mut().fill(Ins::Bad { why: stops });
        Steps {
            real,
            blank,
            stops,
            host,
            stack: Vec::new(),
            globals: vec![Value::NIL; real.globals as usize],
            env: None,
            heap: Heap::new(real.ctors.clone(), real.frozen.clone()),
            ghost: None,
        }
    }

    /// The same, with a cell that one more global holds in every stale register.
    fn haunted(load: &dyn Fn() -> Checked, host: Fake<'f>) -> Steps<'f> {
        let mut steps = Steps::new(load, host);
        let ghost = steps.heap.string(b"a ghost").expect("room");
        steps.ghost = Some(Value::cell(ghost));
        steps.globals.extend(steps.ghost);
        steps
    }

    /// Do something with the stack and the rest of the run of `code`.
    fn with<T>(
        code: &Checked,
        (stack, globals, env, heap): (
            &mut Vec<Value>,
            &mut Vec<Value>,
            &mut Option<Cell>,
            &mut Heap,
        ),
        host: &mut Fake<'f>,
        does: impl FnOnce(&mut [Value], &mut Rest<'_, '_>) -> T,
    ) -> T {
        let mut rest = Rest {
            code,
            tables: &code.lists.tables,
            starts: &code.starts,
            host,
            globals: std::mem::take(globals),
            env: env.take(),
            ran: Vec::new(),
            heap: std::mem::take(heap),
        };
        let done = does(stack, &mut rest);
        *globals = std::mem::take(&mut rest.globals);
        *env = rest.env.take();
        *heap = std::mem::take(&mut rest.heap);
        done
    }

    /// Have room for any call from `at`, and for the slots there.
    fn make_room(&mut self, at: At) {
        let room = at.base as usize + 2 * WINDOW + self.slots(at);
        self.stack.resize(room, self.ghost.unwrap_or(Value::POISON));
    }

    /// Run the instruction at `at`, and give where the run goes on.
    fn step(&mut self, at: At) -> Result<At, Stop> {
        self.blank.ins_mut()[at.pc] = self.real.ins[at.pc];
        // A return of parts reads where they go in the call it returns to.
        let returns = matches!(
            self.real.ins[at.pc],
            Ins::RetParts { .. } | Ins::RetPartsWide { .. }
        );
        let call = returns
            .then(|| frame::caller(&self.stack, at.base))
            .flatten();
        if let Some(call) = &call {
            self.blank.ins_mut()[call.pc] = self.real.ins[call.pc];
        }
        let of = (
            &mut self.stack,
            &mut self.globals,
            &mut self.env,
            &mut self.heap,
        );
        // The loop leaves a move to a slot or from one to the machine.
        let ins = &self.real.ins[at.pc];
        let ran = Steps::with(&self.blank, of, &mut self.host, |stack, rest| {
            match steps(stack, rest, at) {
                Ok(Pause::Aside { after, own }) => {
                    assert_eq!((after.pc, after.base), (at.pc + 1, at.base));
                    let next = match parts_aside(stack, rest, after, own) {
                        Some(next) => next?,
                        None => {
                            move_slot(stack, at.base, ins)
                                .flatten()
                                .expect("it has room");
                            after
                        }
                    };
                    Err(Halted::at(
                        At {
                            pc: next.pc + 1,
                            base: next.base,
                        },
                        left_out(),
                    ))
                }
                ran => ran,
            }
        });
        self.blank.ins_mut()[at.pc] = Ins::Bad { why: self.stops };
        if let Some(call) = call {
            self.blank.ins_mut()[call.pc] = Ins::Bad { why: self.stops };
        }
        match ran {
            Err(Halted {
                stop,
                after: Some(after),
            }) if stop == left_out() => {
                let next = At {
                    pc: after.pc - 1,
                    base: after.base,
                };
                let calls = next.base > at.base;
                // A jump takes nothing, and a frame that has ended holds nothing.
                let ins = &self.real.ins[at.pc];
                if calls || next.pc == at.pc + 1 && !ins.ends_frame() {
                    forget_taken(&mut self.stack, at, self.real, !calls);
                }
                Ok(next)
            }
            Err(halted) => Err(halted.stop),
            Ok(_) => panic!("the run goes on"),
        }
    }

    /// How many slots the frame at `at` has.
    fn slots(&self, at: At) -> usize {
        let of = self.real.function_at(at.pc);
        of.map_or(0, |entry| frame::slots(entry.own))
    }

    /// Check the heap in front of the instruction at `at`.
    fn audit(&mut self, at: At) -> Result<(), Stop> {
        let after = At {
            pc: at.pc + 1,
            base: at.base,
        };
        let of = (
            &mut self.stack,
            &mut self.globals,
            &mut self.env,
            &mut self.heap,
        );
        Steps::with(self.real, of, &mut self.host, |stack, rest| {
            check_running(stack, rest, after)
        })?;
        // The audit has found those that are stale.
        if let Some(ghost) = self.ghost {
            let stale = self.stack.iter_mut();
            let stale = stale.filter(|v| v.bits() == Value::POISON.bits());
            stale.for_each(|v| *v = ghost);
        }
        Ok(())
    }

    /// Run `entry` for as long as `steps` lasts, and give its result. Each kind of instruction that
    /// runs is added to `seen`, and each role of a cell's register.
    fn call(
        &mut self,
        entry: &Entry,
        steps: &mut usize,
        seen: &mut Seen,
    ) -> Result<Option<Value>, Stop> {
        self.stack
            .resize(WINDOW, self.ghost.unwrap_or(Value::POISON));
        let link = Link::new(0, Back::new(Room(0), Dst(RESULT)));
        window(&mut self.stack, 0).expect("a window").start(link);
        let mut at = At {
            pc: entry.pc.index(),
            base: 0,
        };
        // The first instruction is the one that ends a run.
        while at.pc > 0 {
            // Each audit is of the whole heap.
            let long = self.heap.words_used() > 4000;
            let Some(left) = steps.checked_sub(1).filter(|_| !long) else {
                return Ok(None);
            };
            *steps = left;
            let ins = self.real.ins[at.pc];
            // The frame and the one that called it.
            let under = frame::caller(&self.stack, at.base).map_or(0, |caller| caller.base);
            let from = under as usize;
            self.make_room(at);
            let before = self.stack[from..].to_vec();
            let next = self.step(at)?;
            seen.ops.insert(ins.op().name());
            // A return of parts writes where the call in front of where it goes on says.
            let call = self.real.ins[next.pc.saturating_sub(1)];
            let moved = Moved {
                ins,
                call,
                slots: self.slots(at),
                lists: &self.real.lists,
                at,
                next,
                from,
            };
            moved.check(&before, &self.stack[from..], seen);
            // At a call the loader says what is held once that has begun.
            let follows = &self.real.ins[next.pc];
            let calls = follows.frame().is_some() && !follows.ends_frame();
            if next.pc > 0 && !calls {
                let what = || format!("{ins:?} at {} of {}", at.pc, entry.name);
                self.audit(next)
                    .unwrap_or_else(|why| panic!("{}: {why:?}", what()));
            }
            at = next;
        }
        let result = usize::from(RESULT.0);
        Ok(Some(self.stack[result]))
    }

    /// Run the whole program, or as much of it as `steps` lasts for.
    fn run(&mut self, mut steps: usize, seen: &mut Seen) -> Result<(), Stop> {
        let real = self.real;
        let main = real.main.and_then(|main| real.funcs.get(main));
        for entry in real.toplevels.iter().chain(main) {
            let Some(v) = self.call(entry, &mut steps, seen)? else {
                return Ok(());
            };
            if let Some(cell) = v.as_cell() {
                self.heap.release(cell).expect("a live cell");
            }
        }
        Ok(())
    }
}

/// What was seen of the instructions.
#[derive(Default)]
struct Seen {
    ops: BTreeSet<&'static str>,
    /// Each role that a register with a cell had.
    roles: BTreeSet<String>,
    /// The kinds of instruction that wrote over a cell and gave it up, and those that gave up a big
    /// Int that they looked at.
    over: BTreeSet<&'static str>,
    ended: BTreeSet<&'static str>,
}

/// An instruction that ran.
struct Moved<'a> {
    ins: Ins<Reg>,
    /// The instruction in front of where the run went on.
    call: Ins<Reg>,
    /// How many slots the frame has that it ran in.
    slots: usize,
    lists: &'a Lists<Reg>,
    at: At,
    next: At,
    /// Where the registers that are looked at start.
    from: usize,
}

impl Moved<'_> {
    /// Check the registers of the frame that ran it, and of the one that it went back to.
    fn check(&self, before: &[Value], after: &[Value], seen: &mut Seen) {
        let start = self.at.base as usize - self.from;
        // A callee's frame is where this one ends. What a tail call leaves is the callee's.
        let entered = self.next.base > self.at.base;
        let own = match self.ins.frame() {
            Some(own) if entered => own.len(),
            Some(_) | None => WINDOW,
        };
        if self.ins.ends_frame() {
            return self.check_caller(before, after);
        }
        if matches!(self.ins, Ins::Enter { .. }) {
            assert_eq!(bits(before), bits(after), "{:?}", self.ins);
            return;
        }
        self.check_slots(before, after);
        let jumped = !entered && self.next.pc != self.at.pc + 1;
        // Where this one jumps it does what the others do where they go on.
        let jumped = jumped != matches!(self.ins, Ins::ArrayNext { .. });
        let mut roles: BTreeMap<usize, Vec<_>> = BTreeMap::new();
        self.ins.operands(self.lists, &mut |r, role| {
            let of = roles.entry(usize::from(r.0)).or_default();
            of.push((role, format!("{role:?}")));
        });
        for r in 0..own {
            let (was, is) = (before[start + r], after[start + r]);
            let none = Vec::new();
            let roles = roles.get(&r).unwrap_or(&none);
            if was.as_cell().is_some() {
                for (_, name) in roles {
                    seen.roles.insert(name.clone());
                    let kind = self.ins.op().name();
                    if name.ends_with("over: true }") {
                        seen.over.insert(kind);
                    } else if name.starts_with("End") {
                        seen.ended.insert(kind);
                    }
                }
            }
            // A call writes its result when it returns, and a probe that misses writes nothing.
            let writes = roles.iter().any(|(role, name)| {
                let not_yet = entered || jumped && name.starts_with("WriteOnHit");
                role.writes() && !not_yet
            });
            if writes {
                continue;
            }
            let gives = roles.iter().any(|(role, name)| match jumped {
                // A probe that misses takes nothing.
                true => ["End(Every)", "End(Jumping)"].contains(&name.as_str()),
                false => role.gives_away(),
            });
            let names: Vec<&String> = roles.iter().map(|(_, name)| name).collect();
            let what = format!("{:?}, r{r} is {names:?}", self.ins);
            let ends = roles.iter().any(|(_, name)| name.starts_with("End"));
            match (gives && was.as_cell().is_some(), ends) {
                (true, true) => assert!(is.as_cell().is_none(), "{what}"),
                (true, false) => assert_eq!(is.bits(), Value::POISON.bits(), "{what}"),
                (false, _) => assert_eq!(was.bits(), is.bits(), "{what}"),
            }
        }
        assert_eq!(
            bits(&before[..start]),
            bits(&after[..start]),
            "{:?}",
            self.ins
        );
    }

    /// A slot has what was in the register that was moved there, a register has what was in the slot
    /// that it was moved from, which has nothing then unless it lent that, and every other slot is
    /// as it was.
    fn check_slots(&self, before: &[Value], after: &[Value]) {
        let start = self.at.base as usize - self.from;
        let place = |slot: Slot| start + WINDOW + usize::from(slot.0);
        let mut want: Vec<Value> = before.to_vec();
        if let Ins::Spill { to, src, .. } = self.ins {
            want[place(to)] = before[start + usize::from(src.0.0)];
        }
        if let Ins::Unspill {
            dst, from, leaves, ..
        } = self.ins
        {
            let was = before[place(from)];
            assert_eq!(after[start + usize::from(dst.0.0)].bits(), was.bits());
            if leaves == Leaves::Nothing && was.as_cell().is_some() {
                want[place(from)] = Value::POISON;
            }
        }
        let slots = start + WINDOW..start + WINDOW + self.slots;
        let what = &self.ins;
        assert_eq!(bits(&want[slots.clone()]), bits(&after[slots]), "{what:?}");
    }

    /// Nothing of the frame under the one that ended has changed, but for the register that its
    /// result goes to.
    fn check_caller(&self, before: &[Value], after: &[Value]) {
        let start = self.at.base as usize - self.from;
        let returned = self.next.base < self.at.base;
        // The caller may go on at the same instruction, which then runs for it too.
        if returned && self.next.base as usize != self.from {
            return;
        }
        let mut stack = before.to_vec();
        let win = window(&mut stack, self.at.base - self.from as u32);
        let mut to = vec![usize::from(win.expect("a window").link().dst().0.0)];
        if matches!(self.ins, Ins::RetParts { .. } | Ins::RetPartsWide { .. }) {
            let mut written = Vec::new();
            self.call.operands(self.lists, &mut |r, role| {
                if role.writes() {
                    written.push(usize::from(r.0));
                }
            });
            to = written;
        }
        for at in (0..start).filter(|at| !returned || !to.contains(at)) {
            assert_eq!(before[at].bits(), after[at].bits(), "{:?} {at}", self.ins);
        }
    }
}

fn bits(values: &[Value]) -> Vec<u64> {
    let longest = values
        .iter()
        .rposition(|v| v.bits() != Value::POISON.bits());
    let values = &values[..longest.map_or(0, |last| last + 1)];
    values.iter().map(|v| v.bits()).collect()
}

/// Programs of the kinds of instruction that the others have not.
const MORE: &str = r#"import scarlet/array
import scarlet/binary
import scarlet/internal
import scarlet/map
import scarlet/string

type Wide {
	a Int
	b String
	c String
	d String
	e Int
}

type Long {
	a Int
	b Int
	c Int
	d Int
	e Int
	f Int
	g Int
	h Int
	i String
	j Int
	k Int
	l Int
	m Int
	o Int
}

type Pair {
	a String
	b String
}

fn never(f b) a {
	never(f)
}

fn ints(a Int, b Int) Array(Bool) {
	if 1 == 2 {
		never(ints)
	} else {
		[a != b, a <= b, a != 3, a <= 3, a >= 3]
	}
}

fn int_tests(a Int, b Int) Int {
	if 1 == 2 {
		never(int_tests)
	} else {
		x = if a != b { 1 } else { 2 }
		y = if a <= b { 1 } else { 2 }
		z = if a >= 4 { 1 } else { 2 }
		w = if a != 4 { 1 } else { 2 }
		v = if a <= 4 { 1 } else { 2 }
		x + y + z + w + v
	}
}

fn floats(a Float, b Float) Array(Float) {
	if 1 == 2 {
		never(floats)
	} else {
		[a + b, a - b, a / b, 1.5 - a, 1.5 / a, -a]
	}
}

fn compared(a Float, b Float) Array(Bool) {
	if 1 == 2 {
		never(compared)
	} else {
		[a < b, a <= b, a < 2.5, a <= 2.5, a >= 2.5]
	}
}

fn float_tests(a Float, b Float) Int {
	if 1 == 2 {
		never(float_tests)
	} else {
		x = if a < b { 1 } else { 2 }
		y = if a <= b { 1 } else { 2 }
		z = if a >= 2.5 { 1 } else { 2 }
		w = match a {
			1.5 -> 3
			_ -> 4
		}
		x + y + z + w
	}
}

fn far(n Int) String {
	if 1 == 2 {
		never(far)
	} else {
		match n {
			1 -> "one"
			100007 -> "n1"
			200007 -> "n2"
			300007 -> "n3"
			400007 -> "n4"
			500007 -> "n5"
			600007 -> "n6"
			700007 -> "n7"
			800007 -> "n8"
			900007 -> "n9"
			1000007 -> "n10"
			1100007 -> "n11"
			1200007 -> "n12"
			1300007 -> "n13"
			70000 -> "some"
			5000000 -> "more"
			90000000 -> "many"
			-70000 -> "less"
			-5000000 -> "fewer"
			800000000 -> "most"
			-90000000 -> "least"
			_ -> "other"
		}
	}
}

fn long(xs Array(String)) Int {
	if 1 == 2 {
		never(long)
	} else {
		n = match xs {
			[_, _] -> 2
			_ -> 0
		}
		match xs {
			[a, b, c, d, e, f, ..rest] ->
				string::length(a + b + c + d + e + f) + array::length(rest)
			_ -> n
		}
	}
}

fn kept(x a) a {
	if 1 == 2 {
		never(kept)
	} else {
		x
	}
}

fn tuples(s String) String {
	if 1 == 2 {
		never(tuples)
	} else {
		ts = kept([(s, s, s, s, s, s, s, s, s)])
		match ts {
			[t, ..] -> t.0 + t.8
			[] -> "${ts}"
		}
	}
}

fn spread(s String, n Int) (String, Int, Int, Int, Int) {
	if n == 0 {
		(s, n, n + 1, n + 2, n + 3)
	} else {
		spread(s, n - 1)
	}
}

fn spread_tests(s String) String {
	if 1 == 2 {
		never(spread_tests)
	} else {
		t = spread(s, 3)
		t.0 + "${t.1 + t.2 + t.3 + t.4}"
	}
}

fn bits(n Int) Binary {
	if 1 == 2 {
		never(bits)
	} else {
		<<n:8, n:8, n:8, n:8, n:8, n:8, n:8, n:8, n:8, n:8>>
	}
}

fn sets(w Wide, l Long, s String) (Wide, Long) {
	if 1 == 2 {
		never(sets)
	} else {
		(Wide(..w, b: s, c: s, d: s), Long(..l, a: 5, b: 6, i: s, o: 9))
	}
}

fn turns(a String, b String, c String, n Int) String {
	if n == 0 {
		a + b + c
	} else {
		turns(b, a, c, n - 1)
	}
}

fn three(a String, b String, c String, n Int) String {
	if n == 0 {
		a + b + c
	} else {
		three(b, c, a, n - 1)
	}
}

fn drops(p Pair, q Pair, n Int) String {
	a = p.a + "x"
	b = p.b + "y"
	c = q.a + "z"
	d = q.b + "w"
	e = q.b + "v"
	f = q.b + "u"
	if string::length(a + b + c + d + e + f) == n {
		a + b + c + d + e + f
	} else {
		drops_then(n, a)
	}
}

fn drops_then(n Int, s String) String {
	if n == 100 {
		s
	} else {
		drops(Pair(s, "b"), Pair("c", s), 100)
	}
}

fn by_value(f fn(Int, Int, Int, Int, Int, Int, String) String, s String) String {
	if 1 == 2 {
		never(by_value)
	} else {
		f(1, 2, 3, 4, 5, 6, s)
	}
}

fn by_three(f fn(String, Int, String) String, s String, n Int) String {
	if n == 0 {
		f(s, 1, s)
	} else {
		f(s, n, "a") + by_three(f, s, n - 1)
	}
}

fn fixed(k String) fn(Int) String {
	if 1 == 2 {
		never(fixed)
	} else {
		go = fn(n Int) if n == 0 {
			k
		} else {
			pass(go, n)
		}
		go
	}
}

fn pass(f fn(Int) String, n Int) String {
	if 1 == 2 {
		never(pass)
	} else {
		f(n - 1) + "."
	}
}

fn flip(x) {
	if 1 == 2 {
		never(flip)
	} else {
		-x
	}
}

fn asks(xs Array(Int), n Int) Int {
	if 1 == 2 {
		never(asks)
	} else {
		a = xs[big(n)] or 4
		b = array::length(array::put(xs, big(n), 5))
		c = array::length(xs[big(n)..big(n)] or [9])
		d = binary::byte_at(<<7, 8>>, big(n))
		m = map::set(map::new(), 1, 6)
		e = map::get(m, big(n)) or 7
		f = map::size(map::delete(m, big(n)))
		g = array::length(array::swap(xs, big(n), big(n)))
		a + b + c + d + e + f + g
	}
}

fn more_than(xs Array(String), s String) Int {
	if 1 == 2 {
		never(more_than)
	} else {
		match [..xs, s] {
			[] -> 1
			[_] -> 2
			[_, _] -> 5
			[_, _, _] -> 3
			_ -> 4
		}
	}
}

fn big(n Int) Int {
	if 1 == 2 {
		never(big)
	} else {
		n * 2251799813685248
	}
}

fn big_tests(a Int, b Int, s String) String {
	if 1 == 2 {
		never(big_tests)
	} else {
		if a < b {
			s + "${a}"
		} else {
			if b != 5 {
				s + "${b}"
			} else {
				s
			}
		}
	}
}

fn deep(n Int) Int {
	if n == 0 {
		internal::stack_depth()
	} else {
		deep(n - 1) + 0
	}
}

type Chain {
	End
	Link(text String, next Chain)
}

fn chain(s String, n Int, next Chain) Chain {
	if n == 0 {
		next
	} else {
		chain(s, n - 1, Link(s, next))
	}
}

fn last(c Chain, text String) String {
	match c {
		Link(text, next) -> last(next, text)
		End -> text
	}
}

const names = ["a", "b"]

fn joined(xs Array(String), text String) String {
	match xs {
		[x, ..rest] -> joined(rest, x)
		[] -> text
	}
}

pub fn main() {
	s = "${1 + 2} of them"
	println(last(chain(s, 3, End), s))
	println(joined([s, "a", s + "b"], s))
	println(names[1] or s)
	println([..names, s])
	println(ints(3, 4))
	println(int_tests(3, 4) + int_tests(5, 5))
	println(floats(1.5, 2.5))
	println(compared(1.5, 2.5))
	println(float_tests(1.5, 2.5) + float_tests(2.5, 2.5))
	println(far(70000) + far(3))
	println(long([s, s]) + long([s, s, s, s, s, s, s]))
	println(tuples(s))
	println(spread_tests(s))
	println(bits(7))
	println(sets(Wide(1, s, s, s, 2), Long(1, 2, 3, 4, 5, 6, 7, 8, s, 9, 1, 2, 3, 4), s))
	println(turns(s, s + "a", s + "b", 5))
	println(three(s, s + "a", s + "b", 5))
	println(drops(Pair(s, s), Pair(s, s), 7))
	println(by_value(fn(a, b, c, d, e, f, t) "${a + b + c + d + e + f}${t}${s}", s))
	println(by_three(fn(a, n, b) "${a}${n}${b}${s}", s, 2))
	println(fixed(s)(3))
	println(deep(3))
	println(flip(s |> string::length))
	println(flip(big(3)))
	println(more_than(["a", s], s))
	println(asks([1, 2], 1))
	println(big_tests(big(1), big(2), s) + big_tests(big(2), big(1), s))
	println(big_tests(big(2), 5, s))
}
"#;

/// The kinds that no function of a program is made of.
const NO_PROGRAMS: [&str; 5] = ["Halt", "Count", "Audit", "AuditMade", "Bad"];

#[test]
fn each_instruction_does_to_its_registers_what_it_says() {
    let mut seen = Seen::default();
    let mut programs = 0;
    let mut run = |src: &str, steps: usize, seen: &mut Seen| {
        let result = scarlet_core::compile::compile_text(src, None);
        let Some(program) = result.into_runnable() else {
            return;
        };
        let (fails, missed) = (Switch::new(false), Switch::new(false));
        let mut ran = Vec::new();
        let plain = || Checked::mapped(&program);
        // With nothing in a register but where it is named.
        let in_slots = || Checked::mapped_in_slots(&program);
        for (haunted, load) in [
            (false, &plain as &dyn Fn() -> Checked),
            (true, &plain),
            (false, &in_slots),
            (true, &in_slots),
        ] {
            let host = Fake::new(&fails, &missed);
            let mut run = match haunted {
                true => Steps::haunted(load, host),
                false => Steps::new(load, host),
            };
            let end = run.run(steps, seen);
            if let Err(stop) = &end {
                assert!(
                    matches!(stop, Stop::NotBuiltYet(_) | Stop::HeapFull),
                    "{stop:?} of {src}"
                );
            }
            if let Some(ghost) = run.ghost.and_then(Value::as_cell) {
                assert_eq!(run.heap.held_by(ghost), Some(1));
                assert_eq!(run.heap.discard(ghost), Ok(()));
            }
            let words: Vec<u64> = run.globals[..run.real.globals as usize]
                .iter()
                .map(|v| v.as_cell().map_or(v.bits(), |_| 0))
                .collect();
            let printed = run.host.printed;
            ran.push((end, words, run.heap.live(), printed));
        }
        // A stale register's word changes nothing.
        assert_eq!(ran[0], ran[1], "{src}");
        assert_eq!(ran[2], ran[3], "{src}");
        programs += 1;
    };
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for dir in ["examples", "crates/scarlet/tests/programs"] {
        let all = std::fs::read_dir(root.join(dir)).expect("a directory");
        for file in all.map(|f| f.expect("a file").path()) {
            if file.extension().is_some_and(|e| e == "sca")
                && let Ok(src) = std::fs::read_to_string(&file)
            {
                run(&src, 600, &mut seen);
            }
        }
    }
    run(MORE, 4000, &mut seen);
    for (_, body, _) in DEEP {
        run(&deep_source(body, 4), 2000, &mut seen);
    }
    assert!(programs > 30, "{programs}");
    let all = Op::ALL.iter().map(|op| op.name());
    let unseen: Vec<_> = all
        .filter(|name| !seen.ops.contains(name) && !NO_PROGRAMS.contains(name))
        .collect();
    assert_eq!(unseen, Vec::<&str>::new());
    // Each role was one of a register with a cell in it, so the registers tell them apart.
    for role in [
        "Look",
        "End(Every)",
        "End(Next)",
        "End(Jumping)",
        "Share",
        "Pass { moved: false }",
        "Pass { moved: true }",
        "Take",
        "Drop",
        "Write { over: true }",
        "WriteOnHit { over: true }",
    ] {
        assert!(seen.roles.contains(role), "{role}: {:?}", seen.roles);
    }
    // And each kind that can give up what it writes over was seen to, and each that asks for
    // something by an Int.
    let over = [
        "Append",
        "ArrayGet",
        "ArrayLen",
        "Bits",
        "BitsWide",
        "Builtin",
        "ByteAt",
        "Concat",
        "ConcatWide",
        "ConstOver",
        "Equal",
        "FieldOver",
        "MapGet",
        "MoveOver",
        "Neg",
        "NotEqual",
        "Num",
        "Print",
        "ToString",
    ];
    let not: Vec<_> = over.iter().filter(|k| !seen.over.contains(*k)).collect();
    assert_eq!(not, Vec::<&&str>::new());
    let ended = [
        "ArrayGet",
        "ArraySet",
        "ArraySlice",
        "ArraySwap",
        "ByteAt",
        "JumpUnlessInt",
        "MapDelete",
        "MapGet",
        "Range",
    ];
    let not: Vec<_> = ended.iter().filter(|k| !seen.ended.contains(*k)).collect();
    assert_eq!(not, Vec::<&&str>::new());
}
