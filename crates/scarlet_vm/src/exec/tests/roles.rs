//! What each instruction does with the registers it names, held against what its fields say of
//! them (`Role`).
//!
//! Programs run one instruction at a time, each in a copy of the program in which every other
//! instruction stops the run. So the registers are there to be looked at in front of it and behind
//! it. One that the instruction only looks at is as it was, one that it takes from or gives up has
//! no cell, and one that it does not name is as it was. And the heap is checked against what the
//! loader says is held there: a reference that the instruction added or gave up, and does not say
//! so, makes some count wrong.

use std::cell::Cell as Switch;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use scarlet_ir::core_ir::Program;

use super::sig::Fake;
use super::*;
use crate::code::Lists;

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
}

/// What stops the run where an instruction is left out.
fn left_out() -> Stop {
    Stop::missing(Missing::Printing)
}

impl<'f> Steps<'f> {
    fn new(program: &Program, host: Fake<'f>) -> Steps<'f> {
        let real: &'static Checked = Box::leak(Box::new(Checked::mapped(program)));
        let mut blank = Checked::mapped(program);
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
        }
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

    /// Run the instruction at `at`, and give where the run goes on.
    fn step(&mut self, at: At) -> Result<At, Stop> {
        // Room for any call from here.
        let room = at.base as usize + 2 * WINDOW;
        self.stack.resize(room, Value::NIL);
        self.blank.ins_mut()[at.pc] = self.real.ins[at.pc];
        let of = (
            &mut self.stack,
            &mut self.globals,
            &mut self.env,
            &mut self.heap,
        );
        let ran = Steps::with(&self.blank, of, &mut self.host, |stack, rest| {
            steps::<true>(stack, rest, at)
        });
        self.blank.ins_mut()[at.pc] = Ins::Bad { why: self.stops };
        match ran {
            Err(Halted {
                stop,
                after: Some(after),
            }) if stop == left_out() => Ok(At {
                pc: after.pc - 1,
                base: after.base,
            }),
            Err(halted) => Err(halted.stop),
            Ok(_) => panic!("the run goes on"),
        }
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
        })
    }

    /// Run `entry` for as long as `steps` lasts, and give its result. Each kind of instruction that
    /// runs is added to `seen`, and each role of a cell's register.
    fn call(
        &mut self,
        entry: &Entry,
        steps: &mut usize,
        seen: &mut Seen,
    ) -> Result<Option<Value>, Stop> {
        self.stack.resize(WINDOW, Value::NIL);
        let link = Link::new(0, Room(0), ResultReg::new(Dst::fresh(RESULT)));
        window::<true>(&mut self.stack, 0)
            .expect("a window")
            .start(link);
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
            let before = self.stack[from..].to_vec();
            let next = self.step(at)?;
            seen.ops.insert(ins.op().name());
            let moved = Moved {
                ins,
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
        Ok(Some(std::mem::replace(&mut self.stack[result], Value::NIL)))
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
    /// How often a register with a cell had each role.
    roles: BTreeMap<String, usize>,
}

/// An instruction that ran.
struct Moved<'a> {
    ins: Ins<Reg>,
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
        let jumped = !entered && self.next.pc != self.at.pc + 1;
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
                    *seen.roles.entry(name.clone()).or_default() += 1;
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
            let empties = roles.iter().any(|(role, name)| match jumped {
                // A probe that misses takes nothing.
                true => ["End(Every)", "End(Jumping)"].contains(&name.as_str()),
                false => role.empties(),
            });
            let names: Vec<&String> = roles.iter().map(|(_, name)| name).collect();
            let what = format!("{:?}, r{r} is {names:?}", self.ins);
            match empties {
                true => assert!(is.as_cell().is_none(), "{what}"),
                false => assert_eq!(was.bits(), is.bits(), "{what}"),
            }
        }
        assert_eq!(
            bits(&before[..start]),
            bits(&after[..start]),
            "{:?}",
            self.ins
        );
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
        let win = window::<true>(&mut stack, self.at.base - self.from as u32);
        let to = usize::from(win.expect("a window").link().dst().reg.0);
        for at in (0..start).filter(|at| !returned || *at != to) {
            assert_eq!(before[at].bits(), after[at].bits(), "{:?} {at}", self.ins);
        }
    }
}

fn bits(values: &[Value]) -> Vec<u64> {
    let longest = values.iter().rposition(|v| v.bits() != Value::NIL.bits());
    let values = &values[..longest.map_or(0, |last| last + 1)];
    values.iter().map(|v| v.bits()).collect()
}

/// Programs of the kinds of instruction that the others have not.
const MORE: &str = r#"import scarlet/array
import scarlet/internal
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

pub fn main() {
	s = "${1 + 2} of them"
	println(ints(3, 4))
	println(int_tests(3, 4) + int_tests(5, 5))
	println(floats(1.5, 2.5))
	println(compared(1.5, 2.5))
	println(float_tests(1.5, 2.5) + float_tests(2.5, 2.5))
	println(far(70000) + far(3))
	println(long([s, s]) + long([s, s, s, s, s, s, s]))
	println(tuples(s))
	println(bits(7))
	println(sets(Wide(1, s, s, s, 2), Long(1, 2, 3, 4, 5, 6, 7, 8, s, 9, 1, 2, 3, 4), s))
	println(turns(s, s + "a", s + "b", 5))
	println(three(s, s + "a", s + "b", 5))
	println(drops(Pair(s, s), Pair(s, s), 7))
	println(by_value(fn(a, b, c, d, e, f, t) "${a + b + c + d + e + f}${t}${s}", s))
	println(fixed(s)(3))
	println(deep(3))
	println(flip(s |> string::length))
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
        let host = Fake::new(&fails, &missed);
        let ran = Steps::new(&program, host).run(steps, seen);
        if let Err(stop) = ran {
            assert!(
                matches!(stop, Stop::NotBuiltYet(_) | Stop::HeapFull),
                "{stop:?} of {src}"
            );
        }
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
        assert!(seen.roles.contains_key(role), "{role}: {:?}", seen.roles);
    }
}
