use std::collections::BTreeSet;

use scarlet_ir::core_ir::Lent;

use super::super::ins::{
    Arg, ArgList, Args, Callee, Calls, Ins, Lists, OwnBack, OwnRoom, TailGives, Taken, WhyId,
};
use super::super::tests::programs::every_program;
use super::super::tests::{body, entries, load, named, program};
use super::super::{Checked, Code, Entry, ReadsClosure};
use super::*;
use crate::Audit;

fn code(src: &str) -> Checked {
    load(&program(src), Audit::Never).expect("the program loads")
}

/// How many registers each call of `name` keeps.
fn kept(code: &Code, name: &str) -> Vec<usize> {
    let calls = body(code, named(code, name)).iter().filter(|i| i.calls());
    calls.map(|i| i.own().expect("it says").len()).collect()
}

/// A call keeps what is read behind it, and what is given up there. The link and the closure have
/// places of their own.
#[test]
fn a_call_keeps_what_is_needed_behind_it() {
    let code = code(
        "fn f(n Int) Int { if n < 0 { f(n) } else { n } }\n\
         fn g(a String, n Int) String { if n < 0 { g(a, n) } else { a } }\n\
         fn two(a Int, b Int, c Int) Int { f(c) * f(b) + a }\n\
         fn text(a String, b String) String { g(a, 1) + b }\n\
         fn long(a Int) Int {\n\
         \tx = f(a + 1)\n\
         \tb = a * 2\n\tc = b * 3\n\td = c * 5\n\te = d * 7\n\
         \t{ x * b - c } * { d - e } + b * c + d * e\n}\n\
         pub fn main() {\n\
         \tprintln(two(4, 5, 6) + long(7))\n\tprintln(text(\"a\", \"b\"))\n}\n",
    );
    assert_eq!(kept(&code, ".two"), [4, 5]);
    assert_eq!(kept(&code, ".text"), [4]);
    assert_eq!(kept(&code, ".long"), [3]);
    assert!(named(&code, ".long").own.len() > 6);
}

/// A run that stops holds what it holds, so a call in front of that keeps it all.
#[test]
fn a_call_in_front_of_a_stop_keeps_everything() {
    let keeps = |end: Ins<VReg>| {
        let back = OwnBack(VReg(0), OwnRoom::ALL);
        let to = Callee(FuncIdx(0));
        let mut body = Body {
            ins: vec![Ins::Call0 { back, to }, end],
            lists: Lists::default(),
            labels: Vec::new(),
            regs: vec![param(0)],
            kinds: vec![None],
            params: Vec::new(),
            words: Vec::new(),
            own: Room(9),
            closure: ReadsClosure::Nothing,
            lent: Lent::NONE,
            turned: Vec::new(),
        };
        shorten(&mut body, &|_| Some(0));
        let Some(Ins::Call0 { back, .. }) = body.ins.first() else {
            panic!("it is still there");
        };
        back.1
    };
    let ret = Ins::Ret {
        src: Taken(VReg(0)),
    };
    assert_eq!(keeps(ret), OwnRoom(Some(Room(2))));
    assert_eq!(keeps(Ins::Bad { why: WhyId(0) }), OwnRoom(Some(Room(9))));
    // So does one in front of a tail call keep what that gives up.
    let mut gone = RegSet::default();
    gone.add(Reg(7));
    let (callee, gone) = (Arg::moved(VReg(0)), TailGives(gone));
    let args = ArgList(0);
    for end in [
        Ins::TailCallValueFew {
            callee,
            args: Args::new(&[]).expect("none"),
            gone,
        },
        Ins::TailCallValue {
            callee,
            args: Args::new(&[]).expect("none"),
            gone,
        },
        Ins::TailCallValueWide { callee, args, gone },
    ] {
        assert_eq!(keeps(end), OwnRoom(Some(Room(8))), "{end:?}");
    }
}

/// Whether something reads or gives up `r` behind instruction `at` of `entry` before anything
/// else is put there.
fn needed(code: &Code, entry: &Entry, at: usize, r: Reg) -> bool {
    let mut seen = BTreeSet::new();
    let mut work = vec![at + 1];
    while let Some(at) = work.pop() {
        if !seen.insert(at) {
            continue;
        }
        let ins = &code.ins[at];
        let (mut reads, mut writes, mut on_hit) = (false, false, false);
        ins.operands(&code.lists, &mut |of, role| {
            if of == r {
                match role {
                    Role::Write { over: false } => writes = true,
                    Role::WriteOnHit { over: false } => on_hit = true,
                    Role::Write { over: true }
                    | Role::WriteOnHit { over: true }
                    | Role::Look
                    | Role::End(_)
                    | Role::Share
                    | Role::Pass { .. }
                    | Role::Take
                    | Role::Drop => reads = true,
                }
            }
        });
        if let Some(Calls::Enters(to)) = ins.callee() {
            let to = entries(code)
                .into_iter()
                .find(|e| e.pc.index() == to.index());
            let params = to.expect("a function").params;
            reads |= (0..params).filter_map(param).any(|p| p == r);
        }
        if reads {
            return true;
        }
        if writes {
            continue;
        }
        // This one jumps on a hit, and the others on a miss.
        let walks = ins.hit().is_some();
        if !(on_hit && walks) {
            ins.targets(&code.lists, &mut |to| work.push(to.index()));
        }
        if ins.falls_through() && (walks || !on_hit) {
            work.push(at + 1);
        }
        assert!((entry.pc.index()..entry.end.index()).contains(&at));
    }
    false
}

/// Over every program in the repository no call keeps more than it has to, or less.
#[test]
fn no_call_keeps_more_than_it_has_to() {
    let (mut calls, mut fewer) = (0, 0);
    every_program(&mut |program, what| {
        let code = load(program, Audit::Never).expect("it loads");
        for entry in entries(&code) {
            let stops = |i: &Ins<Reg>| matches!(i, Ins::Bad { .. });
            let some_stop = body(&code, entry).iter().any(stops);
            for at in entry.pc.index()..entry.end.index() {
                let ins = &code.ins[at];
                if !ins.keeps_less() || some_stop || entry.own.len() > WINDOW {
                    continue;
                }
                let own = ins.own().expect("it says").len();
                let all = (FIRST.0..).take(entry.own.len().saturating_sub(2)).map(Reg);
                let mut given = None;
                ins.operands(&code.lists, &mut |r, role| {
                    if role.writes() {
                        given = Some(r);
                    }
                });
                let all = all.filter(|r| given != Some(*r));
                let last = all.filter(|r| needed(&code, entry, at, *r)).last();
                let last = last.map_or(1, |r| usize::from(r.0)).max(lent(&code, ins));
                let want = last + 1;
                assert_eq!(own, want, "{what}: {} at {at}", entry.name);
                calls += 1;
                fewer += usize::from(own < entry.own.len());
            }
        }
    });
    assert!(calls > 4000 && fewer > 3000, "{calls} {fewer}");
}

/// The highest register that a call lends from, or 0.
fn lent(code: &Code, ins: &Ins<Reg>) -> usize {
    let mut last = 0;
    ins.operands(&code.lists, &mut |r, role| {
        if role == Role::Look {
            last = last.max(usize::from(r.0));
        }
    });
    last
}
