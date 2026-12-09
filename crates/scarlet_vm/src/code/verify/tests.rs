use std::collections::BTreeSet;

use super::super::ahead;
use super::super::ins::{
    Back, BlockId, CaptureAt, Dead, DeadList, Dst, DstList, FieldAt, Fields, Gone, GoneList, Hit,
    IntTable, Leaves, Lists, MaybeAnyHit, MaybeDst, MaybeHit, On, Over, Parts, PlaceList, Room,
    Src, Taken, TakenList, Takens,
};
use super::super::layout::lay_out;
use super::super::tests::programs::every_program;
use super::super::tests::random::{random_function, random_sums};
use super::super::tests::{expanded, program, spilled, turned as loop_of};
use super::super::{
    Arg, Args, ReadsClosure, Source, Tables, Why, WhyId, add, emit, fit_core, literals, make,
};
use super::super::{CallArg, CallArgs, CallList, IntSrc, Uncounted, Uncounted4};
use super::*;
use crate::Audit;
use crate::frame::WINDOW;
use crate::heap::{Layout, ReadyCtor};
use scarlet_ir::core_ir::{FuncIdx, GlobalSlot, Lent, Program};

impl Checked {
    /// `code` as it is, with no maps, for a test of what the interpreter does with it.
    pub(crate) fn trust(code: Code) -> Checked {
        let maps = Box::new([]);
        Checked { code, maps }
    }

    /// `code`, which a test has written out, with what the loader adds: an Int and what is written
    /// over end where that can say so, and a frame's end gives up what is held there. The maps are
    /// of what is held then. Nothing is checked, so what is wrong with it runs.
    pub(crate) fn finished(mut code: Code) -> Checked {
        let mut maps = BTreeMap::new();
        let mut brought: BTreeMap<usize, State> = BTreeMap::new();
        let entries = (&code.funcs).into_iter().chain(&code.toplevels);
        let mut starts: BTreeMap<usize, State> = BTreeMap::new();
        for entry in entries {
            let mut state = State::default();
            let params = (0..entry.params).filter_map(param);
            params.for_each(|r| state.fill(r, Makes::Any));
            if entry.closure.keeps() {
                state.fill(CLOSURE, Makes::Any);
            }
            starts.insert(entry.pc.index(), state);
        }
        let mut state = None;
        for pc in 0..code.ins.len() {
            state = match (state, brought.remove(&pc)) {
                (Some(a), Some(b)) => Some(State::or(&a, &b)),
                (a, b) => a.or(b),
            };
            let start = starts
                .range(..=pc)
                .next_back()
                .map(|(_, start)| start.clone());
            // What nothing is seen to come to runs in a test that has something wrong.
            let here = starts.get(&pc).cloned().or(state);
            let mut now = here.or(start).unwrap_or_default();
            maps.insert(u32::try_from(pc).expect("a short program"), now.map());
            let mut ins = code.ins[pc];
            finish(&mut ins, &mut code.lists, &now);
            let mut jumped = now.clone();
            let mut operands = Vec::new();
            ins.operands(&code.lists, &mut |r, role| operands.push((r, role)));
            for (r, role) in &operands {
                match role {
                    Role::End(on) => {
                        if on.going_on() {
                            now.clear(*r);
                        }
                        if on.jumping() {
                            jumped.clear(*r);
                        }
                    }
                    role if role.gives_away() && now.kind(*r) != Makes::NoCell => now.stale(*r),
                    _ => {}
                }
            }
            ins.targets(&code.lists, &mut |Pc(to)| {
                let to = to as usize;
                let there = brought
                    .get(&to)
                    .map_or_else(|| jumped.clone(), |there| there.or(&jumped));
                brought.insert(to, there);
            });
            let written = operands.iter().filter(|(_, role)| role.writes());
            written.for_each(|(r, _)| now.fill(*r, ins.makes()));
            state = ins.falls_through().then_some(now);
            code.ins[pc] = ins;
        }
        let maps = maps.into_iter().collect();
        Checked { code, maps }
    }
}

/// Have `ins` give up what is `held` in front of it and not behind it, where it can.
fn finish(ins: &mut Ins<Reg>, lists: &mut Lists<Reg>, held: &State) {
    let (mut taken, mut written) = (RegSet::default(), RegSet::default());
    ins.operands(lists, &mut |r, role| {
        if role.gives_away() {
            taken.add(r);
        } else if role.writes() {
            written.add(r);
        }
    });
    let mut jumps = false;
    ins.targets(lists, &mut |_| jumps = true);
    let mut over = held.held().within(&written).without(&taken);
    while let Some(r) = over.take_highest() {
        let mut last = None;
        let mut n = 0;
        ins.int_sources(&mut |int| {
            last = if int.reg == r { Some(n) } else { last };
            n += 1;
        });
        let mut n = 0;
        ins.int_sources(&mut |int| {
            if last == Some(n) {
                int.ends = Some(if jumps { On::Next } else { On::Every });
            }
            n += 1;
        });
        if last.is_none() {
            ins.say_over(&mut |of, was| was || of == r);
        }
    }
    let mut left = held.held().without(&taken);
    let mut all = left;
    if let Ins::Ret { src } = *ins
        && !Gone::of(&mut all).none()
    {
        let gone = Gone::default();
        *ins = Ins::RetDrop { src, gone };
    }
    if let Ins::RetDrop { gone, .. } | Ins::RetClosure { gone, .. } = ins
        && gone.none()
    {
        left.remove(CLOSURE);
        *gone = Gone::of(&mut left);
    }
    if let Ins::TailCallValueFew { gone, .. }
    | Ins::TailCallValue { gone, .. }
    | Ins::TailCallValueWide { gone, .. } = ins
        && gone.regs(lists).is_empty()
    {
        lists.gone.push(left.highest_first().collect());
        *gone = GoneList(u16::try_from(lists.gone.len() - 1).expect("a few"));
    }
}

impl Checked {
    /// `program` with a map of what is held at each of its instructions, and none of an audit's.
    pub(crate) fn mapped(program: &Program) -> Checked {
        check(made(program), true).expect("it balances")
    }

    /// The same with each value in a slot but where it is named.
    pub(crate) fn mapped_in_slots(program: &Program) -> Checked {
        let made = spilled(program, (0, 2), Audit::Never).expect("it is made");
        check(made, true).expect("it balances")
    }

    /// The same with nothing behind its last instruction.
    pub(crate) fn unfilled(mut self) -> Checked {
        let end = self.code.toplevels.last().expect("the entry's").end;
        self.code.ins.truncate(end.index());
        self.code.ins.shrink_to_fit();
        self
    }

    /// Its instructions, to change some of them.
    pub(crate) fn ins_mut(&mut self) -> &mut [Ins<Reg>] {
        &mut self.code.ins
    }

    /// Have it know of one more reason to stop.
    pub(crate) fn add_why(&mut self, why: Why) -> WhyId {
        WhyId(add(&mut self.code.whys, why).expect("room for one more"))
    }
}

fn extra<'a>(audit: Audit) -> emit::Extra<'a> {
    emit::Extra { count: None, audit }
}

fn made(program: &Program) -> Made {
    make(program, &|_, _, _| Ok(()), extra(Audit::Never)).expect("it is made")
}

impl Made {
    /// Give `f` each function.
    fn each(&self, mut f: impl FnMut(&Function<'_>)) {
        let named: Vec<Func<'_>> = (&self.code.funcs)
            .into_iter()
            .zip(&self.funcs)
            .map(Func::of)
            .collect();
        let tops = self
            .code
            .toplevels
            .iter()
            .zip(&self.toplevels)
            .map(Func::of);
        for (made, laid) in named.iter().copied().chain(tops).zip(&self.laid) {
            f(&Function {
                code: &self.code,
                named: &named,
                made,
                laid,
            });
        }
    }
}

impl Made {
    /// What `f` gives for function `i`.
    fn nth<T>(&self, i: usize, f: impl FnOnce(&Function<'_>) -> T) -> T {
        let named: Vec<Func<'_>> = (&self.code.funcs)
            .into_iter()
            .zip(&self.funcs)
            .map(Func::of)
            .collect();
        let mut tops = self
            .code
            .toplevels
            .iter()
            .zip(&self.toplevels)
            .map(Func::of);
        let made = named.get(i).copied();
        let made = made
            .or_else(|| tops.nth(i - named.len()))
            .expect("a function");
        f(&Function {
            code: &self.code,
            named: &named,
            made,
            laid: &self.laid[i],
        })
    }
}

impl Function<'_> {
    fn checks(&self) -> Result<(), Found> {
        self.check(&mut Scratch::default(), None)
    }
}

// The same rules over again, for one way through a function at a time, with nothing known of any
// other. A way goes round a loop once.

/// What one way finds wrong.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Bad {
    /// It reads what is not there.
    Read,
    /// It writes over a reference with no word of it.
    Over,
    /// It gives up what may be a stale word.
    Stale,
    /// It ends with a reference.
    Left,
    /// It needs a closure and has none, or calls with other than is taken.
    Call,
    /// It does with what is lent what only its owner may, or takes for lent what is not.
    Lent,
}

/// Every way through the function, as many as `most`. Gives what is wrong on one of them, or
/// `None`, and whether it went down them all. A register that nothing is known of is stale.
fn ways(f: &Function<'_>, most: usize) -> (Option<Bad>, bool) {
    let start = f.at_start();
    // The slots are behind the registers.
    let slots = frame::slots(f.made.entry.own);
    let mut regs: Vec<Option<Makes>> = (0..=u8::MAX)
        .map(|r| start.full.has(Reg(r)).then(|| start.kind(Reg(r))))
        .collect();
    let readable = |r: u8| start.full.has(Reg(r));
    let mut live: Vec<bool> = (0..=u8::MAX).map(readable).collect();
    regs.resize(WINDOW + slots, None);
    live.resize(WINDOW + slots, false);
    // Each register that holds what a slot or another register lends is beside that.
    let lent: Vec<(usize, usize)> = Vec::new();
    let is_slot = |lender: usize| lender >= WINDOW;
    // What `lender` lent is not there any more.
    let gone =
        |lender: usize, lent: &[(usize, usize)], regs: &mut [Option<Makes>], live: &mut [bool]| {
            for (r, _) in lent.iter().filter(|(_, of)| *of == lender) {
                (regs[*r], live[*r]) = (None, false);
            }
        };
    let mut todo = vec![(0usize, regs, live, lent, Vec::new())];
    let mut steps = 0usize;
    let held = |r: Option<Makes>| matches!(r, Some(Makes::Int | Makes::Any));
    // Whether a parameter that may be `kind` may have what is `is`.
    let takes = |kind: Makes, is: Option<Makes>| match kind {
        Makes::Lent => !held(is),
        Makes::Int | Makes::Any => is != Some(Makes::Lent),
        Makes::NoCell => true,
    };
    let params = |made: &Func<'_>| -> Vec<(usize, Makes)> {
        let params = made.params();
        params.map(|(r, kind)| (usize::from(r.0), kind)).collect()
    };
    // What is wrong with going back to the function's start.
    let back = |regs: &[Option<Makes>], live: &[bool], lent: &[(usize, usize)]| {
        let own = params(&f.made);
        let passed = |r: &usize| own.iter().any(|(p, _)| p == r);
        let closure = usize::from(CLOSURE.0);
        if (0..regs.len()).any(|r| held(regs[r]) && !passed(&r) && r != closure) {
            return Some(Bad::Left);
        }
        if !own.iter().all(|(r, _)| live[*r]) {
            return Some(Bad::Read);
        }
        let of_slot = |r: usize| lent.iter().any(|(of, _)| *of == r);
        let fits = |(r, kind): &(usize, Makes)| takes(*kind, regs[*r]) && !of_slot(*r);
        (!own.iter().all(fits)).then_some(Bad::Lent)
    };
    while let Some((mut at, mut regs, mut live, mut lent, mut turned)) = todo.pop() {
        loop {
            // The function starts again there, with nothing but what is passed. A way goes round by each
            // turn once.
            if let Some(turn) = f.turn_at(at).filter(|turn| turn.from == at) {
                if let Some(bad) = back(&regs, &live, &lent) {
                    return (Some(bad), true);
                }
                if turned.contains(&at) {
                    break;
                }
                turned.push(at);
                let closure = usize::from(CLOSURE.0);
                let mut passed = vec![None; regs.len()];
                passed[closure] = regs[closure];
                for (r, kind) in params(&f.made) {
                    passed[r] = regs[r].map(|is| is.min(kind)).or(Some(kind));
                }
                // So are the constants in front.
                for at in 0..turn.kept {
                    let Ok(Ins::Const { dst, .. }) = f.ins(at) else {
                        return (Some(Bad::Read), true);
                    };
                    let r = usize::from(dst.0.0);
                    if !live[r] || regs[r] != Some(Makes::NoCell) {
                        return (Some(Bad::Read), true);
                    }
                    passed[r] = regs[r];
                }
                let first = |r: usize| passed[r].is_some() && (r != closure || live[r]);
                live = (0..live.len()).map(first).collect();
                regs = passed;
                lent.clear();
            }
            steps += 1;
            if steps > most {
                return (None, false);
            }
            let Ok(ins) = f.ins(at).copied() else {
                return (Some(Bad::Call), true);
            };
            let lists = &f.code.lists;
            let mut operands = Vec::new();
            ins.operands(lists, &mut |r, role| {
                operands.push((usize::from(r.0), role))
            });
            let mut to = Vec::new();
            if f.targets(at, &ins, &mut to).is_err() {
                return (Some(Bad::Call), true);
            }
            let mut room = Scratch::default();
            f.note_words(&mut room);
            f.plain_targets(at, &ins, &mut room);
            f.written_kinds(at, &mut room.kinds);
            let plain = room.plain;
            let closure = usize::from(CLOSURE.0);
            let reads_closure = matches!(
                ins,
                Ins::GetCapture { .. }
                    | Ins::GetSelf { .. }
                    | Ins::CallSelf { .. }
                    | Ins::CallSelfWide { .. }
                    | Ins::RetClosure { .. }
            );
            if reads_closure && regs[closure].is_none() {
                return (Some(Bad::Call), true);
            }
            if matches!(ins, Ins::RetClosure { .. }) {
                regs[closure] = None;
            }
            let moved: Vec<(usize, Role, Makes)> = operands
                .iter()
                .filter(|(_, role)| !role.writes())
                .map(|(r, role)| (*r, *role, regs[*r].unwrap_or(Makes::NoCell)))
                .collect();
            let of_lent = |func: FuncIdx| {
                let made = f.named.get(usize::try_from(func.0).expect("a place"));
                made.is_some_and(|made| !made.body.lent.none())
            };
            let value = match ins {
                Ins::Closure { func, .. } | Ins::ClosureWide { func, .. } => Some(func),
                Ins::Const { value, .. } | Ins::ConstOver { value, .. } => value.as_func(),
                _ => None,
            };
            if value.is_some_and(of_lent) {
                return (Some(Bad::Call), true);
            }
            let (mut there, mut live_there) = (regs.clone(), live.clone());
            for (r, role) in &operands {
                let r = *r;
                match role {
                    Role::Write { .. } | Role::WriteOnHit { .. } => continue,
                    Role::Drop if regs[r].is_none() => return (Some(Bad::Stale), true),
                    Role::Drop => {}
                    _ => {
                        if !live[r] || !live_there[r] {
                            return (Some(Bad::Read), true);
                        }
                    }
                }
                let right = match regs[r] {
                    Some(Makes::Lent) => match role {
                        Role::Drop | Role::End(_) => false,
                        Role::Take | Role::Pass { moved: true } => ins.moves(),
                        _ => true,
                    },
                    is => is != Some(Makes::Int) || !matches!(ins, Ins::FieldLent { .. }),
                };
                let lender = lent.iter().find(|(of, _)| *of == r).map(|(_, of)| *of);
                let hands = matches!(role, Role::Take | Role::Pass { moved: true });
                let part = matches!(ins, Ins::FieldLent { .. });
                let no_more = |of| hands || part && is_slot(of);
                let lent_on = lender.is_some_and(no_more) && regs[r] == Some(Makes::Lent);
                if !right || lent_on {
                    return (Some(Bad::Lent), true);
                }
                let no_cell = regs[r] == Some(Makes::NoCell);
                match role {
                    // An Int that ends leaves no cell.
                    Role::End(on) => {
                        if on.going_on() {
                            (regs[r], live[r]) = (Some(Makes::NoCell), false);
                        }
                        if on.jumping() {
                            (there[r], live_there[r]) = (Some(Makes::NoCell), false);
                        }
                    }
                    Role::Take | Role::Pass { moved: true } if no_cell => {}
                    role if role.gives_away() => {
                        (regs[r], live[r]) = (None, false);
                        gone(r, &lent, &mut regs, &mut live);
                    }
                    _ => {}
                }
            }
            let no_cell = |r: usize, regs: &mut Vec<Option<Makes>>| {
                regs[r] = Some(Makes::NoCell);
                for (_, slot) in lent.iter().filter(|(of, by)| *of == r && is_slot(*by)) {
                    regs[*slot] = Some(Makes::NoCell);
                }
            };
            let mut next = lent.clone();
            let behind = || f.no_cell_behind(at, f.turn_at(at)?, &room.words);
            if let Some(r) = ins.no_cell_next().or_else(behind) {
                no_cell(usize::from(r.0), &mut regs);
                next.retain(|(_, by)| *by != usize::from(r.0));
            }
            // One that jumps where it has done something goes on as if it had not.
            let walks = ins.hit().is_some();
            let missed = walks.then(|| (there.clone(), live_there.clone(), lent.clone()));
            for target in to.iter().copied().filter(|_| !walks) {
                if target == 0 {
                    if let Some(bad) = back(&there, &live_there, &lent) {
                        return (Some(bad), true);
                    }
                    continue;
                }
                let (mut regs, mut lent_there) = (there.clone(), lent.clone());
                if let Ins::JumpUnlessTag { src, .. }
                | Ins::JumpIfTag { src, .. }
                | Ins::Switch { src, .. }
                | Ins::SwitchInt { src, .. }
                | Ins::SwitchIntFar { src, .. } = &ins
                    && plain.contains(&target)
                {
                    no_cell(usize::from(src.0.0), &mut regs);
                    lent_there.retain(|(_, by)| *by != usize::from(src.0.0));
                }
                let live = live_there.clone();
                todo.push((target, regs, live, lent_there, turned.clone()));
            }
            lent = next;
            match ins.callee() {
                Some(to @ (Calls::Named(_) | Calls::Own(_))) => {
                    let made = match to {
                        Calls::Named(to) | Calls::Enters(to) => f.named(to),
                        Calls::Own(_) => Some(f.made),
                    };
                    let Some(made) = made.filter(|made| made.entry.params == moved.len()) else {
                        return (Some(Bad::Call), true);
                    };
                    for ((r, role, is), (_, kind)) in moved.iter().zip(params(&made)) {
                        let lends = *role == Role::Look;
                        let right = match kind {
                            Makes::Lent => lends && live[*r] || *is == Makes::NoCell,
                            Makes::Int | Makes::Any => !lends || *is == Makes::NoCell,
                            Makes::NoCell => true,
                        };
                        if !right {
                            return (Some(Bad::Lent), true);
                        }
                    }
                }
                Some(Calls::Enters(to)) => {
                    let Some(made) = f.named(to) else {
                        return (Some(Bad::Call), true);
                    };
                    let params = params(&made);
                    if !params.iter().all(|(r, _)| live[*r]) {
                        return (Some(Bad::Read), true);
                    }
                    let of_slot = |r: usize| lent.iter().any(|(of, _)| *of == r);
                    if !params
                        .iter()
                        .all(|(r, kind)| takes(*kind, regs[*r]) && !of_slot(*r))
                    {
                        return (Some(Bad::Lent), true);
                    }
                    let passed = |r: usize| params.iter().any(|(p, _)| *p == r);
                    if (0..regs.len()).any(|r| held(regs[r]) && !passed(r)) {
                        return (Some(Bad::Left), true);
                    }
                }
                None => {}
            }
            let mut lender = None;
            if let Ins::FieldLent { src, .. } = ins {
                let src = usize::from(src.0.0);
                let by = lent.iter().find(|(of, _)| *of == src);
                let own = || held(regs[src]).then_some(src);
                lender = by.map(|(_, by)| *by).or_else(own);
            }
            let mut unspilled = Makes::Any;
            if let Ins::Spill { to, .. } = ins {
                let to = WINDOW + usize::from(to.0);
                match regs.get(to) {
                    None => return (Some(Bad::Read), true),
                    Some(is) if held(*is) => return (Some(Bad::Over), true),
                    Some(_) => {
                        (regs[to], live[to]) = (Some(moved[0].2), true);
                        lent.retain(|(_, slot)| *slot != to);
                    }
                }
            }
            if let Ins::Unspill { from, leaves, .. } = ins {
                let from = WINDOW + usize::from(from.0);
                if live.get(from) != Some(&true) {
                    return (Some(Bad::Read), true);
                }
                unspilled = regs[from].unwrap_or(Makes::NoCell);
                if held(regs[from]) {
                    (unspilled, lender) = match leaves {
                        Leaves::Value => (Makes::Lent, Some(from)),
                        Leaves::Nothing => (Makes::Any, None),
                    };
                    if leaves == Leaves::Nothing {
                        (regs[from], live[from]) = (None, false);
                        for (r, _) in lent.iter().filter(|(_, slot)| *slot == from) {
                            (regs[*r], live[*r]) = (None, false);
                        }
                        lent.retain(|(_, slot)| *slot != from);
                    }
                }
            }
            let mut nth = 0;
            for (r, role) in &operands {
                let over = match role {
                    Role::Write { over } | Role::WriteOnHit { over } => *over,
                    _ => continue,
                };
                match (regs[*r], over) {
                    (None, true) => return (Some(Bad::Stale), true),
                    (is, false) if held(is) => return (Some(Bad::Over), true),
                    _ => {}
                }
                let makes = match ins.moves() {
                    true => moved.get(nth).map_or(Makes::Any, |(_, role, is)| {
                        is.handed_on(*role != (Role::Pass { moved: false }))
                    }),
                    false if matches!(ins, Ins::Unspill { .. }) => unspilled,
                    false => ins.makes(),
                };
                let kind = room.kinds.get(nth).copied().unwrap_or(Makes::Any);
                let kind = match held(Some(makes)) && kind == Makes::Lent {
                    true => makes,
                    false => makes.min(kind),
                };
                gone(*r, &lent, &mut regs, &mut live);
                (regs[*r], live[*r]) = (Some(kind), true);
                lent.retain(|(of, by)| of != r && by != r);
                lent.extend(lender.filter(|_| kind == Makes::Lent).map(|by| (*r, by)));
                nth += 1;
            }
            if let Some(missed) = missed {
                for target in to {
                    let (regs, live) = (regs.clone(), live.clone());
                    todo.push((target, regs, live, lent.clone(), turned.clone()));
                }
                (regs, live, lent) = missed;
            }
            // A callee writes what is past the frame.
            if ins.calls() {
                let own = f.made.entry.own.len();
                regs.iter_mut().skip(own).for_each(|r| *r = None);
            }
            if ins.leaves_frame() && regs.iter().any(|r| held(*r)) {
                return (Some(Bad::Left), true);
            }
            if !ins.falls_through() {
                break;
            }
            at += 1;
        }
    }
    (None, true)
}

/// Every function of every program in the repository balances, in an ordinary load, a counted one
/// and an audited one, and on each way through it that there is.
#[test]
fn every_program_is_checked() {
    let (mut functions, mut walked) = (0, 0);
    every_program(&mut |program, what| {
        let made = made(program);
        made.each(|f| {
            assert_eq!(f.checks(), Ok(()), "{what}: {}", f.made.entry.name);
            let (bad, all) = ways(f, 3000);
            assert_eq!(bad, None, "{what}: {}", f.made.entry.name);
            functions += 1;
            walked += usize::from(all);
        });
        for audit in [Audit::Never, Audit::EachInstruction] {
            let mut blocks = Vec::new();
            let extra = emit::Extra {
                count: Some(&mut blocks),
                audit,
            };
            let counted = make(program, &|_, _, _| Ok(()), extra).expect("it is made");
            assert!(check(counted, true).is_ok(), "{what}");
        }
    });
    assert!(
        functions > 3000 && walked * 10 > functions * 9,
        "{functions} {walked}"
    );
}

/// So does every function with its values in slots.
#[test]
fn every_program_with_slots_is_checked() {
    let (mut functions, mut walked, mut slots) = (0, 0, 0);
    let mut n = 0;
    every_program(&mut |program, what| {
        n += 1;
        let narrow = [(0, 2), (3, 1), (9, 4)][n % 3];
        let made = spilled(program, narrow, Audit::Never).expect("it is made");
        made.each(|f| {
            let name = &f.made.entry.name;
            assert_eq!(f.checks(), Ok(()), "{what}: {name} {narrow:?}");
            let (bad, all) = ways(f, 3000);
            assert_eq!(bad, None, "{what}: {name} {narrow:?}");
            functions += 1;
            walked += usize::from(all);
            slots += frame::slots(f.made.entry.own);
        });
    });
    assert!(
        functions > 3000 && walked * 10 > functions * 8 && slots > 8000,
        "{functions} {walked} {slots}"
    );
}

/// A move to another slot or from one, of another register, or that leaves what it did not, is
/// refused where any way finds it wrong.
#[test]
fn a_changed_move_of_a_slot_is_refused() {
    let mut seen = BTreeSet::new();
    let (mut refused, mut right) = (0, 0);
    every_program(&mut |program, what| {
        let mut made = spilled(program, (0, 3), Audit::Never).expect("it is made");
        let mut work = Vec::new();
        let mut i = 0;
        made.each(|f| {
            if seen.insert(f.made.entry.name.clone()) {
                let len = f.made.body.ins.len();
                let real = (0..len).map(|at| f.laid.real(at).expect("a place"));
                work.push((i, real.collect::<Vec<_>>(), f.made.entry.own));
            }
            i += 1;
        });
        for (i, real, own) in work {
            for (at, pc) in real.iter().enumerate() {
                let was = made.code.ins[*pc];
                for mutant in other_moves(&was, own) {
                    made.code.ins[*pc] = mutant;
                    match made.nth(i, |f| (f.checks().is_err(), ways(f, 600).0)) {
                        (true, _) => refused += 1,
                        (false, None) => right += 1,
                        (false, Some(bad)) => {
                            panic!("{what} {i} {at}: {was:?} {mutant:?} {bad:?}")
                        }
                    }
                }
                made.code.ins[*pc] = was;
            }
        }
    });
    assert!(refused > 10_000 && refused > 4 * right, "{refused} {right}");
}

/// `ins`, which moves a value to a slot or from one, with one thing about it changed.
fn other_moves(ins: &Ins<Reg>, own: Room) -> Vec<Ins<Reg>> {
    let mut all = Vec::new();
    let near = |Slot(s): Slot| {
        let last = u16::try_from(frame::slots(own)).expect("a few");
        [s.wrapping_sub(1), s + 1, last, 0].map(Slot).into_iter()
    };
    if let Ins::Spill { own, to, src } = *ins {
        let slots = near(to).filter(|s| *s != to);
        all.extend(slots.map(|to| Ins::Spill { own, to, src }));
        all.push(Ins::Spill {
            own: Room(own.0 + 1),
            to,
            src,
        });
        let src = Taken(Reg(src.0.0 + 1));
        all.push(Ins::Spill { own, to, src });
        // It is not there.
        let dst = Dst(Reg(255));
        let value = crate::value::Value::NIL;
        all.push(Ins::Const { dst, value });
    }
    if let Ins::Unspill {
        dst,
        own,
        from,
        leaves,
    } = *ins
    {
        let slots = near(from).filter(|s| *s != from);
        all.extend(slots.map(|from| Ins::Unspill {
            dst,
            own,
            from,
            leaves,
        }));
        let leaves_other = match leaves {
            Leaves::Nothing => Leaves::Value,
            Leaves::Value => Leaves::Nothing,
        };
        all.push(Ins::Unspill {
            dst,
            own,
            from,
            leaves: leaves_other,
        });
        let dst = Dst(Reg(dst.0.0 + 1));
        all.push(Ins::Unspill {
            dst,
            own,
            from,
            leaves,
        });
    }
    all
}

/// So does each function that has a literal, when that is made in pieces.
#[test]
fn a_function_with_its_literals_in_pieces_is_checked() {
    let mut cut = 0;
    every_program(&mut |program, what| {
        let source = &Source::new(program).expect("a whole program");
        for piece in [2, 5, 32] {
            let mut made = made(program);
            let mut tables = Tables::default();
            let mut funcs = made.funcs;
            for (f, i) in (&program.fns).into_iter().zip(0..) {
                let Some(core) = literals::in_pieces(&f.core, &program.pool, piece) else {
                    continue;
                };
                let this = FuncIdx(i);
                if let Ok(body) = fit_core(source, &core, Some(this), f.lent(), None, &mut tables)
                    && let Some(fitted) = funcs.get_mut(this)
                {
                    fitted.body = body;
                    cut += 1;
                }
            }
            let placed = emit::emit(&funcs, &made.toplevels, extra(Audit::Never));
            let placed = placed.unwrap_or_else(|why| panic!("{what}: {why:?}"));
            made.code.ins = placed.ins;
            made.code.lists = placed.lists;
            made.code.funcs = placed.funcs;
            made.code.toplevels = placed.toplevels;
            let made = Made {
                funcs,
                laid: placed.laid,
                ..made
            };
            if let Err(why) = check(made, false) {
                panic!("{what} in pieces of {piece}: {why:?}");
            }
        }
    });
    assert!(cut > 300, "{cut}");
}

/// A program of one function that is `body`, which no other calls.
fn alone(body: Body) -> Made {
    let mut made = made(&program("pub fn main() {\n\tNil\n}\n"));
    let params = body.params.len();
    let fitted = Fitted::new("f".to_string(), params, 1, body);
    made.funcs = std::iter::once(fitted).collect();
    made.toplevels = Vec::new();
    let placed = emit::emit(&made.funcs, &[], extra(Audit::Never)).expect("it is placed");
    made.code.ins = placed.ins;
    made.code.lists = placed.lists;
    made.code.funcs = placed.funcs;
    made.code.toplevels = placed.toplevels;
    made.laid = placed.laid;
    made
}

/// The random functions of the other passes' tests balance, whatever the loader has left to a
/// write, a return or a drop.
#[test]
fn every_random_function_is_checked() {
    let (fit, turns) = all_check(12_000, &|seed| {
        let steps = 3 + usize::try_from(seed % 50).expect("small");
        let params = 1 + u32::try_from(seed % 11).expect("small");
        let (body, misses) = expanded(random_function(seed + 900_000, params, steps))?;
        Some(loop_of(lay_out(body, &misses).expect("it is laid out")).expect("it is turned"))
    });
    assert!(fit > 500 && turns > 100, "{fit} {turns}");
}

/// So do those with what jumps go to in their place, and constants in the sums there.
#[test]
fn every_random_function_with_copies_is_checked() {
    let held = std::cell::Cell::new(0);
    let (fit, _) = all_check(600, &|seed| {
        let steps = 3 + usize::try_from(seed % 8).expect("small");
        let (body, misses) = expanded(random_sums(seed, 2, steps))?;
        let body = lay_out(body, &misses).expect("it is laid out");
        let body = loop_of(ahead::copy(body).expect("it fits")).expect("it is turned");
        let adds = |ins: &&Ins<VReg>| matches!(ins, Ins::IntAddK { .. });
        held.update(|n| n + body.ins.iter().filter(adds).count());
        Some(body)
    });
    assert!(fit > 400 && held.get() > 100, "{fit} {held:?}");
}

/// Check the functions that `make` makes of the seeds up to `n`. Gives how many there are, and how often they
/// have their first instructions again.
fn all_check(n: u64, make: &dyn Fn(u64) -> Option<Body>) -> (usize, usize) {
    let (mut fit, mut turns) = (0, 0);
    for seed in 0..n {
        let Some(body) = make(seed) else { continue };
        turns += body.turned.len();
        let enters = |ins: &Ins<VReg>| matches!(ins, Ins::Enter { .. });
        // Nothing there is to be called.
        let of_value =
            |ins: &Ins<VReg>| matches!(ins, Ins::CallValueFew { .. } | Ins::CallValue { .. });
        let calls = |ins: &Ins<VReg>| ins.calls() && !of_value(ins);
        if body.ins.iter().any(|ins| enters(ins) || calls(ins)) {
            continue;
        }
        fit += 1;
        let made = alone(body);
        made.each(|f| {
            assert_eq!(f.checks(), Ok(()), "seed {seed} {:?}", f.made.body.ins);
            assert_eq!(ways(f, 20_000).0, None, "seed {seed}");
        });
    }
    (fit, turns)
}

// Changes to one instruction at a time.

/// A change, and the registers that it is about.
struct Mutant {
    what: &'static str,
    regs: Vec<Reg>,
    ins: Ins<Reg>,
}

/// Every change of one mark of `ins` that is about where a value ends by itself. The sets and the
/// lists of registers that a change needs are added to `lists`.
fn marks(ins: &Ins<Reg>, lists: &mut Lists<Reg>, own: usize) -> Vec<Mutant> {
    let mut out = Vec::new();
    let mut add = |what, regs: Vec<Reg>, ins| out.push(Mutant { what, regs, ins });
    let mut jumps = false;
    ins.targets(lists, &mut |_| jumps = true);
    let all: &[Option<On>] = match jumps {
        true => &[None, Some(On::Every), Some(On::Next), Some(On::Jumping)],
        false => &[None, Some(On::Every)],
    };
    let mut ints = Vec::new();
    let mut other = *ins;
    other.int_sources(&mut |int| ints.push(*int));
    for (k, int) in ints.iter().enumerate() {
        for ends in all.iter().filter(|ends| **ends != int.ends) {
            let mut changed = *ins;
            let mut i = 0;
            changed.int_sources(&mut |int| {
                if i == k {
                    int.ends = *ends;
                }
                i += 1;
            });
            add("ends", vec![int.reg], changed);
        }
    }
    let end = u8::try_from(own.min(66)).expect("a byte");
    for r in (2..end).map(Reg) {
        let mut changed = *ins;
        if let Ins::Ret { src } = changed {
            let gone = Gone::default();
            changed = Ins::RetDrop { src, gone };
        }
        if let Ins::RetDrop { gone, .. } | Ins::RetClosure { gone, .. } = &mut changed {
            let mut regs = RegSet::default();
            gone.regs().for_each(|r| regs.add(r));
            match regs.has(r) {
                true => regs.remove(r),
                false => regs.add(r),
            }
            *gone = Gone::of(&mut regs);
            add("gone", vec![r], changed);
        }
        if let Ins::TailCallValueFew { gone, .. }
        | Ins::TailCallValue { gone, .. }
        | Ins::TailCallValueWide { gone, .. } = &mut changed
        {
            let mut regs = gone.regs(lists).to_vec();
            match regs.iter().position(|of| *of == r) {
                Some(at) => {
                    regs.remove(at);
                }
                None => regs.push(r),
            }
            let at = lists.gone.iter().position(|list| **list == *regs);
            let at = at.unwrap_or_else(|| {
                lists.gone.push(regs.into());
                lists.gone.len() - 1
            });
            *gone = GoneList(u16::try_from(at).expect("a few"));
            add("gone", vec![r], changed);
        }
    }
    if let Ins::Drop { reg } = ins {
        let gone = Ins::Count { block: BlockId(0) };
        add("no drop", vec![reg.0], gone);
        let list = u32::try_from(lists.regs.len()).expect("a few");
        lists.regs.push(Box::new([reg.0, reg.0]));
        let regs = DeadList(list);
        add("two drops", vec![reg.0], Ins::DropWide { regs });
    }
    out
}

/// Registers and whether each is marked.
type Marks = Vec<(Reg, bool)>;

/// The marks of what `ins` passes and writes, in the order of its operands.
fn passed_and_written(ins: &Ins<Reg>, lists: &Lists<Reg>) -> (Marks, Marks) {
    let mut passes = Vec::new();
    ins.operands(lists, &mut |r, role| {
        if let Role::Pass { moved } = role {
            passes.push((r, moved));
        }
    });
    // Those that have a form for each.
    let mut writes = Vec::new();
    let mut form = *ins;
    form.say_over(&mut |r, over| {
        writes.push((r, over));
        over
    });
    (passes, writes)
}

/// Turn mark `k` of those round, which may be in a list.
fn turn(ins: &mut Ins<Reg>, lists: &mut Lists<Reg>, k: usize) {
    let (passes, writes) = passed_and_written(ins, lists);
    let mut i = 0;
    ins.hand_over(lists, &mut |_, moved| {
        i += 1;
        moved != (i - 1 == k)
    });
    let mut i = passes.len();
    let turned = writes.len() + passes.len() > k;
    ins.say_over(&mut |_, over| {
        i += 1;
        over != (turned && i - 1 == k)
    });
}

/// `ins` with another register in the place of one it names, for a few kinds.
fn registers(ins: &Ins<Reg>, own: usize) -> Vec<Ins<Reg>> {
    let mut out = Vec::new();
    let others = |r: Reg| {
        let near = [r.0.wrapping_sub(1), r.0.wrapping_add(1), 2, 0, 1];
        let last = u8::try_from(own).unwrap_or(255);
        let all = near.into_iter().chain([last, last.wrapping_add(1)]);
        all.filter(move |o| *o != r.0).map(Reg)
    };
    match *ins {
        Ins::Const { dst, value } => out.extend(others(dst.0).map(|reg| Ins::Const {
            dst: Dst(reg),
            value,
        })),
        Ins::ConstOver { dst, value } => out.extend(others(dst.0).map(|reg| Ins::ConstOver {
            dst: Over(reg),
            value,
        })),
        Ins::Move { dst, src } => {
            out.extend(others(dst.0).map(|reg| Ins::Move { dst: Dst(reg), src }));
            out.extend(others(src.reg).map(|reg| Ins::Move {
                dst,
                src: super::super::Arg { reg, ..src },
            }));
        }
        Ins::MoveOver { dst, src } => {
            out.extend(others(dst.0).map(|reg| Ins::MoveOver {
                dst: Over(reg),
                src,
            }));
            out.extend(others(src.reg).map(|reg| Ins::MoveOver {
                dst,
                src: super::super::Arg { reg, ..src },
            }));
        }
        Ins::Drop { reg } => {
            out.extend(others(reg.0).map(|reg| Ins::Drop { reg: Dead(reg) }));
        }
        Ins::Field { dst, src, at } => {
            out.push(Ins::FieldLent { dst, src, at });
            out.extend(others(src.0).map(|reg| Ins::Field {
                dst,
                src: Src(reg),
                at,
            }));
            out.extend(others(dst.0).map(|reg| Ins::Field {
                dst: Dst(reg),
                src,
                at,
            }));
        }
        Ins::FieldLent { dst, src, at } => {
            let src_of = |reg| Ins::FieldLent {
                dst,
                src: Src(reg),
                at,
            };
            out.extend(others(src.0).map(src_of));
            out.extend(others(dst.0).map(|reg| Ins::FieldLent {
                dst: Dst(reg),
                src,
                at,
            }));
            out.push(Ins::Field { dst, src, at });
        }
        Ins::Call1Share { back, to, a } => {
            let of = |a| Ins::Call1Share { back, to, a };
            out.extend(others(a.reg).map(|reg| of(CallArg { reg, ..a })));
        }
        Ins::Call2Share { back, to, a, b } => {
            let b = CallArg { reg: a.reg, ..b };
            out.push(Ins::Call2Share { back, to, a, b });
        }
        Ins::Ret { src } => out.extend(others(src.0).map(|reg| Ins::Ret { src: Taken(reg) })),
        Ins::RetDrop { src, gone } => {
            out.extend(others(src.0).map(|reg| Ins::RetDrop {
                src: Taken(reg),
                gone,
            }));
            out.push(Ins::Ret { src });
        }
        Ins::Call1 { back, to, a } => {
            out.extend(others(a.reg).map(|reg| Ins::Call1 {
                back,
                to,
                a: Uncounted { reg, ..a },
            }));
        }
        Ins::Ctor2 { dst, ctor, fields } => {
            for other in others(fields[0].0) {
                let fields = [Taken(other), fields[1]];
                out.push(Ins::Ctor2 { dst, ctor, fields });
            }
        }
        Ins::Open2 { dsts, src, like } => {
            out.extend(others(src.0).map(|reg| Ins::Open2 {
                dsts,
                src: Taken(reg),
                like,
            }));
        }
        Ins::OpenSome2 { dsts, src, like } => {
            out.extend(others(src.0).map(|reg| Ins::OpenSome2 {
                dsts,
                src: Taken(reg),
                like,
            }));
        }
        _ => {}
    }
    out
}

/// A call by name with one of its arguments, of the first eight, passed in another way.
fn passed_otherwise(ins: &Ins<Reg>, lists: &mut Lists<Reg>) -> Vec<Ins<Reg>> {
    let mut out = Vec::new();
    let uncounted = |a: Uncounted<Reg>| match a.lent {
        true => CallArg::lends(a.reg),
        false => CallArg::takes(a.reg),
    };
    let (back, to, args) = match *ins {
        Ins::Call1 { back, to, a } => (back, to, vec![uncounted(a)]),
        Ins::Call2 { back, to, a, b } => (back, to, [a, b].map(uncounted).to_vec()),
        Ins::Call3 { back, to, a, b, c } => (back, to, [a, b, c].map(uncounted).to_vec()),
        Ins::Call4 { back, to, args } => (back, to, args.each().map(uncounted).to_vec()),
        Ins::Call1Share { back, to, a } => (back, to, vec![a]),
        Ins::Call2Share { back, to, a, b } => (back, to, vec![a, b]),
        Ins::Call3Share { back, to, a, b, c } => (back, to, vec![a, b, c]),
        Ins::Call { dst, own, to, args } => (Back::new(own, dst), to, args.iter().collect()),
        Ins::CallWide { dst, own, to, args } => {
            (Back::new(own, dst), to, args.args(lists).to_vec())
        }
        _ => return out,
    };
    let (dst, own) = (back.dst(), back.own());
    let ways = [CallArg::takes, CallArg::shares, CallArg::lends];
    for (i, was) in args.iter().enumerate().take(8) {
        for now in ways.map(|way| way(was.reg)) {
            if now == *was {
                continue;
            }
            let mut args = args.clone();
            args[i] = now;
            out.push(match *args {
                [a] => Ins::Call1Share { back, to, a },
                [a, b] => Ins::Call2Share { back, to, a, b },
                [a, b, c] => Ins::Call3Share { back, to, a, b, c },
                _ => match CallArgs::new(&args) {
                    Some(args) => Ins::Call { dst, own, to, args },
                    None => {
                        let list = u32::try_from(lists.calls.len()).expect("a few");
                        lists.calls.push(args.into());
                        let args = CallList(list);
                        Ins::CallWide { dst, own, to, args }
                    }
                },
            });
        }
    }
    out
}

/// Each change of a mark is refused, but for one of a register that holds no reference, and one
/// that has a value end further on, at something that gives it up all the same. What else is not
/// refused, a drop in another place and another register read, is right on every way. And whatever
/// a way finds wrong is refused.
#[test]
fn a_changed_instruction_is_refused() {
    let mut seen = BTreeSet::new();
    let (mut refused, mut plain, mut dead, mut later) = (0, 0, 0, 0);
    let mut listed = 0;
    let (mut others, mut right, mut moved, mut still) = (0, 0, 0, 0);
    every_program(&mut |program, what| {
        let mut made = made(program);
        let mut work = Vec::new();
        let mut i = 0;
        made.each(|f| {
            if seen.insert(f.made.entry.name.clone()) {
                work.push((i, f.made.body.ins.len(), f.made.entry.own.len()));
            }
            i += 1;
        });
        for (i, len, own) in work {
            let mut held = BTreeMap::new();
            let mut real = Vec::new();
            made.nth(i, |f| {
                f.check(&mut Scratch::default(), Some(&mut held))
                    .expect("it is right");
                real.extend((0..len).map(|at| f.laid.real(at).expect("a place")));
            });
            // A call's map is of while its callee runs, so what it passes is not there.
            let owns = |pc: usize, r: &Reg| {
                held.get(&u32::try_from(pc).expect("a place"))
                    .map(|map: &Map| map.held.has(*r))
            };
            for at in 0..len {
                let pc = real[at];
                let was = made.code.ins[pc];
                for mutant in marks(&was, &mut made.code.lists, own) {
                    made.code.ins[pc] = mutant.ins;
                    let found = made.nth(i, |f| (f.checks().is_err(), ways(f, 400).0));
                    let what = || format!("{what} {i} {at} {was:?} {}", mutant.what);
                    match found {
                        (true, _) => refused += 1,
                        (false, Some(bad)) => panic!("{} {bad:?}", what()),
                        (false, None) => match owns(pc, &mutant.regs[0]) {
                            None => dead += 1,
                            Some(false) => plain += 1,
                            // It ends all the same, at what ends the frame.
                            Some(true) if ["ends", "no drop"].contains(&mutant.what) => later += 1,
                            Some(true) => panic!("{} is not refused", what()),
                        },
                    }
                }
                let (passes, writes) = passed_and_written(&was, &made.code.lists);
                let all = passes.iter().map(|p| (p, "moved"));
                let all = all.chain(writes.iter().map(|w| (w, "over")));
                for (k, ((r, mark), what)) in all.enumerate() {
                    let mut ins = was;
                    turn(&mut ins, &mut made.code.lists, k);
                    made.code.ins[pc] = ins;
                    let found = made.nth(i, |f| (f.checks().is_err(), ways(f, 400).0));
                    match (found, owns(pc, r)) {
                        ((true, _), _) => refused += 1,
                        ((false, Some(bad)), _) => panic!("{was:?} {what} {r} {bad:?}"),
                        ((false, None), None) => dead += 1,
                        ((false, None), Some(false)) => plain += 1,
                        // It ends further on, at what gives it up all the same.
                        ((false, None), Some(true)) if what == "moved" && *mark => later += 1,
                        ((false, None), Some(true)) => panic!("{was:?} {what} {r}"),
                    }
                    listed += usize::from(was.op().name().contains("Wide"));
                    let mut back = made.code.ins[pc];
                    turn(&mut back, &mut made.code.lists, k);
                    made.code.ins[pc] = was;
                }
                let calls = passed_otherwise(&was, &mut made.code.lists);
                for mutant in registers(&was, own).into_iter().chain(calls) {
                    made.code.ins[pc] = mutant;
                    match made.nth(i, |f| (f.checks().is_err(), ways(f, 400).0)) {
                        (true, _) => others += 1,
                        (false, None) => right += 1,
                        (false, Some(bad)) => panic!("{what} {i} {at} {mutant:?} {bad:?}"),
                    }
                }
                made.code.ins[pc] = was;
                // A drop in the place of its neighbour.
                if let (Ins::Drop { .. }, Some(next)) = (was, real.get(at + 1).copied()) {
                    made.code.ins.swap(pc, next);
                    match made.nth(i, |f| (f.checks().is_err(), ways(f, 400).0)) {
                        (true, _) => moved += 1,
                        (false, None) => still += 1,
                        (false, Some(bad)) => panic!("{what} {i} {at} {bad:?}"),
                    }
                    made.code.ins.swap(pc, next);
                }
            }
        }
    });
    let counts = [
        refused, plain, dead, later, listed, others, right, moved, still,
    ];
    assert!(
        refused > 10 * plain && dead == 0 && later < 150,
        "{counts:?}"
    );
    assert!(others > right && moved > 0, "{counts:?}");
}

/// A function of two parameters, of which the first may be a big Int and the second any cell. Its
/// frame has six registers, and what it writes may be anything.
fn small(ins: &[Ins<Reg>], closure: ReadsClosure) -> Made {
    let mut body = Fitted::bad("f".to_string(), 2, 1, Lent::NONE, super::super::WhyId(0)).body;
    body.ins = vec![
        Ins::Bad {
            why: super::super::WhyId(0)
        };
        ins.len()
    ];
    body.own = Room(6);
    body.closure = closure;
    body.params = vec![VReg(0), VReg(1)];
    body.kinds = vec![Some(Makes::Int), Some(Makes::Any)];
    let mut made = alone(body);
    let start = made.code.funcs.get(FuncIdx(0)).expect("it").pc.index();
    made.code.ins.truncate(start);
    made.code.ins.extend_from_slice(ins);
    made
}

/// What is wrong with a function of these instructions.
fn wrong(ins: &[Ins<Reg>]) -> Result<(), Found> {
    small(ins, ReadsClosure::Nothing).nth(0, |f| f.checks())
}

const START: u32 = 1;

fn give_back(src: u8, gone: &[u8]) -> Ins<Reg> {
    let mut regs = RegSet::default();
    gone.iter().for_each(|r| regs.add(Reg(*r)));
    let (src, gone) = (Taken(Reg(src)), Gone::of(&mut regs));
    match gone.none() {
        true => Ins::Ret { src },
        false => Ins::RetDrop { src, gone },
    }
}

fn constant(reg: u8, over: bool) -> Ins<Reg> {
    let value = crate::value::Value::NIL;
    match over {
        true => Ins::ConstOver {
            dst: Over(Reg(reg)),
            value,
        },
        false => Ins::Const {
            dst: Dst(Reg(reg)),
            value,
        },
    }
}

fn drop(r: u8) -> Ins<Reg> {
    Ins::Drop { reg: Dead(Reg(r)) }
}

fn call(a: u8, own: u16, to: u32) -> Ins<Reg> {
    let args = [Reg(a), Reg(3)].map(CallArg::takes);
    let args = CallArgs::new(&args).expect("two");
    Ins::Call {
        dst: Dst(Reg(4)),
        own: Room(own),
        to: EntryPc(to),
        args,
    }
}

/// Each rule refuses a function that breaks it, at the instruction that does, and the rest of the
/// function is right.
#[test]
fn each_rule_refuses_what_breaks_it() {
    let r = Reg;
    assert_eq!(wrong(&[give_back(2, &[3])]), Ok(()));
    assert_eq!(wrong(&[drop(2), give_back(3, &[])]), Ok(()));
    let over = [constant(3, true), give_back(3, &[2])];
    assert_eq!(wrong(&over), Ok(()));
    assert_eq!(wrong(&[give_back(4, &[2, 3])]), Err((0, Wrong::Read(r(4)))));
    let read_again = [drop(2), give_back(2, &[3])];
    assert_eq!(wrong(&read_again), Err((1, Wrong::Read(r(2)))));
    let twice = [drop(2), drop(2), give_back(3, &[])];
    assert_eq!(wrong(&twice), Err((1, Wrong::NotHeld(r(2)))));
    let too_much = [give_back(2, &[3, 4])];
    assert_eq!(wrong(&too_much), Err((0, Wrong::NotHeld(r(4)))));
    let itself = [give_back(2, &[2, 3])];
    assert_eq!(wrong(&itself), Err((0, Wrong::NotHeld(r(2)))));
    let quietly = [constant(3, false), give_back(3, &[2])];
    assert_eq!(wrong(&quietly), Err((0, Wrong::Over(r(3)))));
    let nothing = [constant(4, true), give_back(3, &[2])];
    assert_eq!(wrong(&nothing), Err((0, Wrong::NotOver(r(4)))));
    let plain = [constant(4, false), constant(4, true), give_back(3, &[2])];
    assert_eq!(wrong(&plain), Err((1, Wrong::NotOver(r(4)))));
    let like = Layout::new(super::super::tests::a_ctor(), 2).unshared();
    let (dsts, src) = ([4, 4].map(|to| Dst(r(to))), Taken(r(3)));
    let open = Ins::Open2 { dsts, src, like };
    let found = wrong(&[open, give_back(4, &[2])]);
    assert_eq!(found, Err((0, Wrong::Twice(r(4)))));
    let dsts = Fields::all(&dsts);
    let open = Ins::OpenSome2 { dsts, src, like };
    let found = wrong(&[open, give_back(4, &[2])]);
    assert_eq!(found, Err((0, Wrong::Twice(r(4)))));
    assert_eq!(wrong(&[give_back(2, &[])]), Err((0, Wrong::Left(r(3)))));
    for no_place in [0, 1] {
        let ins = [constant(no_place, false), give_back(2, &[3])];
        assert_eq!(wrong(&ins), Err((0, Wrong::NoPlace(r(no_place)))));
    }
    let past = [constant(6, false), call(2, 6, START), give_back(4, &[])];
    assert_eq!(wrong(&past), Err((1, Wrong::NoPlace(r(6)))));
    let captures = Ins::GetCapture {
        dst: Dst(r(4)),
        at: CaptureAt::new(0),
    };
    let reads = [captures, give_back(4, &[2, 3])];
    assert_eq!(wrong(&reads), Err((0, Wrong::Closure)));
    // One that keeps its closure gives it up with what it returns.
    let kept = |ins: &[Ins<Reg>]| small(ins, ReadsClosure::Captures).nth(0, |f| f.checks());
    assert_eq!(kept(&reads), Err((1, Wrong::Left(CLOSURE))));
    let Ins::RetDrop { src, gone } = give_back(4, &[2, 3]) else {
        panic!("it is a return");
    };
    let back = Ins::RetClosure { src, gone };
    assert_eq!(kept(&[captures, back]), Ok(()));
    assert_eq!(wrong(&[constant(4, false), back]), Err((1, Wrong::Closure)));
    // Nor is it called by name, which would leave it with none.
    let by_name = kept(&[call(2, 6, START), back]);
    assert_eq!(by_name, Err((0, Wrong::Callee)));
    let calls = |ins| wrong(&[ins, give_back(4, &[])]);
    assert_eq!(calls(call(2, 6, START)), Ok(()));
    assert_eq!(calls(call(2, 6, START + 1)), Err((0, Wrong::Callee)));
    assert_eq!(calls(call(2, 7, START)), Err((0, Wrong::Frame)));
    // It may keep less of the frame, but for the link and the closure and what it still holds.
    assert_eq!(calls(call(2, 2, START)), Ok(()));
    assert_eq!(calls(call(2, 1, START)), Err((0, Wrong::Frame)));
    let args = [r(2), r(4)].map(CallArg::takes);
    let holds_more = Ins::Call {
        dst: Dst(r(4)),
        own: Room(3),
        to: EntryPc(START),
        args: CallArgs::new(&args).expect("two"),
    };
    let held = [constant(4, false), holds_more, give_back(4, &[3])];
    assert_eq!(wrong(&held), Err((1, Wrong::NoPlace(r(3)))));
    let written = [constant(5, false), call(2, 5, START), give_back(5, &[4])];
    assert_eq!(wrong(&written), Err((2, Wrong::Read(r(5)))));
    let one = Ins::Call1 {
        back: Back::new(Room(6), Dst(r(4))),
        to: EntryPc(START),
        a: Uncounted::takes(r(2)),
    };
    assert_eq!(wrong(&[one, give_back(4, &[3])]), Err((0, Wrong::Arity)));
    let long = Ins::Call0 {
        back: Back::new(Room(7), Dst(r(4))),
        to: EntryPc(START),
    };
    assert_eq!(
        wrong(&[long, give_back(4, &[2, 3])]),
        Err((0, Wrong::Frame))
    );
    // It goes on past its end, or jumps there.
    assert_eq!(wrong(&[constant(4, false)]), Err((0, Wrong::Target)));
    let jump = |to: u32| Ins::Jump { to: Pc(START + to) };
    assert_eq!(wrong(&[jump(1)]), Err((0, Wrong::Target)));
    assert_eq!(wrong(&[jump(0)]), Ok(()));
    let round = [constant(4, false), constant(4, false), jump(1)];
    assert_eq!(wrong(&round), Err((1, Wrong::Loop)));
    // A turn may not leave a cell behind, nor an argument out.
    let turn = [constant(4, false), drop(2), constant(2, false), jump(0)];
    assert_eq!(wrong(&turn), Ok(()));
    let field = Ins::Field {
        dst: Dst(r(4)),
        src: Src(r(3)),
        at: FieldAt::new(0),
    };
    assert_eq!(wrong(&[field, jump(0)]), Err((1, Wrong::Left(r(4)))));
    assert_eq!(wrong(&[drop(2), jump(0)]), Err((1, Wrong::Read(r(2)))));
}

/// What is wrong with a function of these instructions, once `change` has changed what it was made
/// of and the lists it names.
fn wrong_when(
    ins: &[Ins<Reg>],
    change: impl FnOnce(&mut Body, &mut Lists<Reg>),
) -> Result<(), Found> {
    let mut made = small(ins, ReadsClosure::Nothing);
    let of = made.funcs.get_mut(FuncIdx(0)).expect("a function");
    change(&mut of.body, &mut made.code.lists);
    made.nth(0, |f| f.checks())
}

/// `r4` with whatever the cell in `r3` holds.
fn field(to: u8, over: bool) -> Ins<Reg> {
    let (src, index) = (Src(Reg(3)), 0);
    match over {
        true => Ins::FieldOver {
            dst: Over(Reg(to)),
            src,
            at: FieldAt::new(index),
        },
        false => Ins::Field {
            dst: Dst(Reg(to)),
            src,
            at: FieldAt::new(index),
        },
    }
}

/// A jump into another function takes what is in its parameters and nothing else with it.
#[test]
fn a_function_is_entered_with_its_parameters_alone() {
    let enter = |to| Ins::Enter { to: EntryPc(to) };
    assert_eq!(wrong(&[enter(START)]), Ok(()));
    assert_eq!(wrong(&[enter(START + 1)]), Err((0, Wrong::Callee)));
    assert_eq!(
        wrong(&[drop(2), enter(START)]),
        Err((1, Wrong::Read(Reg(2))))
    );
    let held = [field(4, false), enter(START)];
    assert_eq!(wrong(&held), Err((1, Wrong::Left(Reg(4)))));
    let given_up = [field(4, false), drop(4), enter(START)];
    assert_eq!(wrong(&given_up), Ok(()));
    let by_name = [enter(START)];
    let kept = small(&by_name, ReadsClosure::Captures).nth(0, |f| f.checks());
    assert_eq!(kept, Err((0, Wrong::Callee)));
}

/// A tail call of a value gives up the whole frame, and says what of it.
#[test]
fn a_tail_call_of_a_value_gives_up_its_frame() {
    let leave = Ins::TailCallValue {
        callee: Arg::moved(Reg(3)),
        args: Args::new(&[]).expect("none"),
        gone: GoneList(0),
    };
    let gives = |ins: &[Ins<Reg>], gone: &[u8]| {
        let regs: Box<[Reg]> = gone.iter().copied().map(Reg).collect();
        wrong_when(ins, |_, lists| lists.gone = vec![regs])
    };
    assert_eq!(gives(&[leave], &[2]), Ok(()));
    assert_eq!(gives(&[leave], &[]), Err((0, Wrong::Left(Reg(2)))));
    assert_eq!(gives(&[leave], &[2, 3]), Err((0, Wrong::NotHeld(Reg(3)))));
    assert_eq!(gives(&[leave], &[2, 5]), Err((0, Wrong::NotHeld(Reg(5)))));
    let held = [field(4, false), leave];
    assert_eq!(gives(&held, &[2]), Err((1, Wrong::Left(Reg(4)))));
    assert_eq!(gives(&held, &[2, 4]), Ok(()));
}

/// What ends a frame gives up none of the registers past it, which it does not look at.
#[test]
fn a_frame_ends_at_its_last_register() {
    let past = Err((1, Wrong::NoPlace(Reg(6))));
    assert_eq!(wrong(&[field(6, false), give_back(2, &[3, 6])]), past);
    let given_up = [field(6, false), drop(6), give_back(2, &[3])];
    assert_eq!(wrong(&given_up), Ok(()));
    let leave = Ins::TailCallValue {
        callee: Arg::moved(Reg(3)),
        args: Args::new(&[Arg::moved(Reg(6))]).expect("one"),
        gone: GoneList(0),
    };
    let of = |regs: &[u8]| -> Vec<Box<[Reg]>> { vec![regs.iter().copied().map(Reg).collect()] };
    // As an argument it goes with the call.
    let ins = [field(6, false), leave];
    let passed = wrong_when(&ins, |_, lists| lists.gone = of(&[2]));
    assert_eq!(passed, Ok(()));
    let ins = [field(7, false), field(6, false), leave];
    let dropped = wrong_when(&ins, |_, lists| lists.gone = of(&[2, 7]));
    assert_eq!(dropped, Err((2, Wrong::NoPlace(Reg(7)))));
}

/// A turn leaves nothing behind but its parameters, not even an Int, and what a turn before had in
/// a register is stale.
#[test]
fn a_turn_leaves_nothing() {
    let sum = Ins::IntAddK {
        dst: Dst(Reg(4)),
        a: super::super::IntSrc::kept(Reg(2)),
        k: crate::value::Amount::of(1),
    };
    let again = Ins::Jump { to: Pc(START) };
    let left = Err((1, Wrong::Left(Reg(4))));
    assert_eq!(wrong(&[sum, again]), left);
    assert_eq!(wrong(&[sum, drop(4), again]), Ok(()));
    assert_eq!(wrong(&[field(4, false), again]), left);
    assert_eq!(wrong(&[constant(4, false), again]), Ok(()));
    assert_eq!(
        wrong(&[give_back(4, &[2, 3])]),
        Err((0, Wrong::Read(Reg(4))))
    );
    let over = [constant(4, true), again];
    assert_eq!(wrong(&over), Err((0, Wrong::NotOver(Reg(4)))));
}

/// A register that holds a reference when the run came one way, and may hold a stale word when it
/// came another, can be neither given up nor left, nor written over. It may be when the other way
/// has what is no cell for certain: a value that has no reference, one that was there and is not
/// read any more, or an Int that ended where it was looked at.
#[test]
fn what_may_be_stale_is_not_given_up() {
    let r = Reg;
    let test = |to: u32| Ins::JumpIfFalse {
        cond: Src(r(5)),
        to: Pc(START + to),
    };
    let int = |ends| super::super::IntSrc { reg: r(2), ends };
    // Register 4 has a field's value on the one side and what `other` leaves on the other.
    let met = |other: &[Ins<Reg>], end: &[Ins<Reg>]| {
        let there = u32::try_from(other.len()).expect("a few") + 3;
        let mut ins = vec![constant(5, false), test(there)];
        ins.extend(other);
        ins.push(Ins::Jump {
            to: Pc(START + there + 1),
        });
        ins.push(field(4, false));
        ins.extend(end);
        wrong(&ins)
    };
    let at = |other: &[Ins<Reg>], i: usize| other.len() + 4 + i;
    let (gone, kept) = (give_back(2, &[3, 4]), give_back(2, &[3]));
    let taken = [
        field(4, false),
        Ins::Ctor1 {
            dst: Dst(r(5)),
            ctor: ReadyCtor::new(super::super::tests::a_ctor(), 1),
            fields: [Taken(r(4))],
        },
        drop(5),
    ];
    let dropped = [field(4, false), drop(4)];
    let stale: [&[Ins<Reg>]; 3] = [&[], &taken, &dropped];
    for other in stale {
        let torn = |i| Err((at(other, i), Wrong::Torn(r(4))));
        assert_eq!(met(other, &[gone]), torn(0));
        assert_eq!(met(other, &[kept]), Err((at(other, 0), Wrong::Left(r(4)))));
        assert_eq!(met(other, &[drop(4), kept]), torn(0));
        assert_eq!(met(other, &[constant(4, true), kept]), torn(0));
        let over = Err((at(other, 0), Wrong::Over(r(4))));
        assert_eq!(met(other, &[constant(4, false), kept]), over);
        let again = Ins::Jump { to: Pc(START) };
        assert_eq!(met(other, &[again]), Err((at(other, 0), Wrong::Left(r(4)))));
        let short = Ins::Call {
            dst: Dst(r(5)),
            own: Room(4),
            to: EntryPc(START),
            args: CallArgs::new(&[2, 3].map(|v| CallArg::shares(r(v)))).expect("two"),
        };
        let above = Err((at(other, 0), Wrong::NoPlace(r(4))));
        assert_eq!(met(other, &[short, gone]), above);
        assert_eq!(
            met(other, &[give_back(4, &[2, 3])]),
            Err((at(other, 0), Wrong::Read(r(4))))
        );
    }
    let nil = [constant(4, false)];
    let held = [field(4, false)];
    for other in [&nil[..], &held[..]] {
        assert_eq!(met(other, &[gone]), Ok(()));
        assert_eq!(met(other, &[kept]), Err((at(other, 0), Wrong::Left(r(4)))));
        assert_eq!(met(other, &[drop(4), kept]), Ok(()));
        assert_eq!(met(other, &[constant(4, true), kept]), Ok(()));
    }
    // An Int that ends where it is looked at, on one way alone.
    let compare = |ends| Ins::JumpUnlessIntEqK {
        a: int(ends),
        k: crate::value::IntWord::of(1),
        to: Pc(START + 2),
    };
    let left = |ends, gone: &[u8]| wrong(&[compare(ends), constant(4, false), give_back(3, gone)]);
    assert_eq!(left(None, &[2]), Ok(()));
    assert_eq!(left(Some(On::Next), &[2]), Ok(()));
    assert_eq!(left(Some(On::Jumping), &[2]), Ok(()));
    assert_eq!(left(Some(On::Every), &[2]), Err((2, Wrong::NotHeld(r(2)))));
    assert_eq!(left(Some(On::Every), &[]), Ok(()));
    assert_eq!(left(Some(On::Next), &[]), Err((2, Wrong::Left(r(2)))));
    // What is past the frame is its callees' to write, so nothing is known of it behind a call.
    let call = call(2, 6, START);
    let past = [
        constant(6, false),
        constant(7, false),
        call,
        give_back(4, &[]),
    ];
    assert_eq!(wrong(&past), Err((2, Wrong::NoPlace(r(7)))));
    // Not even that it holds no cell.
    let emptied = Ins::JumpUnlessIntEqK {
        a: super::super::IntSrc {
            reg: r(7),
            ends: Some(On::Every),
        },
        k: crate::value::IntWord::of(1),
        to: Pc(START + 4),
    };
    let one_way = |before: Ins<Reg>| {
        let on = Ins::Jump { to: Pc(START + 8) };
        let ways = [test(6), constant(7, false), emptied, before, on];
        let other = [field(7, false), field(4, false)];
        let end = [drop(7), give_back(2, &[3, 4])];
        wrong(&[&[constant(5, false)], &ways[..], &other, &end].concat())
    };
    let shared = [2, 3].map(|v| CallArg::shares(r(v)));
    let call = Ins::Call {
        dst: Dst(r(4)),
        own: Room(6),
        to: EntryPc(START),
        args: CallArgs::new(&shared).expect("two"),
    };
    assert_eq!(one_way(call), Err((8, Wrong::Torn(r(7)))));
    assert_eq!(one_way(field(4, false)), Ok(()));
}

/// What has no reference is where it was when something has taken it, and may be read and taken
/// again.
#[test]
fn what_has_no_reference_may_be_taken_again() {
    let r = Reg;
    let made = |to: u8, of: u8| Ins::Ctor2 {
        dst: Dst(r(to)),
        ctor: ReadyCtor::new(super::super::tests::a_ctor(), 2),
        fields: [Taken(r(of)), Taken(r(of))],
    };
    let twice = [constant(4, false), made(4, 4), give_back(4, &[2, 3])];
    assert_eq!(wrong(&twice), Ok(()));
    let again = [constant(4, false), made(5, 4), give_back(4, &[2, 3, 5])];
    assert_eq!(wrong(&again), Ok(()));
    let counted = [made(4, 3), give_back(4, &[2])];
    assert_eq!(wrong(&counted), Err((0, Wrong::Read(r(3)))));
    let given_up = [constant(4, false), drop(4), give_back(2, &[3])];
    assert_eq!(wrong(&given_up), Err((1, Wrong::NotHeld(r(4)))));
}

/// A register that a probe writes is as it was where the probe jumps.
#[test]
fn a_miss_writes_nothing() {
    let get = |over| {
        let mut ins = Ins::ArrayGet {
            dst: MaybeAnyHit::new(Some(Reg(4))),
            src: Src(Reg(3)),
            index: Src(Reg(2)).into(),
            miss: Pc(START + 2),
        };
        ins.say_over(&mut |_, _| over);
        ins
    };
    let ways = |first: &[Ins<Reg>], on: Ins<Reg>, jumping: Ins<Reg>| {
        let at = START + u32::try_from(first.len()).expect("a few");
        let mut ins = first.to_vec();
        ins.push(get(!first.is_empty()));
        if let Some(Ins::ArrayGet { miss, .. }) = ins.last_mut() {
            *miss = Pc(at + 2);
        }
        ins.extend([on, jumping]);
        wrong(&ins)
    };
    let (hit, miss) = (give_back(4, &[2, 3]), give_back(2, &[3]));
    assert_eq!(ways(&[], hit, miss), Ok(()));
    assert_eq!(ways(&[], miss, miss), Err((1, Wrong::Left(Reg(4)))));
    assert_eq!(ways(&[], hit, hit), Err((2, Wrong::Read(Reg(4)))));
    let full = [field(4, false)];
    assert_eq!(ways(&full, hit, give_back(2, &[3, 4])), Ok(()));
    assert_eq!(ways(&full, hit, miss), Err((3, Wrong::Left(Reg(4)))));
    let ins = [get(true), hit, miss];
    assert_eq!(wrong(&ins), Err((0, Wrong::NotOver(Reg(4)))));
}

/// Where only a value that has no fields goes, its register has nothing to give up.
#[test]
fn a_value_with_no_fields_is_let_go() {
    use crate::value::{Tag, Value};
    let test = |tag| Ins::JumpUnlessTag {
        src: Src(Reg(3)),
        tag,
        to: Pc(START + 2),
    };
    let (held, let_go) = (give_back(2, &[3]), give_back(2, &[]));
    let of_ins = |tag| Ins::JumpUnlessTag {
        src: Src(VReg(1)),
        tag,
        to: Label(0),
    };
    let variant = scarlet_ir::core_ir::VariantRef {
        type_id: scarlet_ir::TypeId(7),
        variant_idx: 1,
    };
    let (full, plain) = (Tag::of_cell(1), Value::nullary(variant).tag());
    let ways = |tag, on, jumping, word: bool| {
        wrong_when(&[test(tag), on, jumping], |body, _| {
            body.ins[0] = of_ins(tag);
            body.labels = vec![2];
            body.words = match word {
                true => vec![Label(0)],
                false => Vec::new(),
            };
        })
    };
    let left = |at| Err((at, Wrong::Left(Reg(3))));
    let not = |at| Err((at, Wrong::NotHeld(Reg(3))));
    assert_eq!(ways(full, held, held, false), Ok(()));
    assert_eq!(ways(full, held, let_go, false), left(2));
    assert_eq!(ways(full, held, let_go, true), Ok(()));
    assert_eq!(ways(full, held, held, true), not(2));
    assert_eq!(ways(plain, let_go, held, false), Ok(()));
    assert_eq!(ways(plain, let_go, let_go, true), Ok(()));
    assert_eq!(ways(plain, held, held, false), not(1));
    // A switch, and one whose place is for another value too.
    let table = super::super::ins::Table { last: 2, first: 0 };
    let switches = |first, second, words: &[u32]| {
        let switch = Ins::Switch {
            src: Src(Reg(3)),
            table,
        };
        wrong_when(&[switch, first, second], |body, lists| {
            lists.tables = [1, 2, 1].map(|at| Pc(START + at)).to_vec();
            body.lists.tables = [0, 1, 2].map(Label).to_vec();
            body.ins[0] = Ins::Switch {
                src: Src(VReg(1)),
                table,
            };
            body.labels = vec![1, 2, 1];
            body.words = words.iter().copied().map(Label).collect();
        })
    };
    assert_eq!(switches(held, held, &[]), Ok(()));
    assert_eq!(switches(held, let_go, &[1]), Ok(()));
    assert_eq!(switches(let_go, held, &[0]), left(1));
    assert_eq!(switches(let_go, held, &[0, 2]), Ok(()));
    assert_eq!(switches(let_go, let_go, &[0, 1, 2]), Ok(()));
    assert_eq!(switches(held, let_go, &[0, 1]), Ok(()));
}

/// The two parameters of [`small`] are an Int and anything. A loop of it that counts the first down,
/// with its test at both ends, and what `change` makes of that.
fn turned(change: impl FnOnce(&mut Vec<Ins<Reg>>, &mut Vec<Turn>)) -> Result<(), Found> {
    use crate::value::{Amount, SmallInt};
    let zero = SmallInt::new(0).expect("small").word();
    let one = Amount::new(SmallInt::new(1).expect("small")).expect("above 0");
    let until = |ends| Ins::JumpUnlessIntEqK {
        a: IntSrc { reg: Reg(2), ends },
        k: zero,
        to: Pc(START + 2),
    };
    let mut ins = vec![
        until(Some(On::Next)),
        give_back(3, &[]),
        Ins::IntSubK {
            dst: Dst(Reg(2)),
            a: IntSrc {
                reg: Reg(2),
                ends: Some(On::Every),
            },
            k: one,
        },
        until(Some(On::Next)),
        Ins::Jump { to: Pc(START + 1) },
    ];
    let mut turned = vec![Turn {
        kept: 0,
        from: 3,
        test: 3,
        last: 4,
    }];
    change(&mut ins, &mut turned);
    let mut of = small(&ins, ReadsClosure::Nothing);
    of.funcs.get_mut(FuncIdx(0)).expect("it").body.turned = turned;
    of.nth(0, |f| f.checks())
}

/// A loop may end in the test that it starts with, where the registers are as they are at the
/// start, and leave them as they are behind it.
#[test]
fn a_loop_may_end_in_its_test() {
    let at = |at: u32| Pc(START + at);
    assert_eq!(turned(|_, _| {}), Ok(()));
    // One that is not said to be there is a loop like any.
    assert_eq!(turned(|_, turned| turned.clear()), Err((1, Wrong::Loop)));
    // What it goes back with has to be what comes there.
    let other = |ins: &mut Vec<Ins<Reg>>, _: &mut Vec<Turn>| {
        if let Ins::JumpUnlessIntEqK { a, .. } = &mut ins[3] {
            a.ends = Some(On::Every);
        }
    };
    assert_eq!(turned(other), Err((3, Wrong::Turn)));
    let kept = |ins: &mut Vec<Ins<Reg>>, _: &mut Vec<Turn>| {
        if let Ins::JumpUnlessIntEqK { a, .. } = &mut ins[3] {
            a.ends = None;
        }
    };
    assert_eq!(turned(kept), Err((4, Wrong::Turn)));
    let swapped = |ins: &mut Vec<Ins<Reg>>, _: &mut Vec<Turn>| {
        ins[4] = Ins::Jump { to: at(2) };
    };
    assert_eq!(turned(swapped), Err((3, Wrong::Turn)));
    // What is held where it starts again is what the function is called with, and no more.
    let more = |ins: &mut Vec<Ins<Reg>>, _: &mut Vec<Turn>| ins[2] = field(4, false);
    assert_eq!(turned(more), Err((3, Wrong::Left(Reg(4)))));
    let less = |ins: &mut Vec<Ins<Reg>>, _: &mut Vec<Turn>| ins[2] = drop(3);
    assert_eq!(turned(less), Err((3, Wrong::Read(Reg(3)))));
    // It does not go where nothing else does.
    let nowhere = |ins: &mut Vec<Ins<Reg>>, _: &mut Vec<Turn>| {
        ins[4] = Ins::Jump { to: at(5) };
        ins.push(give_back(3, &[]));
    };
    assert_eq!(turned(nowhere), Err((4, Wrong::Loop)));
    // Where there is no jump, the same goes for what comes next.
    let next = |gone: &[u8], other: &[Ins<Reg>]| {
        turned(|ins, turned| {
            let k = crate::value::SmallInt::new(0).expect("small").word();
            let a = IntSrc::kept(Reg(2));
            ins[0] = Ins::JumpUnlessIntEqK { a, k, to: at(4) };
            ins.remove(1);
            ins[2] = Ins::JumpUnlessIntNeK { a, k, to: at(1) };
            ins.truncate(3);
            ins.push(give_back(3, gone));
            ins.extend(other);
            turned[0] = Turn {
                kept: 0,
                from: 2,
                test: 2,
                last: 2,
            };
        })
    };
    let there = Ins::Jump { to: at(3) };
    assert_eq!(next(&[2], &[there]), Ok(()));
    assert_eq!(next(&[2], &[give_back(3, &[2])]), Err((2, Wrong::Loop)));
    let more = [field(4, false), there];
    assert_eq!(next(&[2, 4], &more), Err((2, Wrong::Turn)));
}

/// So it may with the other test for a constructor. What is no cell where the first goes on or
/// jumps is none where the other jumps or goes on.
#[test]
fn a_loop_may_end_in_the_other_test_for_a_constructor() {
    use crate::value::{Tag, Value};
    let variant = scarlet_ir::core_ir::VariantRef {
        type_id: scarlet_ir::TypeId(7),
        variant_idx: 1,
    };
    let plain = Value::nullary(variant).tag();
    let goes = |tag: Tag, at_end: Tag, word: bool, on: Label, gone: [&[u8]; 2]| {
        let to = |at: u32| Pc(START + at);
        let src = Src(Reg(3));
        let ins = [
            Ins::JumpUnlessTag {
                src,
                tag,
                to: to(4),
            },
            // What is there goes on being there, if it is a cell.
            Ins::JumpIfFalse {
                cond: Src(Reg(3)),
                to: to(5),
            },
            Ins::JumpIfTag {
                src,
                tag: at_end,
                to: to(1),
            },
            Ins::Jump {
                to: to(if on == Label(0) { 4 } else { 1 }),
            },
            give_back(2, gone[0]),
            give_back(2, gone[1]),
        ];
        wrong_when(&ins, |body, _| {
            body.ins[0] = Ins::JumpUnlessTag {
                src: Src(VReg(1)),
                tag,
                to: Label(0),
            };
            body.ins[2] = Ins::JumpIfTag {
                src: Src(VReg(1)),
                tag: at_end,
                to: Label(1),
            };
            body.ins[3] = Ins::Jump { to: on };
            body.labels = vec![4, 1];
            body.words = if word { vec![Label(0)] } else { Vec::new() };
            body.turned = vec![Turn {
                kept: 0,
                from: 2,
                test: 2,
                last: 3,
            }];
        })
    };
    let loops = |tag, at_end, word, gone| goes(tag, at_end, word, Label(0), gone);
    let full = Tag::of_cell(1);
    let other = Tag::of_cell(2);
    assert_eq!(loops(full, full, false, [&[3], &[3]]), Ok(()));
    assert_eq!(loops(full, full, true, [&[], &[3]]), Ok(()));
    assert_eq!(loops(plain, plain, false, [&[3], &[]]), Ok(()));
    // Another constructor says nothing of where the first test goes.
    assert_eq!(loops(full, other, true, [&[], &[3]]), Err((3, Wrong::Turn)));
    assert_eq!(
        loops(plain, full, false, [&[3], &[]]),
        Err((2, Wrong::Turn))
    );
    // What is behind the test is no cell only when the first jumps for those without fields.
    let into = goes(plain, plain, false, Label(1), [&[3], &[]]);
    assert_eq!(into, Err((2, Wrong::Turn)));
}

/// A walk over an array may end in what takes the next element. That jumps with the element and the
/// rest of the array, and goes on with the array as it was.
#[test]
fn a_walk_may_end_in_its_step() {
    let walk = |change: &dyn Fn(&mut Vec<Ins<Reg>>)| {
        let (head, tail) = (MaybeHit::new(Some(Reg(4))), Hit(Reg(3)));
        let src = Arg::moved(Reg(3));
        let mut ins = vec![
            Ins::ArrayUncons {
                head,
                tail,
                src,
                miss: Pc(START + 3),
            },
            drop(4),
            Ins::ArrayNext {
                head,
                tail,
                src,
                hit: Pc(START + 1),
            },
            give_back(3, &[2]),
        ];
        change(&mut ins);
        wrong_when(&ins, |body, _| {
            body.turned = vec![Turn {
                kept: 0,
                from: 2,
                test: 2,
                last: 2,
            }];
        })
    };
    assert_eq!(walk(&|_| {}), Ok(()));
    // The element is there where it jumps, and has to end.
    let held = |ins: &mut Vec<Ins<Reg>>| ins[1] = field(5, false);
    assert_eq!(walk(&held), Err((2, Wrong::Left(Reg(5)))));
    // It is not there where it goes on.
    let read = |ins: &mut Vec<Ins<Reg>>| ins[3] = give_back(4, &[2, 3]);
    assert_eq!(walk(&read), Err((3, Wrong::Read(Reg(4)))));
    // It jumps to where the first goes on, and nowhere else.
    let to = |to: u32| {
        walk(&|ins| {
            if let Ins::ArrayNext { hit, .. } = &mut ins[2] {
                *hit = Pc(START + to);
            }
        })
    };
    assert_eq!(to(3), Err((2, Wrong::Turn)));
    // It finds what the first does.
    let otherwise = |ins: &mut Vec<Ins<Reg>>| {
        if let Ins::ArrayNext { head, .. } = &mut ins[2] {
            *head = MaybeHit::new(Some(Reg(5)));
        }
    };
    assert_eq!(walk(&otherwise), Err((2, Wrong::Turn)));
    let none = |ins: &mut Vec<Ins<Reg>>| {
        if let Ins::ArrayNext { head, .. } = &mut ins[2] {
            *head = MaybeHit::new(None);
        }
    };
    assert_eq!(walk(&none), Err((2, Wrong::Turn)));
    let kept = |ins: &mut Vec<Ins<Reg>>| {
        if let Ins::ArrayNext { src, .. } = &mut ins[2] {
            src.moved = false;
        }
    };
    assert_eq!(walk(&kept), Err((2, Wrong::Over(Reg(3)))));
}

/// A loop may keep constants that the function starts with, in registers that still hold no cell where it
/// goes round.
#[test]
fn a_loop_may_keep_constants() {
    let constant = |r| Ins::Const {
        dst: Dst(Reg(r)),
        value: crate::value::Value::NIL,
    };
    let loops = |kept: usize, r: u8, then: Ins<Reg>| {
        let test = |to| Ins::JumpIfFalse {
            cond: Src(Reg(3)),
            to: Pc(START + to),
        };
        let reads = Ins::JumpIfFalse {
            cond: Src(Reg(r)),
            to: Pc(START + 3),
        };
        let ins = [
            constant(r),
            test(6),
            reads,
            then,
            test(6),
            Ins::Jump { to: Pc(START + 2) },
            give_back(3, &[2]),
        ];
        wrong_when(&ins, |body, _| {
            body.turned = vec![Turn {
                kept,
                from: 4,
                test: 4,
                last: 5,
            }];
        })
    };
    let nothing = constant(9);
    assert_eq!(loops(1, 5, nothing), Ok(()));
    // It is in the register only where the function starts.
    assert_eq!(loops(0, 5, nothing), Err((5, Wrong::Turn)));
    // What comes behind is no constant.
    assert_eq!(loops(2, 5, nothing), Err((4, Wrong::Turn)));
    // The register has something else by then.
    assert_eq!(loops(1, 5, field(5, false)), Err((4, Wrong::Left(Reg(5)))));
    let emptied = Ins::IntAdd {
        dst: Dst(Reg(2)),
        a: IntSrc {
            reg: Reg(2),
            ends: Some(On::Every),
        },
        b: IntSrc {
            reg: Reg(5),
            ends: Some(On::Every),
        },
    };
    assert_eq!(loops(1, 5, emptied), Err((4, Wrong::Turn)));
    let lent = Ins::GetGlobalLent {
        dst: Dst(Reg(5)),
        slot: GlobalSlot(0),
    };
    assert_eq!(loops(1, 5, lent), Err((4, Wrong::Turn)));
}

/// Where a switch on an Int goes only with a small one, there is nothing to give up. The place of
/// a big Int, or of every other, has it still, and so has one that is for both.
#[test]
fn an_int_with_a_case_of_its_own_is_let_go() {
    let r2 = || Src(Reg(2));
    let (held, let_go) = (give_back(3, &[2]), give_back(3, &[]));
    let table = super::super::ins::Table { last: 2, first: 0 };
    let table = IntTable { table, first: 0 };
    // The places of 0, of 1 and of every other Int.
    let near = |places: [usize; 3], first, second| {
        let by = Ins::SwitchInt { src: r2(), table };
        wrong_when(&[by, first, second], |body, lists| {
            let at = |at: &usize| Pc(START + u32::try_from(*at).expect("small"));
            lists.tables = places.iter().map(at).collect();
            body.lists.tables = [0, 1, 2].map(Label).to_vec();
            let src = Src(VReg(0));
            body.ins[0] = Ins::SwitchInt { src, table };
            body.labels = places.to_vec();
        })
    };
    let left = |at| Err((at, Wrong::Left(Reg(2))));
    let not = |at| Err((at, Wrong::NotHeld(Reg(2))));
    assert_eq!(near([1, 1, 2], let_go, held), Ok(()));
    assert_eq!(near([1, 1, 2], held, held), not(1));
    assert_eq!(near([1, 1, 2], let_go, let_go), left(2));
    assert_eq!(near([1, 2, 2], let_go, let_go), left(2));
    assert_eq!(near([1, 2, 2], let_go, held), Ok(()));
    // The places of 7, of `n` and of every other Int.
    let far = |n: i64, first, second| {
        let places = PlaceList(0);
        let to = Pc(START + 2);
        let src = r2();
        let by = Ins::SwitchIntFar { src, places, to };
        wrong_when(&[by, first, second], |body, lists| {
            lists.places = vec![Box::new([(7, Pc(START + 2)), (n, Pc(START + 1))])];
            body.lists.places = vec![Box::new([(7, Label(1)), (n, Label(0))])];
            let (src, to) = (Src(VReg(0)), Label(1));
            body.ins[0] = Ins::SwitchIntFar { src, places, to };
            body.labels = vec![1, 2];
        })
    };
    assert_eq!(far(9, let_go, held), Ok(()));
    assert_eq!(far(9, held, held), not(1));
    assert_eq!(far(i64::MAX, held, held), Ok(()));
    assert_eq!(far(i64::MAX, let_go, held), left(1));
}

/// What one way gives up and another leaves may not be read behind both. What is there on both may
/// be read, and has to be given up when it has a reference on one.
#[test]
fn what_one_way_leaves_is_only_given_up() {
    let r = Reg;
    let branch = Ins::JumpUnlessIntEqK {
        a: Src(r(2)).into(),
        k: crate::value::IntWord::of(3),
        to: Pc(START + 2),
    };
    let met = |end: Ins<Reg>| wrong(&[branch, constant(3, true), end]);
    assert_eq!(met(give_back(2, &[3])), Ok(()));
    assert_eq!(met(give_back(2, &[])), Err((2, Wrong::Left(r(3)))));
    assert_eq!(met(give_back(3, &[2])), Ok(()));
    let dropped = |end: Ins<Reg>| wrong(&[branch, drop(3), end]);
    assert_eq!(dropped(give_back(2, &[3])), Err((2, Wrong::Torn(r(3)))));
    assert_eq!(dropped(give_back(3, &[2])), Err((2, Wrong::Read(r(3)))));
    let both = [branch, constant(4, false), give_back(2, &[3])];
    assert_eq!(wrong(&both), Ok(()));
    let only = [branch, constant(4, false), give_back(4, &[2, 3])];
    assert_eq!(wrong(&only), Err((2, Wrong::Read(r(4)))));
}

/// An Int that ends where it is looked at ends on the ways that the instruction says, and no
/// operand behind it may be it.
#[test]
fn an_int_ends_on_the_ways_that_say_so() {
    let r = Reg;
    let int = |reg, ends| super::super::IntSrc { reg: r(reg), ends };
    let test = |a: Option<On>, b: Option<On>| Ins::JumpUnlessIntLt {
        a: int(2, a),
        b: int(2, b),
        to: Pc(START + 2),
    };
    let ends = |a, b, on: &[u8], jumping: &[u8]| {
        let ins = [test(a, b), give_back(3, on), give_back(3, jumping)];
        wrong(&ins)
    };
    assert_eq!(ends(None, None, &[2], &[2]), Ok(()));
    assert_eq!(ends(None, Some(On::Every), &[], &[]), Ok(()));
    assert_eq!(ends(None, Some(On::Next), &[], &[2]), Ok(()));
    assert_eq!(ends(None, Some(On::Jumping), &[2], &[]), Ok(()));
    let left = |at| Err((at, Wrong::Left(r(2))));
    assert_eq!(ends(None, Some(On::Next), &[], &[]), left(2));
    assert_eq!(ends(None, Some(On::Jumping), &[], &[]), left(1));
    let again = Err((0, Wrong::Read(r(2))));
    for a in [On::Every, On::Next, On::Jumping] {
        assert_eq!(ends(Some(a), None, &[2], &[2]), again);
        assert_eq!(ends(Some(a), Some(a), &[2], &[2]), again);
    }
}

/// What is refused does not run. The stop is one error, which names the function and its
/// instruction.
#[test]
fn a_program_that_is_refused_does_not_run() {
    let refused = check(small(&[give_back(2, &[])], ReadsClosure::Nothing), false);
    let why = Unchecked {
        func: "f".to_string(),
        at: 0,
        why: Wrong::Left(Reg(3)),
    };
    let says = "instruction 0 of f leaves a reference in r3";
    assert_eq!(why.to_string(), says);
    let of_slots = [
        (
            Wrong::Unspills(Slot(7)),
            "reads slot 7, which holds nothing",
        ),
        (Wrong::Spills(Slot(7)), "writes over a reference in slot 7"),
        (Wrong::LeftSlot(Slot(7)), "leaves a reference in slot 7"),
        (
            Wrong::NoSlot(Slot(7)),
            "names slot 7, which its frame has not",
        ),
    ];
    for (wrong, says) in of_slots {
        let why = Unchecked {
            why: wrong,
            ..why.clone()
        };
        assert_eq!(why.to_string(), format!("instruction 0 of f {says}"));
    }
    assert_eq!(
        refused.err(),
        Some(Stop::broken(Broken::Unchecked(Box::new(why))))
    );
}

/// A map says what is held in front of each instruction, and at a call what is held while that
/// runs. Only an audited load has maps.
#[test]
fn a_map_says_what_is_held_at_a_call() {
    let source = "fn f(s String, t String) String { s + g(t) + s }\n\
                  fn never(f b) a { never(f) }\n\
                  fn g(t String) String {\n\
                  if t == \"\" { t } else if t == \"never\" { never(f) } else { f(t, \"\") } }\n\
                  pub fn main() {\n\tprintln(f(\"a\", \"b\"))\n}\n";
    let program = program(source);
    let load = |audit| {
        let extra = extra(audit);
        let each = extra.audits_each();
        check(
            make(&program, &|_, _, _| Ok(()), extra).expect("it is made"),
            each,
        )
    };
    let audited = load(Audit::EachInstruction).expect("it balances");
    let mut calls = 0;
    for (pc, ins) in audited.ins.iter().enumerate().skip(1) {
        let map = audited.map_at(pc);
        let asked = matches!(ins, Ins::Audit) || ins.calls();
        assert!(map.is_some() || !asked, "{pc} {ins:?}");
        if let Some(Map { held, plain, .. }) = map {
            assert_eq!(held.within(plain).len(), 0, "{pc}");
            if let Ins::Call1 { a, .. } = ins {
                calls += usize::from(!held.has(a.reg));
            }
        }
    }
    assert!(calls > 0);
    let plain = load(Audit::Never).expect("it balances");
    assert!((0..plain.ins.len()).all(|pc| plain.map_at(pc).is_none()));
}

/// What is wrong with a function of these instructions that is lent what is in its first parameter,
/// which may be any cell, and holds the second.
fn wrong_lent(ins: &[Ins<Reg>]) -> Result<(), Found> {
    wrong_when(ins, |body, _| {
        body.kinds = vec![Some(Makes::Any), Some(Makes::Any)];
        body.lent = Lent::NONE.with(0);
    })
}

/// What is wrong with a function of these instructions that holds two parameters.
fn wrong_held(ins: &[Ins<Reg>]) -> Result<(), Found> {
    wrong_when(ins, |body, _| {
        body.kinds = vec![Some(Makes::Any), Some(Makes::Any)];
    })
}

fn moved(dst: u8, src: u8) -> Ins<Reg> {
    Ins::Move {
        dst: Dst(Reg(dst)),
        src: Arg::moved(Reg(src)),
    }
}

fn shared(dst: u8, src: u8) -> Ins<Reg> {
    Ins::Move {
        dst: Dst(Reg(dst)),
        src: Arg::shared(Reg(src)),
    }
}

fn part(dst: u8, src: u8) -> Ins<Reg> {
    Ins::FieldLent {
        dst: Dst(Reg(dst)),
        src: Src(Reg(src)),
        at: FieldAt::new(0),
    }
}

/// A call of the function at `START`, as it is loaded.
fn call_it(dst: u8, a: CallArg<Reg>, b: CallArg<Reg>) -> Ins<Reg> {
    let call = Ins::Call2Share {
        back: Back::new(Room(6), Dst(Reg(dst))),
        to: EntryPc(START),
        a,
        b,
    };
    call.taking().unwrap_or(call)
}

/// What is lent may be looked at, shared, lent on, moved about and written over. It may not be
/// given up, put in a cell, returned or given to a callee.
#[test]
fn what_is_lent_is_not_given_up() {
    let r = Reg;
    let (takes, lends) = (CallArg::takes, CallArg::lends);
    let gives = CallArg::shares;
    assert_eq!(wrong_lent(&[give_back(3, &[])]), Ok(()));
    let given_up = wrong_lent(&[give_back(3, &[2])]);
    assert_eq!(given_up, Err((0, Wrong::NotHeld(r(2)))));
    let dropped = wrong_lent(&[drop(2), give_back(3, &[])]);
    assert_eq!(dropped, Err((0, Wrong::NotHeld(r(2)))));
    let returned = wrong_lent(&[give_back(2, &[3])]);
    assert_eq!(returned, Err((0, Wrong::Lent(r(2)))));
    let kept = Ins::Tuple2 {
        dst: Dst(r(4)),
        elements: [Taken(r(2)), Taken(r(3))],
    };
    let kept = wrong_lent(&[kept, give_back(4, &[])]);
    assert_eq!(kept, Err((0, Wrong::Lent(r(2)))));
    let ended = Ins::IntAddK {
        dst: Dst(r(4)),
        a: IntSrc {
            reg: r(2),
            ends: Some(On::Every),
        },
        k: crate::value::Amount::of(0),
    };
    let ended = wrong_lent(&[ended, give_back(4, &[3])]);
    assert_eq!(ended, Err((0, Wrong::Lent(r(2)))));
    // It is moved and still lent, and shared and then held.
    assert_eq!(wrong_lent(&[moved(4, 2), give_back(3, &[])]), Ok(()));
    let returned = wrong_lent(&[moved(4, 2), give_back(4, &[3])]);
    assert_eq!(returned, Err((1, Wrong::Lent(r(4)))));
    assert_eq!(wrong_lent(&[shared(4, 2), give_back(4, &[3])]), Ok(()));
    let left = wrong_lent(&[shared(4, 2), give_back(3, &[])]);
    assert_eq!(left, Err((1, Wrong::Left(r(4)))));
    // What is written over it is no more lent than anything.
    assert_eq!(wrong_lent(&[constant(2, false), give_back(3, &[])]), Ok(()));
    let over = wrong_lent(&[constant(2, true), give_back(3, &[])]);
    assert_eq!(over, Err((0, Wrong::NotOver(r(2)))));
    // A callee is lent it, or shares it.
    let on = |a, b, gone: &[u8]| wrong_lent(&[call_it(4, a, b), give_back(4, gone)]);
    assert_eq!(on(lends(r(2)), takes(r(3)), &[]), Ok(()));
    assert_eq!(on(lends(r(2)), gives(r(2)), &[3]), Ok(()));
    assert_eq!(on(lends(r(3)), gives(r(3)), &[3]), Ok(()));
    assert_eq!(
        on(lends(r(3)), takes(r(3)), &[]),
        Err((0, Wrong::Read(r(3)))),
        "it would be gone"
    );
    let given = on(takes(r(2)), takes(r(3)), &[]);
    assert_eq!(given, Err((0, Wrong::Lent(r(2)))));
    let given = on(gives(r(3)), takes(r(3)), &[]);
    assert_eq!(given, Err((0, Wrong::NotLent(r(3)))));
    let lent = on(lends(r(2)), lends(r(3)), &[3]);
    assert_eq!(lent, Err((0, Wrong::Lent(r(3)))));
    let takes_lent = wrong(&[call_it(4, lends(r(2)), takes(r(3))), give_back(4, &[2])]);
    assert_eq!(takes_lent, Err((0, Wrong::Lent(r(2)))), "it holds its own");
    // The result may be written over what was lent to the frame, and not over what it lends.
    let over = [call_it(2, lends(r(2)), takes(r(3))), give_back(2, &[])];
    assert_eq!(wrong_lent(&over), Ok(()));
    let over = [call_it(3, lends(r(3)), gives(r(3))), give_back(3, &[])];
    assert_eq!(wrong_lent(&over), Err((0, Wrong::Over(r(3)))));
    // What is no cell may be handed over in any way.
    let plain = [
        constant(4, false),
        call_it(5, takes(r(4)), lends(r(4))),
        give_back(5, &[3]),
    ];
    assert_eq!(wrong_lent(&plain), Ok(()));
}

/// A part of what is lent is lent when it is read without a reference.
#[test]
fn a_part_of_what_is_lent_is_lent() {
    let r = Reg;
    assert_eq!(wrong_lent(&[part(4, 2), give_back(3, &[])]), Ok(()));
    assert_eq!(
        wrong_lent(&[part(2, 2), part(2, 2), give_back(3, &[])]),
        Ok(())
    );
    let returned = wrong_lent(&[part(4, 2), give_back(4, &[3])]);
    assert_eq!(returned, Err((1, Wrong::Lent(r(4)))));
    let dropped = wrong_lent(&[part(4, 2), drop(4), give_back(3, &[])]);
    assert_eq!(dropped, Err((1, Wrong::NotHeld(r(4)))));
    let field = Ins::Field {
        dst: Dst(r(4)),
        src: Src(r(2)),
        at: FieldAt::new(0),
    };
    assert_eq!(wrong_lent(&[field, give_back(4, &[3])]), Ok(()));
    let left = wrong_lent(&[field, give_back(3, &[])]);
    assert_eq!(left, Err((1, Wrong::Left(r(4)))));
}

/// A part of what the frame holds is lent by that. It is there until that is given up, taken or
/// written over, and so is a part of the part. It is given up by nothing, and handed on to nothing that
/// goes on without the frame.
#[test]
fn a_part_is_lent_until_what_it_is_of_is_gone() {
    let r = Reg;
    let looks = |of: u8| Ins::ArrayLen {
        dst: super::super::AnyDst::fresh(r(6)),
        src: Src(r(of)),
    };
    // Two parameters that the frame holds, in r2 and r3.
    let ends = give_back(6, &[2, 3]);
    assert_eq!(wrong_held(&[part(4, 2), looks(4), ends]), Ok(()));
    assert_eq!(
        wrong_held(&[part(4, 2), part(5, 4), looks(5), ends]),
        Ok(())
    );
    assert_eq!(
        wrong_held(&[part(4, 2), part(4, 4), looks(4), ends]),
        Ok(())
    );
    // A part of a part is there when the part is written over, and neither when their cell is gone.
    let over = [part(4, 2), part(5, 4), constant(4, false), looks(5), ends];
    assert_eq!(wrong_held(&over), Ok(()));
    let copied = [
        part(4, 2),
        shared(5, 4),
        drop(2),
        looks(5),
        give_back(6, &[3, 5]),
    ];
    assert_eq!(wrong_held(&copied), Ok(()), "it has a reference of its own");
    let end = give_back(6, &[3]);
    let gone = [
        drop(2),
        moved(5, 2),
        Ins::Tuple2 {
            dst: Dst(r(5)),
            elements: [Taken(r(2)), Taken(r(3))],
        },
        constant(2, true),
    ];
    for ins in gone {
        for (made, of) in [(vec![part(4, 2)], 4), (vec![part(4, 2), part(5, 4)], 5)] {
            let mut all = made;
            all.push(ins);
            let at = all.len();
            all.extend([looks(of), end]);
            // The fifth is written by some of them.
            if of == 5 && !matches!(ins, Ins::Drop { .. } | Ins::ConstOver { .. }) {
                continue;
            }
            assert_eq!(wrong_held(&all), Err((at, Wrong::Read(r(of)))), "{ins:?}");
        }
    }
    // It is no one's to give up, and it stays where it is.
    let dropped = wrong_held(&[part(4, 2), drop(4), ends]);
    assert_eq!(dropped, Err((1, Wrong::NotHeld(r(4)))));
    let returned = wrong_held(&[part(4, 2), give_back(4, &[2, 3])]);
    assert_eq!(returned, Err((1, Wrong::Lent(r(4)))));
    let moves = wrong_held(&[part(4, 2), moved(5, 4), looks(5), ends]);
    assert_eq!(moves, Err((1, Wrong::Lent(r(4)))));
    let itself = wrong_held(&[part(2, 2), give_back(3, &[])]);
    assert_eq!(
        itself,
        Err((0, Wrong::Over(r(2)))),
        "what it is of would be lost"
    );
    // It is lent to a callee while the frame holds what it is of, and not to what comes in its place.
    let (takes, lends) = (CallArg::takes, CallArg::lends);
    let call = |b| [part(4, 3), call_it(5, lends(r(4)), b), give_back(5, &[3])];
    assert_eq!(wrong_lent(&call(CallArg::shares(r(3)))), Ok(()));
    let taken = [
        part(4, 3),
        call_it(5, lends(r(4)), takes(r(3))),
        give_back(5, &[]),
    ];
    assert_eq!(wrong_lent(&taken), Err((1, Wrong::Read(r(4)))));
    for back in [
        Ins::Jump { to: Pc(START) },
        Ins::Enter { to: EntryPc(START) },
    ] {
        let lent = wrong_lent(&[part(2, 3), back]);
        assert_eq!(lent, Err((1, Wrong::NotLent(r(2)))));
    }
    // An Int is no cell that has parts.
    let found = wrong(&[part(4, 2), give_back(3, &[2])]);
    assert_eq!(found, Err((0, Wrong::NotLent(r(2)))));
}

/// Where two ways meet, a part is there unless it is lent by another register on each.
#[test]
fn a_part_is_lent_by_the_same_where_ways_meet() {
    let r = Reg;
    let meet = |first: &[Ins<Reg>], second: &[Ins<Reg>], behind: &[Ins<Reg>]| {
        let to = |n: usize| Pc(START + u32::try_from(n).expect("a few"));
        let test = Ins::JumpIfFalse {
            cond: Src(r(3)),
            to: to(first.len() + 2),
        };
        let on = Ins::Jump {
            to: to(first.len() + 2 + second.len()),
        };
        let mut all = vec![test];
        all.extend(first);
        all.push(on);
        all.extend(second);
        all.extend(behind);
        wrong_held(&all)
    };
    let looks = Ins::ArrayLen {
        dst: super::super::AnyDst::fresh(r(6)),
        src: Src(r(4)),
    };
    let ends = [looks, give_back(6, &[2, 3])];
    assert_eq!(meet(&[part(4, 2)], &[part(4, 2)], &ends), Ok(()));
    assert_eq!(meet(&[part(4, 2)], &[constant(4, false)], &ends), Ok(()));
    assert_eq!(meet(&[constant(4, false)], &[part(4, 2)], &ends), Ok(()));
    let unread = Err((4, Wrong::Read(r(4))));
    assert_eq!(meet(&[part(4, 2)], &[part(4, 3)], &ends), unread);
    assert_eq!(meet(&[part(4, 3)], &[part(4, 2)], &ends), unread);
    // What is lent to the frame on one way is gone with what lends it on the other.
    let of_frame = |behind: &[Ins<Reg>]| {
        let test = Ins::JumpIfFalse {
            cond: Src(r(3)),
            to: Pc(START + 3),
        };
        let on = Ins::Jump { to: Pc(START + 4) };
        let mut all = vec![test, part(4, 3), on, part(4, 2)];
        all.extend(behind);
        wrong_lent(&all)
    };
    assert_eq!(of_frame(&[looks, give_back(6, &[3])]), Ok(()));
    let gone = of_frame(&[drop(3), looks, give_back(6, &[])]);
    assert_eq!(gone, Err((5, Wrong::Read(r(4)))));
    // It is lent by what both ways, or one, have given up.
    let (kept, dropped) = ([part(4, 2)], [part(4, 2), drop(2)]);
    let late = meet(&dropped, &dropped, &[looks, give_back(6, &[3])]);
    assert_eq!(late, Err((6, Wrong::Read(r(4)))));
    for late in [meet(&kept, &dropped, &ends), meet(&dropped, &kept, &ends)] {
        assert_eq!(late, Err((5, Wrong::Read(r(4)))));
    }
    // And after they have met it is gone with what lends it.
    let after = [drop(2), looks, give_back(6, &[3])];
    let (lent, plain) = ([part(4, 2)], [constant(4, false)]);
    for late in [meet(&lent, &plain, &after), meet(&plain, &lent, &after)] {
        assert_eq!(late, Err((5, Wrong::Read(r(4)))));
    }
}

/// Where a value has no fields, no part is lent by it, so a part that is there stays when its register is
/// written. Where it has, the part goes with it.
#[test]
fn what_is_no_cell_lends_no_part() {
    use crate::value::Tag;
    let r = Reg;
    let looks = Ins::ArrayLen {
        dst: super::super::AnyDst::fresh(r(6)),
        src: Src(r(4)),
    };
    let test = |tag| Ins::JumpUnlessTag {
        src: Src(r(2)),
        tag,
        to: Pc(START + 5),
    };
    let none = [constant(2, false), looks, give_back(6, &[3])];
    let some = [drop(2), looks, give_back(6, &[3])];
    let read = |at| Err((at, Wrong::Read(r(4))));
    // It goes on when there are no fields, or jumps.
    let on_of = |of: u8, first: [Ins<Reg>; 3], then: &[Ins<Reg>]| {
        let mut all = vec![part(4, of), test(a_tag())];
        all.extend(first);
        all.extend(then);
        wrong_held(&all)
    };
    let jumps = |first: [Ins<Reg>; 3], then: &[Ins<Reg>]| {
        let mut all = vec![part(4, 2), test(Tag::of_cell(1))];
        all.extend(first);
        all.extend(then);
        wrong_when(&all, |body, _| {
            body.kinds = vec![Some(Makes::Any), Some(Makes::Any)];
            body.ins[1] = Ins::JumpUnlessTag {
                src: Src(VReg(0)),
                tag: Tag::of_cell(1),
                to: Label(0),
            };
            body.labels = vec![5];
            body.words = vec![Label(0)];
        })
    };
    let held = [looks, give_back(6, &[2, 3])];
    let on = |first, then: &[Ins<Reg>]| on_of(2, first, then);
    assert_eq!(on(none, &held), Ok(()));
    assert_eq!(on(none, &some), read(6));
    // What another register lends goes with that one.
    assert_eq!(
        on_of(3, [drop(3), looks, give_back(6, &[])], &held),
        read(3)
    );
    let [a, b] = held;
    assert_eq!(jumps([a, b, b], &none), Ok(()));
    assert_eq!(jumps(some, &none), read(3));
}

/// A turn and a jump into another function find each parameter lent or held as they take it.
#[test]
fn a_parameter_is_lent_again_or_held_again() {
    let r = Reg;
    let jump = |to: u32| Ins::Jump { to: Pc(START + to) };
    for back in [jump(0), Ins::Enter { to: EntryPc(START) }] {
        assert_eq!(wrong_lent(&[back]), Ok(()));
        assert_eq!(wrong_lent(&[part(2, 2), back]), Ok(()));
        let given = wrong_lent(&[moved(2, 3), constant(3, false), back]);
        assert_eq!(given, Err((2, Wrong::NotLent(r(2)))));
        let lent = wrong_lent(&[drop(3), part(3, 2), back]);
        assert_eq!(lent, Err((2, Wrong::Lent(r(3)))));
        assert_eq!(wrong_lent(&[drop(3), shared(3, 2), back]), Ok(()));
        let plain = [drop(3), constant(2, false), constant(3, false), back];
        assert_eq!(wrong_lent(&plain), Ok(()));
    }
    // What one way holds and is lent to the other may not be read where they meet.
    let meet = |first: Ins<Reg>, second: Ins<Reg>| {
        let test = Ins::JumpIfFalse {
            cond: Src(r(3)),
            to: Pc(START + 3),
        };
        wrong_lent(&[test, first, jump(4), second, part(5, 4), give_back(3, &[])])
    };
    assert_eq!(meet(moved(4, 2), moved(4, 2)), Ok(()));
    assert_eq!(meet(constant(4, false), moved(4, 2)), Ok(()));
    // What is lent to one way and no cell on the other is lent.
    let both = |first: Ins<Reg>, second: Ins<Reg>| {
        let test = Ins::JumpIfFalse {
            cond: Src(r(3)),
            to: Pc(START + 3),
        };
        wrong_lent(&[test, first, jump(4), second, give_back(4, &[3])])
    };
    for (a, b) in [
        (constant(4, false), part(4, 2)),
        (part(4, 2), constant(4, false)),
        (part(4, 2), part(4, 2)),
    ] {
        assert_eq!(both(a, b), Err((4, Wrong::Lent(r(4)))));
    }
    for (a, b) in [(shared(4, 2), moved(4, 2)), (moved(4, 2), shared(4, 2))] {
        assert_eq!(meet(a, b), Err((4, Wrong::Read(r(4)))));
    }
}

/// A value of a function that something is lent to is refused, because whoever calls it gives
/// what it passes.
#[test]
fn a_function_that_is_lent_something_is_no_value() {
    let r = Reg;
    let value = crate::value::Value::func(FuncIdx(0));
    let makes = [
        Ins::Const {
            dst: Dst(r(4)),
            value,
        },
        Ins::Closure {
            dst: Dst(r(4)),
            func: FuncIdx(0),
            captures: Args::new(&[]).expect("none"),
        },
    ];
    for ins in makes {
        let made = [ins, give_back(4, &[3])];
        assert_eq!(wrong_lent(&made), Err((0, Wrong::Callee)), "{ins:?}");
    }
    let over = [
        Ins::ConstOver {
            dst: Over(r(3)),
            value,
        },
        give_back(3, &[]),
    ];
    assert_eq!(wrong_lent(&over), Err((0, Wrong::Callee)));
    let own = [makes[0], give_back(4, &[2, 3])];
    assert_eq!(wrong(&own), Ok(()), "nothing is lent to that one");
}

/// A map says of what is lent that it is, and neither that it is held nor that it is no cell.
#[test]
fn a_map_tells_what_is_lent_apart() {
    let ins = [part(4, 2), shared(5, 4), give_back(3, &[5])];
    let mut made = small(&ins, ReadsClosure::Nothing);
    let of = made.funcs.get_mut(FuncIdx(0)).expect("a function");
    of.body.lent = Lent::NONE.with(0);
    of.body.kinds = vec![Some(Makes::Any), Some(Makes::Any)];
    let mut maps = BTreeMap::new();
    let found = made.nth(0, |f| f.check(&mut Scratch::default(), Some(&mut maps)));
    assert_eq!(found, Ok(()));
    let regs = |set: RegSet| set.highest_first().map(|r| r.0).collect::<Vec<u8>>();
    let at = |at: u32| {
        let map = &maps[&(START + at)];
        (regs(map.lent), regs(map.held), regs(map.plain))
    };
    assert_eq!(at(0), (vec![2], vec![3], vec![]));
    assert_eq!(at(1), (vec![4, 2], vec![3], vec![]));
    assert_eq!(at(2), (vec![4, 2], vec![5, 3], vec![]));
}

/// What is wrong with a function of these instructions whose frame has two slots. It is lent what
/// is in its first parameter when `lent` says so.
fn wrong_slots(ins: &[Ins<Reg>], lent: bool) -> Result<(), Found> {
    let mut made = small(ins, ReadsClosure::Nothing);
    let of = made.funcs.get_mut(FuncIdx(0)).expect("a function");
    of.body.kinds = vec![Some(Makes::Any), Some(Makes::Any)];
    if lent {
        of.body.lent = Lent::NONE.with(0);
    }
    made.code.funcs.get_mut(FuncIdx(0)).expect("it").own = TWO_SLOTS;
    made.nth(0, |f| f.checks())
}

const TWO_SLOTS: Room = Room(258);

fn spill(to: u16, src: u8) -> Ins<Reg> {
    Ins::Spill {
        own: TWO_SLOTS,
        to: Slot(to),
        src: Taken(Reg(src)),
    }
}

fn unspill(dst: u8, from: u16, leaves: Leaves) -> Ins<Reg> {
    Ins::Unspill {
        dst: Dst(Reg(dst)),
        own: TWO_SLOTS,
        from: Slot(from),
        leaves,
    }
}

fn length(dst: u8, src: u8) -> Ins<Reg> {
    Ins::ArrayLen {
        dst: super::super::AnyDst::fresh(Reg(dst)),
        src: Src(Reg(src)),
    }
}

/// A slot holds a reference as a register does: one that is put there is gone from its register,
/// is got once, and has to be got before the frame ends or is another's.
#[test]
fn a_slot_balances_as_a_register_does() {
    let (r, s) = (Reg, Slot);
    let (nothing, value) = (Leaves::Nothing, Leaves::Value);
    let held = |ins: &[Ins<Reg>]| wrong_slots(ins, false);
    let there_and_back = [spill(0, 2), unspill(4, 0, nothing), give_back(4, &[3])];
    assert_eq!(held(&there_and_back), Ok(()));
    let gone = [spill(0, 2), give_back(3, &[2])];
    assert_eq!(held(&gone), Err((1, Wrong::NotHeld(r(2)))));
    let left = [spill(1, 2), give_back(3, &[])];
    assert_eq!(held(&left), Err((1, Wrong::LeftSlot(s(1)))));
    let jump = Ins::Jump { to: Pc(START) };
    assert_eq!(held(&[spill(0, 2), jump]), Err((1, Wrong::Read(r(2)))));
    let again = [spill(0, 2), constant(2, false), jump];
    assert_eq!(held(&again), Err((2, Wrong::LeftSlot(s(0)))));
    let nothing_there = [spill(0, 4), give_back(3, &[2])];
    assert_eq!(held(&nothing_there), Err((0, Wrong::Read(r(4)))));
    let over = [spill(0, 2), spill(0, 3), give_back(3, &[])];
    assert_eq!(held(&over), Err((1, Wrong::Spills(s(0)))));
    let empty = [unspill(4, 0, nothing), give_back(4, &[2, 3])];
    assert_eq!(held(&empty), Err((0, Wrong::Unspills(s(0)))));
    let twice = [
        spill(0, 2),
        unspill(4, 0, nothing),
        unspill(5, 0, nothing),
        give_back(4, &[3, 5]),
    ];
    assert_eq!(held(&twice), Err((2, Wrong::Unspills(s(0)))));
    let on_top = [spill(0, 2), unspill(3, 0, nothing), give_back(3, &[])];
    assert_eq!(held(&on_top), Err((1, Wrong::Over(r(3)))));
    // It has two slots, and says so.
    for ins in [spill(2, 2), unspill(4, 2, value)] {
        let found = held(&[ins, give_back(3, &[2])]);
        assert_eq!(found, Err((0, Wrong::NoSlot(s(2)))));
    }
    let mut other = spill(0, 2);
    if let Ins::Spill { own, .. } = &mut other {
        *own = Room(259);
    }
    let sized = [other, unspill(4, 0, nothing), give_back(4, &[3])];
    assert_eq!(held(&sized), Err((0, Wrong::Frame)));
    // What has no count is there for as long as it is wanted.
    let plain = [
        constant(4, false),
        spill(0, 4),
        unspill(4, 0, nothing),
        unspill(5, 0, value),
        spill(0, 3),
        unspill(3, 0, nothing),
        give_back(3, &[2]),
    ];
    assert_eq!(held(&plain), Ok(()));
}

/// What a slot lends may be looked at, shared and lent on, until the slot gives it up. It is no
/// more: it is moved nowhere, and no part of it is lent.
#[test]
fn what_a_slot_lends_is_only_looked_at() {
    let (r, s) = (Reg, Slot);
    let (nothing, value) = (Leaves::Nothing, Leaves::Value);
    let held = |ins: &[Ins<Reg>]| wrong_slots(ins, false);
    let looks = [
        spill(0, 2),
        unspill(4, 0, value),
        length(5, 4),
        unspill(2, 0, nothing),
        drop(2),
        give_back(5, &[3]),
    ];
    assert_eq!(held(&looks), Ok(()));
    let shares = [
        spill(0, 2),
        unspill(4, 0, value),
        shared(5, 4),
        unspill(2, 0, nothing),
        give_back(5, &[2, 3]),
    ];
    assert_eq!(held(&shares), Ok(()));
    let with = |ins: &[Ins<Reg>]| {
        let mut all = vec![spill(0, 2), unspill(4, 0, value)];
        all.extend(ins);
        held(&all)
    };
    let end = [unspill(2, 0, nothing), give_back(2, &[3])];
    assert_eq!(with(&end), Ok(()));
    assert_eq!(
        with(&[drop(4), end[0], end[1]]),
        Err((2, Wrong::NotHeld(r(4))))
    );
    let lent = Err((2, Wrong::Lent(r(4))));
    assert_eq!(with(&[moved(5, 4), end[0], end[1]]), lent);
    assert_eq!(with(&[spill(1, 4), end[0], end[1]]), lent);
    assert_eq!(with(&[give_back(4, &[3])]), lent);
    let part = with(&[part(5, 4), end[0], end[1]]);
    assert_eq!(part, Err((2, Wrong::NotLent(r(4)))));
    // It is gone with the reference.
    let late = with(&[end[0], length(5, 4), give_back(2, &[3, 5])]);
    assert_eq!(late, Err((3, Wrong::Read(r(4)))));
    let left = with(&[give_back(3, &[])]);
    assert_eq!(left, Err((2, Wrong::LeftSlot(s(0)))));
    // What is written there is no more lent.
    let over = with(&[constant(4, false), moved(5, 4), end[0], end[1]]);
    assert_eq!(over, Ok(()));
    // One that the other slot lends is lent still.
    let other = [
        spill(0, 2),
        spill(1, 3),
        unspill(4, 0, value),
        unspill(2, 1, nothing),
        length(5, 4),
        unspill(3, 0, nothing),
        drop(3),
        drop(5),
        give_back(2, &[]),
    ];
    assert_eq!(held(&other), Ok(()));
}

/// What is lent to the frame goes through a slot and is lent as before.
#[test]
fn what_is_lent_goes_through_a_slot() {
    let r = Reg;
    for leaves in [Leaves::Nothing, Leaves::Value] {
        let on = [
            spill(0, 2),
            unspill(2, 0, leaves),
            part(4, 2),
            unspill(5, 0, leaves),
            moved(5, 5),
            give_back(3, &[]),
        ];
        assert_eq!(wrong_slots(&on, true), Ok(()));
        let given_up = [spill(0, 2), unspill(2, 0, leaves), give_back(3, &[2])];
        let found = wrong_slots(&given_up, true);
        assert_eq!(found, Err((2, Wrong::NotHeld(r(2)))));
        let jump = Ins::Jump { to: Pc(START) };
        let turn = [spill(0, 2), unspill(2, 0, leaves), jump];
        assert_eq!(wrong_slots(&turn, true), Ok(()));
    }
    // What a slot lends is lent to no parameter of a frame that takes over this one.
    let jump = Ins::Jump { to: Pc(START) };
    let turn = [
        spill(0, 3),
        unspill(2, 0, Leaves::Value),
        constant(3, false),
        jump,
    ];
    assert_eq!(wrong_slots(&turn, true), Err((3, Wrong::NotLent(r(2)))));
}

/// Where two ways come together a slot is as a register: one that only one of them filled may not
/// be got, and one that holds no cell on one of them may be.
#[test]
fn ways_come_together_in_slots() {
    let s = Slot;
    let (nothing, value) = (Leaves::Nothing, Leaves::Value);
    let test = |to: u32| Ins::JumpIfFalse {
        cond: Src(Reg(3)),
        to: Pc(START + to),
    };
    let jump = |to: u32| Ins::Jump { to: Pc(START + to) };
    let end = [unspill(4, 0, nothing), give_back(4, &[3])];
    let both = [
        test(3),
        spill(0, 2),
        jump(5),
        drop(2),
        constant(5, false),
        end[0],
        end[1],
    ];
    assert_eq!(
        wrong_slots(&both, false),
        Err((5, Wrong::Unspills(s(0)))),
        "one way has nothing there"
    );
    let plain = [
        test(3),
        spill(0, 2),
        jump(6),
        drop(2),
        constant(5, false),
        spill(0, 5),
        end[0],
        end[1],
    ];
    assert_eq!(wrong_slots(&plain, false), Ok(()));
    // What one way alone lends is not read.
    let lent = [
        spill(0, 2),
        test(4),
        unspill(4, 0, value),
        jump(5),
        constant(4, false),
        length(5, 4),
        unspill(2, 0, nothing),
        drop(2),
        give_back(5, &[3]),
    ];
    assert_eq!(
        wrong_slots(&lent, false),
        Err((5, Wrong::Read(Reg(4)))),
        "it may be lent"
    );
}

fn a_tag() -> crate::value::Tag {
    let v = scarlet_ir::core_ir::VariantRef {
        type_id: scarlet_ir::TypeId(1),
        variant_idx: 1,
    };
    crate::value::Value::nullary(v).tag()
}

/// A test that finds no cell in what a slot lends says so of the slot, which holds nothing to give
/// up there.
#[test]
fn a_slot_of_no_cell_is_let_go() {
    let (nothing, value) = (Leaves::Nothing, Leaves::Value);
    let test = Ins::JumpUnlessTag {
        src: Src(Reg(4)),
        tag: a_tag(),
        to: Pc(START + 4),
    };
    let ins = [
        spill(0, 2),
        unspill(4, 0, value),
        test,
        give_back(3, &[]),
        unspill(2, 0, nothing),
        drop(2),
        give_back(3, &[]),
    ];
    assert_eq!(wrong_slots(&ins, false), Ok(()));
    let given_up = [ins[0], ins[1], test, give_back(3, &[]), give_back(3, &[])];
    assert_eq!(
        wrong_slots(&given_up, false),
        Err((4, Wrong::LeftSlot(Slot(0))))
    );
}

/// What was lent before the slot was written again was another value, so a test of that says nothing
/// of the slot.
#[test]
fn a_slot_written_again_is_not_what_it_lent() {
    let value = Leaves::Value;
    let test = |reg: u8, to: u32| Ins::JumpUnlessTag {
        src: Src(Reg(reg)),
        tag: a_tag(),
        to: Pc(START + to),
    };
    let ins = [
        spill(0, 2),
        unspill(4, 0, value),
        unspill(5, 0, value),
        test(4, 9),
        // What the slot holds is no cell, and the other one goes there.
        spill(0, 3),
        test(5, 7),
        give_back(5, &[]),
        unspill(3, 0, Leaves::Nothing),
        give_back(3, &[]),
        unspill(2, 0, Leaves::Nothing),
        drop(3),
        give_back(2, &[]),
    ];
    let left = Err((6, Wrong::LeftSlot(Slot(0))));
    assert_eq!(wrong_slots(&ins, false), left);
    let mut made = small(&ins, ReadsClosure::Nothing);
    let of = made.funcs.get_mut(FuncIdx(0)).expect("a function");
    of.body.kinds = vec![Some(Makes::Any), Some(Makes::Any)];
    made.code.funcs.get_mut(FuncIdx(0)).expect("it").own = TWO_SLOTS;
    assert_eq!(made.nth(0, |f| ways(f, 100)), (Some(Bad::Left), true));
}

/// A map says what is in the slots.
#[test]
fn a_map_says_what_is_in_a_slot() {
    let ins = [
        spill(0, 2),
        unspill(4, 0, Leaves::Value),
        unspill(2, 0, Leaves::Nothing),
        constant(4, false),
        spill(1, 4),
        give_back(2, &[3]),
    ];
    let mut made = small(&ins, ReadsClosure::Nothing);
    made.code.funcs.get_mut(FuncIdx(0)).expect("it").own = TWO_SLOTS;
    let mut maps = BTreeMap::new();
    let found = made.nth(0, |f| f.check(&mut Scratch::default(), Some(&mut maps)));
    assert_eq!(found, Ok(()));
    let at = |at: u32| {
        let slots = &maps[&(START + at)].slots;
        slots
            .full()
            .map(|(s, kind)| (s.0, kind))
            .collect::<Vec<_>>()
    };
    assert_eq!(at(0), []);
    assert_eq!(at(1), [(0, Makes::Any)]);
    assert_eq!(at(2), [(0, Makes::Any)]);
    assert_eq!(at(3), []);
    assert_eq!(at(5), [(1, Makes::NoCell)]);
}

/// What is wrong with a function of these instructions that gives back `results` values.
fn wrong_giving(results: usize, ins: &[Ins<Reg>]) -> Result<(), Found> {
    let mut made = small(ins, ReadsClosure::Nothing);
    let entry = made.code.funcs.get_mut(FuncIdx(0)).expect("a function");
    entry.results = results;
    made.nth(0, |f| f.checks())
}

/// A call of itself, the function, that takes back a part in each of `dsts`.
fn call_parts(lists: &mut Lists<Reg>, dsts: &[u8]) -> Ins<Reg> {
    let args = vec![CallArg::takes(Reg(2)), CallArg::takes(Reg(3))];
    let at = u32::try_from(lists.calls.len()).expect("few");
    lists.calls.push(args.into());
    let args = CallList(at);
    let dsts: Vec<MaybeDst<Reg>> = dsts.iter().map(|r| MaybeDst::new(Some(Reg(*r)))).collect();
    let (own, to) = (Room(6), EntryPc(START));
    match Parts::new(&dsts) {
        Some(dsts) => Ins::CallParts {
            dsts,
            own,
            to,
            args,
        },
        None => {
            let at = u32::try_from(lists.dsts.len()).expect("few");
            lists.dsts.push(dsts.into());
            Ins::CallPartsWide {
                dsts: DstList(at),
                own,
                to,
                args,
            }
        }
    }
}

/// The return of the parts in `srcs`, which gives up nothing else.
fn give_back_parts(lists: &mut Lists<Reg>, srcs: &[u8]) -> Ins<Reg> {
    let regs: Vec<Reg> = srcs.iter().copied().map(Reg).collect();
    let gone = Gone::default();
    match Takens::new(&regs) {
        Some(srcs) => Ins::RetParts { srcs, gone },
        None => {
            let at = u32::try_from(lists.regs.len()).expect("few");
            lists.regs.push(regs.into());
            Ins::RetPartsWide {
                srcs: TakenList(at),
                gone,
            }
        }
    }
}

/// A call takes back what its callee gives, and a return gives back what its function does: one
/// value, or as many parts as it says.
#[test]
fn a_call_and_a_return_agree_on_what_is_given_back() {
    let mut lists = Lists::default();
    let two = call_parts(&mut lists, &[4, 5]);
    let three = call_parts(&mut lists, &[4, 5, 3]);
    let back_two = give_back_parts(&mut lists, &[4, 5]);
    let back_three = give_back_parts(&mut lists, &[4, 5, 3]);
    let with = |results: usize, ins: &[Ins<Reg>]| {
        let mut made = small(ins, ReadsClosure::Nothing);
        made.code.lists = Lists {
            calls: lists.calls.clone(),
            dsts: lists.dsts.clone(),
            regs: lists.regs.clone(),
            ..Lists::default()
        };
        let entry = made.code.funcs.get_mut(FuncIdx(0)).expect("a function");
        entry.results = results;
        made.nth(0, |f| f.checks())
    };
    assert_eq!(with(2, &[two, back_two]), Ok(()));
    assert_eq!(with(3, &[three, back_three]), Ok(()));
    assert_eq!(with(1, &[two, back_two]), Err((0, Wrong::Results)));
    assert_eq!(with(2, &[three, back_three]), Err((0, Wrong::Results)));
    assert_eq!(with(3, &[two, back_two]), Err((0, Wrong::Results)));
    // A call of one value of a function that gives parts, and the other way round.
    assert_eq!(
        with(2, &[call(2, 6, START), back_two]),
        Err((0, Wrong::Results))
    );
    let made = [constant(4, false), drop(2), drop(3), constant(5, false)];
    let then = |back| [made[0], made[1], made[2], made[3], back];
    assert_eq!(with(2, &then(back_two)), Ok(()));
    assert_eq!(with(1, &then(back_two)), Err((4, Wrong::Results)));
    let keeps = [constant(4, false), drop(2), constant(5, false), back_three];
    assert_eq!(with(3, &keeps), Ok(()));
    assert_eq!(with(2, &keeps), Err((3, Wrong::Results)));
    assert_eq!(with(2, &then(give_back(4, &[]))), Err((4, Wrong::Results)));
    let gives_up = [constant(4, false), give_back(4, &[2, 3])];
    assert_eq!(with(1, &gives_up), Ok(()));
    assert_eq!(with(2, &gives_up), Err((1, Wrong::Results)));
    assert_eq!(with(1, &then(give_back(4, &[]))), Ok(()));
    // One part is no parts.
    let mut few = Lists::default();
    let one = call_parts(&mut few, &[4]);
    let mut made = small(&[one, give_back(4, &[])], ReadsClosure::Nothing);
    made.code.lists = few;
    assert_eq!(made.nth(0, |f| f.checks()), Err((0, Wrong::Results)));
    // Nor are more parts than a return has room for.
    let mut wide = Lists::default();
    wide.calls
        .push(vec![CallArg::takes(Reg(2)), CallArg::takes(Reg(3))].into());
    let unread = [Some(4), Some(5)].into_iter().chain([None; 7]);
    let unread: Vec<MaybeDst<Reg>> = unread.map(|r| MaybeDst::new(r.map(Reg))).collect();
    wide.dsts.push(unread.into());
    let nine = Ins::CallPartsWide {
        dsts: DstList(0),
        own: Room(6),
        to: EntryPc(START),
        args: CallList(0),
    };
    let back_nine = give_back_parts(&mut wide, &[4, 5, 4, 5, 4, 5, 4, 5, 4]);
    let mut made = small(&[nine, back_nine], ReadsClosure::Nothing);
    made.code.lists = wide;
    let entry = made.code.funcs.get_mut(FuncIdx(0)).expect("a function");
    entry.results = 9;
    assert_eq!(made.nth(0, |f| f.checks()), Err((0, Wrong::Results)));
    // A tail call of a function value goes on as what gives one value.
    let by_value = Ins::TailCallValue {
        callee: Arg::moved(Reg(3)),
        args: Args::new(&[Arg::moved(Reg(2))]).expect("one"),
        gone: GoneList::default(),
    };
    assert_eq!(with(1, &[by_value]), Ok(()));
    assert_eq!(with(2, &[by_value]), Err((0, Wrong::Results)));
    let of_few = Ins::TailCallValueFew {
        callee: Arg::moved(Reg(3)),
        args: Args::new(&[Arg::moved(Reg(2))]).expect("one"),
        gone: GoneList::default(),
    };
    assert_eq!(with(1, &[of_few]), Ok(()));
    assert_eq!(with(2, &[of_few]), Err((0, Wrong::Results)));
    // Nor is a function value made of one that gives parts.
    let value = crate::value::Value::func(FuncIdx(0));
    let made = Ins::Const {
        dst: Dst(Reg(4)),
        value,
    };
    assert_eq!(wrong_giving(1, &[made, give_back(4, &[2, 3])]), Ok(()));
    assert_eq!(
        wrong_giving(2, &[made, give_back(4, &[2, 3])]),
        Err((0, Wrong::Callee))
    );
}

/// A call of four arguments is held against its callee, as every other is.
#[test]
fn a_call_of_four_is_one_of_its_callee() {
    let four = |to: u32| {
        let args = [2, 3, 4, 5].map(|r| Uncounted::takes(Reg(r)));
        Ins::Call4 {
            back: Back::new(Room(6), Dst(Reg(4))),
            to: EntryPc(to),
            args: Uncounted4::new(&args).expect("four"),
        }
    };
    let wrong = |to| {
        let ins = [constant(4, false), constant(5, false), four(to)];
        let made = small(
            &[ins[0], ins[1], ins[2], give_back(4, &[])],
            ReadsClosure::Nothing,
        );
        made.nth(0, |f| f.checks())
    };
    // The one function there is takes two, and starts in one place.
    assert_eq!(wrong(START), Err((2, Wrong::Arity)));
    assert_eq!(wrong(START + 1), Err((2, Wrong::Callee)));
}

/// A worker goes on only as a function that gives back as much, and a part that nothing reads has
/// no register.
#[test]
fn a_worker_goes_on_as_what_gives_back_as_much() {
    let src = "fn g(n Int) (Int, Float) { if n == 0 { (1, 2.5) } else { g(n - 1) } }\n\
        fn f(n Int) (Int, Float) { if n > 100 { f(n - 1) } else { g(n) } }\n\
        pub fn main() {\n\
        \t(a, _) = f(3)\n\
        \t(b, c) = g(2)\n\
        \tprintln(\"${a} ${b} ${c}\")\n\
        }\n";
    let mut made = made(&program(src));
    let worker = |made: &Made, name: &str| {
        let all = (&made.code.funcs).into_iter().enumerate();
        let mut it = all.filter(|(_, e)| e.name == name && e.results == 2);
        it.next().map(|(i, _)| i).expect("a worker")
    };
    let f = worker(&made, "main.f");
    assert_eq!(made.nth(f, |f| f.checks()), Ok(()));
    let unread = made.code.ins.iter().any(|ins| {
        matches!(ins, Ins::CallParts { dsts, .. } if dsts.dsts().iter().any(|d| d.dst().is_none()))
    });
    assert!(unread, "a part that nothing reads has a register");
    let enters = |made: &Made| made.nth(f, |f| f.checks());
    let entry = made
        .code
        .funcs
        .get_mut(FuncIdx(u32::try_from(f).expect("few")));
    entry.expect("it is there").results = 3;
    let at = made.nth(f, |func| {
        let mut all = 0..func.made.body.ins.len();
        all.find(|at| matches!(func.ins(*at), Ok(Ins::Enter { .. })))
    });
    assert_eq!(enters(&made), Err((at.expect("an enter"), Wrong::Results)));
}
