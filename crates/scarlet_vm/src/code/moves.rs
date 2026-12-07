//! Tail calls as moves and a jump.
//!
//! A call in tail position to a function the loader knows takes over the frame.
//! What has ended and is still in its register is given up, the arguments go to
//! the registers of the callee's parameters, and the run goes on at the callee's
//! first instruction. No other register is looked at. Only here, where every
//! value has its register, is it known what that takes. An argument that is in
//! its parameter's register already takes nothing.
//!
//! The moves happen as if all at once, so one is made only when nothing still
//! reads the register it writes. When every register left to write is still
//! read, they are in cycles, and each is turned in one instruction that reads
//! all its registers before it writes one (`Move2` and `Move3`), or in a few
//! when it is long. So no register is ever needed to put one aside.
//!
//! Here too it is known where a value is given up that ends and has no instruction for it
//! ([`Step::End`]). Its register keeps the reference until it is written, or the frame ends, and
//! the instruction that does it gives up what it finds there: it has a form that does, or a
//! `Drop` goes in front. A return and a call of a function value say which registers those are.
//! But the interpreter does not look at what a register holds before it is told to give it up,
//! and a register that a value was moved out of still has the word. So such a reference may be
//! left only where every way that comes together has it there, or has what is no cell for
//! certain. Where one does not, each of them is given up where it ends ([`Ends`]). So is one that
//! would be given up by a tail call's `Drop` behind a place where ways come together, which would
//! run on all of them.
//!
//! What a register may hold is found in one walk over the function, which is enough because
//! every jump so far goes forward. The jump back at a tail call to self is made here, after
//! everything that counts on that, and nothing is left at one. The walk also finds the `Drop`s
//! of registers that can hold no cell, which are left out.

use std::collections::BTreeMap;

use scarlet_ir::core_ir::Lent;
use smallvec::SmallVec;

use super::alloc::{Assigned, param, room};
use super::ins::{
    Arg, Callee, Dead, DeadList, Dst, Gone, Ins, Label, Lists, Makes, RetGives, Role, TailGives,
    Taken, VReg,
};
use super::regset::RegSet;
use super::slots::Lending;
use super::translate::{Step, TailTo};
use super::{ReadsClosure, Reg, Room, Unfit, WhyId, add};
use crate::frame::{self, CLOSURE, FIRST, WINDOW};
use crate::stop::{Broken, Stop};

/// A function's instructions, and where its values are.
pub(super) struct Body {
    pub(super) ins: Vec<Ins<VReg>>,
    pub(super) lists: Lists<VReg>,
    /// Where each label is, as the number of the instruction it stands at.
    pub(super) labels: Vec<usize>,
    /// The register of each value, by its number, when it has one.
    pub(super) regs: Vec<Option<Reg>>,
    /// [`Draft::kinds`](super::translate::Draft::kinds).
    pub(super) kinds: Vec<Option<Makes>>,
    pub(super) params: Vec<VReg>,
    /// Each label that only a switch jumps to, and only for constructors with no fields.
    pub(super) words: Vec<Label>,
    /// How many registers its frame has.
    pub(super) own: Room,
    /// What it reads of the closure it runs as.
    pub(super) closure: ReadsClosure,
    /// The parameters that are lent to it.
    pub(super) lent: Lent,
}

/// A function ready to be given its place among the others.
pub(super) struct Fitted {
    pub(super) name: String,
    /// How many arguments it takes.
    pub(super) params: usize,
    /// How many values it gives back.
    pub(super) results: usize,
    pub(super) body: Body,
}

impl Fitted {
    pub(super) fn new(name: String, params: usize, results: usize, body: Body) -> Fitted {
        Fitted {
            name,
            params,
            results,
            body,
        }
    }

    /// A function that stops with `why` when it is called. Its arguments still
    /// arrive in its registers.
    pub(super) fn bad(
        name: String,
        params: usize,
        results: usize,
        lent: Lent,
        why: WhyId,
    ) -> Fitted {
        let body = Body {
            ins: vec![Ins::Bad { why }],
            lists: Lists::default(),
            labels: Vec::new(),
            regs: Vec::new(),
            kinds: Vec::new(),
            params: Vec::new(),
            words: Vec::new(),
            own: room(params.saturating_add(usize::from(FIRST.0))),
            closure: ReadsClosure::Nothing,
            lent,
        };
        Fitted {
            name,
            params,
            results,
            body,
        }
    }

    /// The stop for a call by name to this function, which needs a closure.
    pub(super) fn called_by_name(&self) -> Stop {
        let func = self.name.clone();
        Stop::broken(Broken::CalledByName { func })
    }
}

/// Make every tail call in `f` the instructions that do it, and say of each value that ends
/// without an instruction what gives it up.
pub(super) fn expand(mut f: Assigned) -> Result<Body, Unfit> {
    let mut ends = Ends::new(&f);
    let lists = std::mem::take(&mut f.lists);
    let had = lists.regs.len();
    let mut made = walk(&f, lists, &mut ends, &Drops::default())?;
    // Ways come together behind what ends on them, so only now is it known of all. Few functions
    // have any that is given up where it ends.
    if let Some(drops) = ends.drops() {
        let mut lists = made.lists;
        lists.regs.truncate(had);
        made = walk(&f, lists, &mut ends, &drops)?;
    }
    let words = f.words.iter().map(|(l, _)| *l);
    let words = words.chain(f.slot_words.iter().copied()).collect();
    Ok(Body {
        ins: made.ins,
        lists: made.lists,
        labels: made.labels,
        regs: made.regs,
        kinds: f.kinds,
        params: f.params,
        words,
        own: f.own,
        closure: f.closure,
        lent: f.lent,
    })
}

/// What [`walk`] makes of a function.
struct Made {
    ins: Vec<Ins<VReg>>,
    lists: Lists<VReg>,
    labels: Vec<usize>,
    regs: Vec<Option<Reg>>,
}

/// Go over `f`, where the values that `drops` has are given up where they end, and find out for
/// `ends` which of the others should be.
fn walk(f: &Assigned, lists: Lists<VReg>, ends: &mut Ends, drops: &Drops) -> Result<Made, Unfit> {
    let mut at = Walk::new(f)?;
    let mut out = Out {
        ins: Vec::with_capacity(f.steps.len()),
        lists,
        regs: f.regs.clone(),
        names: [None; WINDOW],
        ended: Vec::new(),
        given_up: BTreeMap::new(),
        from: [None; WINDOW],
        reads: [0; WINDOW],
    };
    let mut labels = vec![0; f.labels.len()];
    let mut start = None;
    for (i, step) in f.steps.iter().enumerate() {
        // What ends one behind the other is given up at once.
        let ends_too = match step {
            Step::End(_) => !at.arrives(i),
            Step::Ins(_) | Step::TailCall { .. } => false,
        };
        if !ends_too {
            out.drop_ended()?;
        }
        while let Some(Label(l)) = at.arrive(i, ends) {
            if let Some(place) = labels.get_mut(l as usize) {
                *place = out.ins.len();
            }
        }
        let (to, args) = match step {
            Step::End(v) => {
                if drops.has(i) && !at.empty(*v, &out.regs) {
                    out.ended.push(*v);
                    at.drop(*v, &out.regs);
                } else {
                    at.end(i, *v, &out.regs)?;
                }
                continue;
            }
            Step::Ins(Ins::Drop { reg }) if at.empty(reg.0, &out.regs) => continue,
            Step::Ins(ins) => {
                let mut ins = *ins;
                if ins.leaves_frame() {
                    out.give_up_at_end(&mut ins, at.held.pending(), f.closure)?;
                }
                for r in at.before(i, &mut ins, &out.lists, &out.regs) {
                    out.give_up(r)?;
                }
                at.pass(&ins, &out.lists, &out.regs, &f.kinds, ends)?;
                out.ins.push(ins);
                continue;
            }
            Step::TailCall { to, args } => (to, args),
        };
        let mut pending = at.held.pending();
        let front = out.ins.len();
        out.pass(args, &mut pending)?;
        ends.part_met(&at.held, &pending);
        // What no move gave up goes in front of them all.
        if pending.len() > 0 {
            let moves = out.ins.split_off(front);
            out.give_up_all(pending)?;
            out.ins.extend(moves);
        }
        match to {
            TailTo::Own => {
                let to = match start {
                    Some(to) => to,
                    None => *start.insert(add(&mut labels, 0).map(Label)?),
                };
                out.ins.push(Ins::Jump { to });
            }
            TailTo::Func(func) => {
                if f.closure.keeps() {
                    out.give_up(CLOSURE)?;
                }
                let to = Callee(*func);
                out.ins.push(Ins::Enter { to });
            }
        }
        at.leave();
    }
    Ok(Made {
        ins: out.ins,
        lists: out.lists,
        labels,
        regs: out.regs,
    })
}

/// The [`Step::End`]s of a function, each by the number of its step. Those that two ways bring to
/// one register are one group, and what becomes of one of it becomes of all.
#[derive(Default)]
struct Ends {
    /// Another of the group of each, or itself for the one that stands for it.
    of: Vec<usize>,
    /// Whether the one that stands for a group is one that a way brings where another has
    /// neither it nor what is no cell, or that is better given up where it ends.
    apart: Vec<bool>,
}

/// The [`Step::End`]s that a value is given up at, by the number of the step.
#[derive(Default)]
struct Drops(Vec<bool>);

impl Drops {
    fn has(&self, end: usize) -> bool {
        self.0.get(end) == Some(&true)
    }
}

impl Ends {
    fn new(f: &Assigned) -> Ends {
        let ends = |step: &Step| match step {
            Step::End(_) => true,
            Step::Ins(_) | Step::TailCall { .. } => false,
        };
        // Where no ways come together every one of them has what it has.
        if f.labels.is_empty() || !f.steps.iter().any(ends) {
            return Ends::default();
        }
        Ends {
            of: (0..f.steps.len()).collect(),
            apart: vec![false; f.steps.len()],
        }
    }

    /// The one that stands for the group of `end`.
    fn group(&mut self, mut end: usize) -> usize {
        while let Some(next) = self.of.get(end).copied()
            && next != end
        {
            // Each is put nearer on the way.
            let after = self.of.get(next).copied().unwrap_or(next);
            if let Some(of) = self.of.get_mut(end) {
                *of = after;
            }
            end = after;
        }
        end
    }

    fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.group(a), self.group(b));
        // The first stands for both, so what is asked for often is near.
        let (to, from) = (a.min(b), a.max(b));
        if let Some(of) = self.of.get_mut(from) {
            *of = to;
        }
        if self.apart.get(from) == Some(&true) {
            self.part(to);
        }
    }

    /// Say that what `end` left is to be given up there.
    fn part(&mut self, end: usize) {
        let group = self.group(end);
        if let Some(apart) = self.apart.get_mut(group) {
            *apart = true;
        }
    }

    /// Go past a tail call's `Drop`s of `gone`. One behind a place where ways come together runs on each of
    /// them, and an end that stands on one of them alone need not cost the others anything.
    fn part_met(&mut self, held: &Held, gone: &RegSet) {
        for ended in &held.ended {
            if ended.met && gone.has(ended.reg) {
                self.part(ended.end as usize);
            }
        }
    }

    /// Those that are given up where they end, when there are any.
    fn drops(&mut self) -> Option<Drops> {
        if !self.apart.contains(&true) {
            return None;
        }
        let all = 0..self.of.len();
        let apart = all.map(|end| {
            let group = self.group(end);
            self.apart.get(group) == Some(&true)
        });
        Some(Drops(apart.collect()))
    }
}

/// Every label of `labels` with where it stands, the last first.
pub(super) fn labels_by_place(labels: &[usize]) -> Vec<(usize, Label)> {
    let numbered = labels.iter().copied().zip((0..).map(Label));
    let mut all: Vec<(usize, Label)> = numbered.collect();
    all.sort_unstable_by_key(|(at, _)| std::cmp::Reverse(*at));
    all
}

/// What may be in the registers.
#[derive(Clone, Default)]
struct Held {
    /// Those that may hold a cell, unless the only kind it can be is a big Int.
    cells: RegSet,
    /// Those that may hold a big Int and no other cell.
    ints: RegSet,
    /// Those that can hold no cell. What is in none of the three may be stale.
    plain: RegSet,
    /// Those of the first two with a reference that ended, the lowest first.
    ended: SmallVec<[Ended; 4]>,
    lending: Lending,
}

/// A register with a reference that ended at a [`Step::End`].
#[derive(Clone, Copy)]
struct Ended {
    reg: Reg,
    /// Whether ways have come together since.
    met: bool,
    /// The step.
    end: u32,
}

impl Held {
    fn makes(&self, r: Reg) -> Makes {
        match (self.cells.has(r), self.ints.has(r)) {
            (true, _) => Makes::Any,
            (false, true) => Makes::Int,
            (false, false) => Makes::NoCell,
        }
    }

    /// Nothing may be read from `r`, and nothing is there to give up.
    fn stale(&mut self, r: Reg) {
        self.cells.remove(r);
        self.ints.remove(r);
        self.plain.remove(r);
        self.ended.retain(|ended| ended.reg != r);
        self.lending.end(r);
    }

    /// What `r` holds is no cell, and so is what is in the slot that lends it.
    fn no_cell(&mut self, r: Reg) {
        self.lending.no_cell(r);
        self.set(r, Makes::NoCell);
    }

    fn set(&mut self, r: Reg, makes: Makes) {
        self.stale(r);
        match makes {
            Makes::NoCell => self.plain.add(r),
            Makes::Int => self.ints.add(r),
            Makes::Lent | Makes::Any => self.cells.add(r),
        }
    }

    /// The registers that have to be given up.
    fn pending(&self) -> RegSet {
        let mut all = RegSet::default();
        self.ended.iter().for_each(|ended| all.add(ended.reg));
        all
    }

    /// The end that left what is in `r`.
    fn ended_in(&self, r: Reg) -> Option<Ended> {
        self.ended.iter().find(|ended| ended.reg == r).copied()
    }

    /// Have what ended on either way be what ended on both, where [`Self::or`] comes to.
    fn or_ended(&mut self, other: &Held, ends: &mut Ends) {
        let mut here = std::mem::take(&mut self.ended).into_iter().peekable();
        let mut there = other.ended.iter().copied().peekable();
        loop {
            let ended = match (here.peek(), there.peek()) {
                (Some(a), Some(b)) if a.reg == b.reg => {
                    ends.join(a.end as usize, b.end as usize);
                    there.next();
                    here.next()
                }
                (Some(a), b) if b.is_none_or(|b| a.reg.0 < b.reg.0) => {
                    if !other.plain.has(a.reg) {
                        ends.part(a.end as usize);
                    }
                    here.next()
                }
                (Some(_) | None, Some(b)) => {
                    if !self.plain.has(b.reg) {
                        ends.part(b.end as usize);
                    }
                    there.next()
                }
                (Some(_) | None, None) => break,
            };
            let met = true;
            self.ended.extend(ended.map(|ended| Ended { met, ..ended }));
        }
    }

    /// What may be in them at a place come to with `self` and with `other`.
    fn or(&mut self, other: &Held, ends: &mut Ends) {
        self.or_ended(other, ends);
        self.cells.add_all(&other.cells);
        self.ints.add_all(&other.ints);
        self.plain.keep(&other.plain);
        self.lending = self.lending.or(&other.lending, &mut |_| {});
    }
}

/// The walk over a function, at the step it has reached.
struct Walk {
    held: Held,
    /// Whether anything comes here.
    reached: bool,
    /// What the jumps so far bring to each label that they go to.
    brought: Vec<Option<Held>>,
    /// Every label with the step it stands at, the first last.
    labels: Vec<(usize, Label)>,
    /// The register that can hold no cell where each label stands, because only a
    /// switch jumps there, for what has no fields.
    words: Vec<Option<Reg>>,
    /// [`Assigned::over`], the first last.
    over: Vec<(usize, VReg)>,
}

impl Walk {
    fn new(f: &Assigned) -> Result<Walk, Unfit> {
        let mut held = Held {
            lending: Lending::new(frame::slots(f.own)),
            ..Held::default()
        };
        for (i, v) in f.params.iter().enumerate() {
            if let Some(r) = param(i) {
                held.set(r, kind(&f.kinds, *v)?);
            }
        }
        let mut words = vec![None; f.labels.len()];
        for (Label(l), v) in &f.words {
            let reg = f.regs.get(v.0 as usize).copied().flatten();
            if let Some(word) = words.get_mut(*l as usize) {
                *word = reg;
            }
        }
        Ok(Walk {
            held,
            words,
            over: f.over.iter().rev().copied().collect(),
            reached: true,
            brought: vec![None; f.labels.len()],
            labels: labels_by_place(&f.labels),
        })
    }

    /// Come to one of the labels at step `i` that it has not come to yet.
    fn arrive(&mut self, i: usize, ends: &mut Ends) -> Option<Label> {
        let (_, label) = self.labels.pop_if(|(at, _)| *at <= i)?;
        let brought = self.brought.get_mut(label.0 as usize);
        if let Some(mut brought) = brought.and_then(Option::take) {
            // Only of those who jump to this label, and not of others who come here.
            if let Some(Some(r)) = self.words.get(label.0 as usize) {
                brought.set(*r, Makes::NoCell);
            }
            match self.reached {
                true => self.held.or(&brought, ends),
                false => self.held = brought,
            }
            self.reached = true;
        }
        Some(label)
    }

    /// Whether a label stands at step `i` that it has not come to yet.
    fn arrives(&self, i: usize) -> bool {
        self.labels.last().is_some_and(|(at, _)| *at <= i)
    }

    /// Nothing comes on from here.
    fn leave(&mut self) {
        self.held = Held::default();
        self.reached = false;
    }

    /// Whether no cell can be in the register of `v`.
    fn empty(&self, v: VReg, regs: &[Option<Reg>]) -> bool {
        let reg = regs.get(v.0 as usize).copied().flatten();
        reg.is_some_and(|r| self.held.makes(r) == Makes::NoCell)
    }

    /// Go on past the `Drop` of `v`.
    fn drop(&mut self, v: VReg, regs: &[Option<Reg>]) {
        if let Some(r) = regs.get(v.0 as usize).copied().flatten() {
            self.held.stale(r);
        }
    }

    /// Go on past step `i`, where `v` ends and is left in its register.
    fn end(&mut self, i: usize, v: VReg, regs: &[Option<Reg>]) -> Result<(), Unfit> {
        let reg = regs.get(v.0 as usize).copied().flatten();
        if let Some(reg) = reg.filter(|r| self.held.makes(*r) != Makes::NoCell) {
            let end = u32::try_from(i).map_err(|_| Unfit::TooLong)?;
            let met = false;
            let ended = &mut self.held.ended;
            let at = ended.partition_point(|ended| ended.reg.0 < reg.0);
            ended.insert(at, Ended { reg, met, end });
        }
        Ok(())
    }

    /// Have `ins`, which is step `i`, give up what it writes over of what has ended, and of what
    /// ends straight behind it. Gives the registers with more of the first than it can, which are
    /// given up in front.
    fn before(
        &mut self,
        i: usize,
        ins: &mut Ins<VReg>,
        lists: &Lists<VReg>,
        regs: &[Option<Reg>],
    ) -> Vec<Reg> {
        while let Some((_, v)) = self.over.pop_if(|(at, _)| *at <= i) {
            if !self.empty(v, regs) {
                ins.over(v);
            }
        }
        let mut over = Vec::new();
        if !self.held.ended.is_empty() {
            ins.operands(lists, &mut |v, role| {
                if role.writes()
                    && let Some(r) = regs.get(v.0 as usize).copied().flatten()
                    && self.held.ended_in(r).is_some()
                {
                    over.push((v, r));
                }
            });
        }
        over.retain(|(v, _)| !ins.over(*v));
        let front: Vec<Reg> = over.into_iter().map(|(_, r)| r).collect();
        front.iter().for_each(|r| self.held.stale(*r));
        front
    }

    /// Go on past `ins`.
    fn pass(
        &mut self,
        ins: &Ins<VReg>,
        lists: &Lists<VReg>,
        regs: &[Option<Reg>],
        kinds: &[Option<Makes>],
        ends: &mut Ends,
    ) -> Result<(), Unfit> {
        let reg = |v: VReg| regs.get(v.0 as usize).copied().flatten();
        // What nothing comes to is followed by what comes by other ways.
        if !self.reached {
            return Ok(());
        }
        // A jump takes nothing and writes nothing, but an Int may end there.
        let mut jumps = false;
        ins.targets(lists, &mut |_| jumps = true);
        if jumps {
            let mut jumped = self.held.clone();
            ins.operands(lists, &mut |v, role| match role {
                Role::End(on) if on.jumping() => {
                    if let Some(r) = reg(v) {
                        jumped.set(r, Makes::NoCell);
                    }
                }
                Role::End(_) | Role::Look | Role::Share | Role::Pass { .. } => {}
                Role::Take | Role::Drop | Role::Write { .. } | Role::WriteOnHit { .. } => {}
            });
            // Each place once, and first as one for any Int.
            let mut places: SmallVec<[(Label, bool); 8]> = SmallVec::new();
            let by = ins.int_cases(lists, &mut |l, small| places.push((l, small)));
            if by.is_none() {
                ins.targets(lists, &mut |l| places.push((l, false)));
            }
            places.sort_unstable();
            places.dedup_by_key(|(l, _)| *l);
            let mut small = None;
            while let Some((Label(l), is_small)) = places.pop() {
                let held = match by.and_then(reg).filter(|_| is_small) {
                    Some(r) => small.get_or_insert_with(|| {
                        let mut held = jumped.clone();
                        held.no_cell(r);
                        held
                    }),
                    None => &mut jumped,
                };
                match self.brought.get_mut(l as usize) {
                    Some(Some(brought)) => brought.or(held, ends),
                    Some(none) if places.is_empty() => *none = Some(std::mem::take(held)),
                    Some(none) => *none = Some(held.clone()),
                    None => {}
                }
            }
        }
        if !ins.falls_through() {
            self.leave();
            return Ok(());
        }
        // Going on from here, the value is what the test is for.
        if let Some(r) = ins.no_cell_next().and_then(reg) {
            self.held.no_cell(r);
        }
        let mut lender = None;
        let makes = match ins {
            Ins::Spill { to, src, .. } => {
                if let Some(r) = reg(src.0) {
                    let makes = self.held.makes(r).min(kind(kinds, src.0)?);
                    self.held.lending.spill(*to, makes);
                }
                Makes::NoCell
            }
            Ins::Unspill { from, leaves, .. } => {
                let got = self.held.lending.unspill(*from, *leaves, &mut |_| {});
                let got = got.ok_or(Broken::ReadBeforeWritten)?;
                lender = got.lender;
                got.makes
            }
            Ins::Move { src, .. } | Ins::MoveOver { src, .. } => {
                reg(src.reg).map_or(Makes::Any, |r| self.held.makes(r))
            }
            ins => ins.makes(),
        };
        // It writes after it has taken, so a register may be among both.
        ins.operands(lists, &mut |v, role| {
            if role.gives_away()
                && let Some(r) = reg(v)
            {
                match role {
                    // What is no cell stays what it is.
                    Role::Pass { .. } | Role::Take if self.held.plain.has(r) => {}
                    Role::End(_) => self.held.set(r, Makes::NoCell),
                    Role::Pass { .. } | Role::Take | Role::Drop => self.held.stale(r),
                    Role::Look | Role::Share => {}
                    Role::Write { .. } | Role::WriteOnHit { .. } => {}
                }
            }
        });
        let mut typed = Ok(());
        ins.operands(lists, &mut |v, role| {
            if !role.writes() {
                return;
            }
            match (reg(v), kind(kinds, v)) {
                (Some(r), Ok(kind)) => {
                    self.held.set(r, makes.min(kind));
                    if let Some(slot) = lender {
                        self.held.lending.lend(r, slot);
                    }
                }
                (None, Ok(_)) => {}
                (_, Err(why)) => typed = Err(why),
            }
        });
        typed
    }
}

/// What `v` may be by its type.
fn kind(kinds: &[Option<Makes>], v: VReg) -> Result<Makes, Unfit> {
    let kind = kinds.get(v.0 as usize).copied().flatten();
    kind.ok_or(Unfit::Broken(Broken::NoType))
}

/// The instructions made so far.
struct Out {
    ins: Vec<Ins<VReg>>,
    lists: Lists<VReg>,
    /// The register of each value. A register that no value stands for at a
    /// tail call gets a number here, for an instruction to name it by.
    regs: Vec<Option<Reg>>,
    /// The number each register got.
    names: [Option<VReg>; WINDOW],
    /// What ended at the steps in front and is given up here.
    ended: Vec<VReg>,
    /// The list of each set of registers given up at once, so that tail calls
    /// with the same one share it.
    given_up: BTreeMap<RegSet, DeadList>,
    // Space for one call's moves, as they were before it and after.
    /// For each register still to be written, the one it gets.
    from: [Option<Reg>; WINDOW],
    /// How many of those get each register.
    reads: [u16; WINDOW],
}

impl Out {
    /// Put `args` in the callee's parameters. A move that can gives up what is `pending` there,
    /// and takes it out.
    fn pass(&mut self, args: &[VReg], pending: &mut RegSet) -> Result<(), Unfit> {
        let mut stays = RegSet::default();
        for (i, v) in args.iter().enumerate() {
            let src = self.regs.get(v.0 as usize).copied().flatten();
            let (Some(dst), Some(src)) = (param(i), src) else {
                return Err(Broken::NoPlace.into());
            };
            if dst == src {
                stays.add(dst);
            } else {
                *slot(&mut self.from, dst)? = Some(src);
                let reads = slot(&mut self.reads, src)?;
                *reads = reads.saturating_add(1);
            }
        }
        let dsts = || (0..args.len()).filter_map(param);
        // Written now are the registers nothing still reads, and then each that
        // was read only for them.
        let mut takes: Vec<(Reg, Reg)> = Vec::new();
        let mut ready: Vec<Reg> = Vec::new();
        for dst in dsts().rev() {
            if *slot(&mut self.reads, dst)? == 0 && slot(&mut self.from, dst)?.is_some() {
                ready.push(dst);
            }
        }
        while let Some(dst) = ready.pop() {
            let Some(src) = slot(&mut self.from, dst)?.take() else {
                continue;
            };
            let reads = slot(&mut self.reads, src)?;
            *reads = reads.saturating_sub(1);
            let last = *reads == 0;
            if last && !stays.has(src) {
                takes.push((dst, src));
            } else {
                self.take(&takes, pending)?;
                takes.clear();
                let src = Arg::shared(self.name(src)?);
                let one = self.move_to(dst, src, pending)?;
                self.ins.push(one);
            }
            if last && slot(&mut self.from, src)?.is_some() {
                ready.push(src);
            }
        }
        self.take(&takes, pending)?;
        // What is left is in cycles, each register read for one other.
        for dst in dsts() {
            let mut cycle = Vec::new();
            let mut at = dst;
            while let Some(src) = slot(&mut self.from, at)?.take() {
                *slot(&mut self.reads, src)? = 0;
                cycle.push(at);
                at = src;
            }
            self.turn(&cycle, pending)?;
        }
        Ok(())
    }

    /// Give each register of `cycle` what the next one holds, and the last what
    /// the first does.
    fn turn(&mut self, mut cycle: &[Reg], pending: &mut RegSet) -> Result<(), Unfit> {
        while let [a, b, rest @ ..] = cycle {
            let Some(c) = rest.first() else {
                return self.take(&[(*a, *b), (*b, *a)], pending);
            };
            // The third then has what the first did, and takes its place in the
            // cycle that is left.
            self.take(&[(*a, *b), (*b, *c), (*c, *a)], pending)?;
            cycle = rest;
        }
        Ok(())
    }

    /// Move the second register of each pair to the first, three at a time. The
    /// three are read before one of them is written.
    fn take(&mut self, moves: &[(Reg, Reg)], pending: &mut RegSet) -> Result<(), Unfit> {
        for few in moves.chunks(3) {
            let moves = match *few {
                [(a, x)] => {
                    let src = Arg::moved(self.name(x)?);
                    self.move_to(a, src, pending)?
                }
                [(a, x), (b, y)] => Ins::Move2 {
                    dsts: [self.dst(a)?, self.dst(b)?],
                    srcs: [Taken(self.name(x)?), Taken(self.name(y)?)],
                },
                [(a, x), (b, y), (c, z)] => Ins::Move3 {
                    dsts: [self.dst(a)?, self.dst(b)?, self.dst(c)?],
                    srcs: [
                        Taken(self.name(x)?),
                        Taken(self.name(y)?),
                        Taken(self.name(z)?),
                    ],
                },
                _ => return Err(Broken::NoPlace.into()),
            };
            self.ins.push(moves);
        }
        Ok(())
    }

    /// The move of `src` to `r`, which gives up what is `pending` there unless all of it is to be
    /// given up at once.
    fn move_to(
        &mut self,
        r: Reg,
        src: Arg<VReg>,
        pending: &mut RegSet,
    ) -> Result<Ins<VReg>, Unfit> {
        let v = self.name(r)?;
        let mut one = Ins::Move { dst: Dst(v), src };
        if pending.len() <= FEW_DROPS && pending.has(r) && one.over(v) {
            pending.remove(r);
        }
        Ok(one)
    }

    /// Give up what ended at the steps in front, in order.
    fn drop_ended(&mut self) -> Result<(), Unfit> {
        if self.ended.len() <= FEW_DROPS as usize {
            let each = self.ended.drain(..).map(|v| Ins::Drop { reg: Dead(v) });
            self.ins.extend(each);
            return Ok(());
        }
        let ended = std::mem::take(&mut self.ended);
        let regs = add(&mut self.lists.regs, ended.into()).map(DeadList)?;
        self.ins.push(Ins::DropWide { regs });
        Ok(())
    }

    /// Give up every register in `gone`, from the top down.
    fn give_up_all(&mut self, mut gone: RegSet) -> Result<(), Unfit> {
        if gone.len() <= FEW_DROPS {
            while let Some(r) = gone.take_highest() {
                self.give_up(r)?;
            }
            return Ok(());
        }
        let regs = match self.given_up.get(&gone) {
            Some(regs) => *regs,
            None => {
                let of = gone;
                let mut names = Vec::new();
                while let Some(r) = gone.take_highest() {
                    names.push(self.name(r)?);
                }
                let regs = add(&mut self.lists.regs, names.into()).map(DeadList)?;
                self.given_up.insert(of, regs);
                regs
            }
        };
        self.ins.push(Ins::DropWide { regs });
        Ok(())
    }

    fn give_up(&mut self, r: Reg) -> Result<(), Unfit> {
        let reg = Dead(self.name(r)?);
        self.ins.push(Ins::Drop { reg });
        Ok(())
    }

    /// `r`, for a move to write.
    fn dst(&mut self, r: Reg) -> Result<Dst<VReg>, Unfit> {
        self.name(r).map(Dst)
    }

    /// Have `ins`, which ends the frame, give up the registers in `gone`, and the closure that
    /// the frame runs as when it keeps it.
    fn give_up_at_end(
        &mut self,
        ins: &mut Ins<VReg>,
        mut gone: RegSet,
        closure: ReadsClosure,
    ) -> Result<(), Unfit> {
        if let Ins::Ret { src } = *ins {
            let of = Gone::of(&mut gone);
            if !of.none() {
                let gone = RetGives(of);
                *ins = Ins::RetDrop { src, gone };
            }
            return self.give_up_all(gone);
        }
        if let Ins::RetClosure { gone: of, .. }
        | Ins::RetParts { gone: of, .. }
        | Ins::RetPartsWide { gone: of, .. } = ins
        {
            *of = RetGives(Gone::of(&mut gone));
            return self.give_up_all(gone);
        }
        if let Ins::TailCallValueFew { gone: of, .. }
        | Ins::TailCallValue { gone: of, .. }
        | Ins::TailCallValueWide { gone: of, .. } = ins
        {
            if closure.keeps() {
                gone.add(CLOSURE);
            }
            *of = TailGives(gone);
        }
        Ok(())
    }

    /// A value whose register is `r`.
    fn name(&mut self, r: Reg) -> Result<VReg, Unfit> {
        let name = slot(&mut self.names, r)?;
        if let Some(name) = name {
            return Ok(*name);
        }
        let v = add(&mut self.regs, Some(r)).map(VReg)?;
        *name = Some(v);
        Ok(v)
    }
}

/// How many registers are given up with a `Drop` each. One instruction for all
/// of them is cheaper from about here on.
const FEW_DROPS: u32 = 2;

/// What `of` has for `r`. It has something for each register.
fn slot<T>(of: &mut [T], r: Reg) -> Result<&mut T, Unfit> {
    let at = of.get_mut(usize::from(r.0));
    at.ok_or(Unfit::Broken(Broken::NoPlace))
}

#[cfg(test)]
mod tests;
