//! The check of the instructions that are to run.
//!
//! The compiler's counts are checked in Core IR (`scarlet_ir`), and here what the loader made of
//! them is. Each function is gone over once, and for each register it is known what it holds: a
//! value with a reference the frame has to give up, a value that has none, or nothing that may be
//! read. A function is refused where an instruction reads a register that holds nothing, gives up
//! one it does not hold, writes over one and does not say so, says so of one that holds nothing,
//! or ends the frame with something held. So a frame gives up each reference once, and the
//! interpreter's own looking at what it writes over and leaves finds none that no instruction
//! speaks of.
//!
//! An Int that has ended may stay where it was until its register is written over or the frame
//! ends, and so may any value a short way in front of a return. Where two ways come together and
//! only one of them has it, the register is [`State::left`]: it may hold something that has to be
//! given up, and nothing may read it.
//!
//! Every way on but two goes to an instruction that the walk has not been to. A block is gone over
//! when every way to it has been, so each instruction is gone over once. The two are a jump back
//! to the function's first instruction, where the registers have to be as they are when it is
//! called but for those the loader says ([`Body::left`]), and one behind a probe's miss that
//! [`super::layout`] has put behind the rest, which is no loop and comes in order with the others.
//!
//! What is not checked is what the types say a value may be ([`Body::kinds`]) and which
//! constructors of a type have no fields ([`Body::words`]). An audited run checks the first.

use std::collections::BTreeMap;
use std::fmt;

use super::alloc::param;
use super::emit::Laid;
use super::ins::{Calls, EntryPc, Ins, Label, Makes, Pc, Reg, Role, VReg};
use super::moves::{Body, Fitted};
use super::regset::RegSet;
use super::{Code, Entry, Made};
use crate::frame::{CLOSURE, LINK};
use crate::stop::{Broken, Stop};

/// A loaded program whose instructions balance. Only [`check`] makes one, and nothing else runs.
pub(crate) struct Checked {
    code: Code,
    held: BTreeMap<u32, RegSet>,
}

impl std::ops::Deref for Checked {
    type Target = Code;

    fn deref(&self) -> &Code {
        &self.code
    }
}

impl Checked {
    /// The registers that hold a reference at instruction `pc`. At a call they are the ones that
    /// hold one while its callee runs. Only a load for an audited run knows.
    pub(crate) fn held_at(&self, pc: usize) -> Option<&RegSet> {
        self.held.get(&u32::try_from(pc).ok()?)
    }
}

/// Why a function's instructions are refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Unchecked {
    func: String,
    /// The instruction, by its number in the function.
    at: usize,
    why: Wrong,
}

impl fmt::Display for Unchecked {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Unchecked { func, at, why } = self;
        write!(f, "instruction {at} of {func} ")?;
        match why {
            Wrong::Read(r) => write!(f, "reads {r}, which holds nothing"),
            Wrong::NotHeld(r) => write!(f, "gives up {r}, which holds no reference"),
            Wrong::Over(r) => write!(f, "writes over a reference in {r}"),
            Wrong::NotOver(r) => write!(f, "gives up what it writes over in {r}, where nothing is"),
            Wrong::Twice(r) => write!(f, "writes {r} twice"),
            Wrong::Left(r) => write!(f, "leaves a reference in {r}"),
            Wrong::NoPlace(r) => write!(f, "names {r}, which is no place for a value"),
            Wrong::Closure => f.write_str("needs the closure that its frame runs as"),
            Wrong::Callee => f.write_str("calls what cannot be called by name"),
            Wrong::Arity => f.write_str("passes the wrong number of arguments"),
            Wrong::Frame => f.write_str("has the size of another frame"),
            Wrong::Target => f.write_str("goes on where its function has no instruction"),
            Wrong::Loop => f.write_str("is come to only from itself"),
        }
    }
}

/// What is wrong with an instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Wrong {
    /// It reads a register that holds nothing to read.
    Read(Reg),
    /// It gives up a register that holds no reference.
    NotHeld(Reg),
    /// It writes over a reference and does not say that it gives it up.
    Over(Reg),
    /// It says that it writes over a reference, and there is none.
    NotOver(Reg),
    /// It writes a register twice.
    Twice(Reg),
    /// It ends the frame, or goes back to its start, with a reference in a register.
    Left(Reg),
    /// It names a register that is no place for a value of this frame.
    NoPlace(Reg),
    /// It needs the closure that the frame runs as, and that keeps none, or the other way round.
    Closure,
    /// It calls no function's start, or one that only a function value runs.
    Callee,
    /// It passes as many arguments as the callee does not take.
    Arity,
    /// It has a frame's size that is not its own.
    Frame,
    /// It goes on where there is no instruction of the function.
    Target,
    /// It goes round in a loop that is none of the function's start.
    Loop,
}

/// What was `made`, when each of its functions balances. With `maps` it is known afterwards what
/// is held at each call and at each audit.
pub(super) fn check(made: Made, maps: bool) -> Result<Checked, Stop> {
    let Made {
        code,
        funcs,
        toplevels,
        laid,
    } = made;
    let mut held = BTreeMap::new();
    let mut room = Scratch::default();
    let named: Vec<Func<'_>> = (&code.funcs)
        .into_iter()
        .zip(&funcs)
        .map(Func::of)
        .collect();
    let tops = code.toplevels.iter().zip(&toplevels).map(Func::of);
    for (made, laid) in named.iter().copied().chain(tops).zip(&laid) {
        let function = Function {
            code: &code,
            named: &named,
            made,
            laid,
        };
        let entry = made.entry;
        let maps = maps.then_some(&mut held);
        function.check(&mut room, maps).map_err(|(at, why)| {
            let func = entry.name.clone();
            Stop::broken(Broken::Unchecked(Box::new(Unchecked { func, at, why })))
        })?;
    }
    Ok(Checked { code, held })
}

/// What the registers of a frame hold.
#[derive(Clone, Copy, Default)]
struct State {
    /// Those that hold something an instruction may read.
    full: RegSet,
    /// Those of them with a reference that has to be given up.
    any: RegSet,
    /// Those of them with one if what they hold is a big Int.
    int: RegSet,
    /// Those that may hold something that has ended and that nothing has given up.
    left: RegSet,
    /// Those of these that may hold other than an Int.
    left_any: RegSet,
}

impl State {
    /// Those that hold something to give up, or may.
    fn held(&self) -> RegSet {
        self.any.with(&self.int).with(&self.left)
    }

    fn kind(&self, r: Reg) -> Makes {
        match (self.any.has(r), self.int.has(r)) {
            (true, _) => Makes::Any,
            (false, true) => Makes::Int,
            (false, false) => Makes::NoCell,
        }
    }

    fn holds(&self, r: Reg) -> bool {
        self.any.has(r) || self.int.has(r) || self.left.has(r)
    }

    /// `r` has nothing to read and nothing to give up.
    fn empty(&mut self, r: Reg) {
        self.full.remove(r);
        self.let_go(r);
    }

    /// `r` has nothing to give up.
    fn let_go(&mut self, r: Reg) {
        self.any.remove(r);
        self.int.remove(r);
        self.left.remove(r);
        self.left_any.remove(r);
    }

    fn fill(&mut self, r: Reg, kind: Makes) {
        self.let_go(r);
        self.full.add(r);
        match kind {
            Makes::NoCell => {}
            Makes::Int => self.int.add(r),
            Makes::Any => self.any.add(r),
        }
    }

    /// What they hold at a place come to with `self` and with `other`.
    fn or(&self, other: &State) -> State {
        let full = self.full.within(&other.full);
        let any = self.any.with(&other.any).within(&full);
        let int = self.int.with(&other.int).within(&full).without(&any);
        let left = self.held().with(&other.held()).without(&full);
        let others = |state: &State| state.any.with(&state.left_any);
        State {
            full,
            any,
            int,
            left,
            left_any: others(self).with(&others(other)).within(&left),
        }
    }
}

/// Space for the check of one function, kept between them.
#[derive(Default)]
struct Scratch {
    /// How many ways come to each instruction that the walk has not taken yet.
    to_come: Vec<u32>,
    /// What the ways so far bring to each instruction that has others than from the one in front.
    brought: BTreeMap<usize, State>,
    /// Instructions to go on at.
    ready: Vec<usize>,
    operands: Vec<(Reg, Role)>,
    targets: Vec<usize>,
    /// Which labels of the function are places for a value that has no fields.
    words: Vec<bool>,
    /// Those of `targets` that its instruction goes to only with such a value, in order.
    plain: Vec<usize>,
    /// Those that it goes to with another.
    other: Vec<usize>,
    /// What the types say of the values that an instruction writes.
    kinds: Vec<Makes>,
    /// The registers that a move or a call reads, with what they hold.
    passed: Vec<(Reg, Makes)>,
}

/// What is wrong, at which instruction.
type Found = (usize, Wrong);

/// A function as it is called, and what its instructions were made from.
#[derive(Clone, Copy)]
struct Func<'a> {
    entry: &'a Entry,
    body: &'a Body,
}

impl<'a> Func<'a> {
    fn of((entry, f): (&'a Entry, &'a Fitted)) -> Func<'a> {
        let body = &f.body;
        Func { entry, body }
    }

    /// The register of each parameter, with what it may hold.
    fn params(&self) -> impl Iterator<Item = (Reg, Makes)> {
        let regs = (0..self.entry.params).filter_map(param);
        regs.enumerate().map(|(i, r)| {
            let v = self.body.params.get(i);
            let kind = v.and_then(|v| self.body.kinds.get(v.0 as usize).copied().flatten());
            (r, kind.unwrap_or(Makes::Any))
        })
    }
}

/// One function, for the walk over it.
struct Function<'a> {
    code: &'a Code,
    /// Every function that has a name, in the order of their places.
    named: &'a [Func<'a>],
    made: Func<'a>,
    laid: &'a Laid,
}

impl Function<'_> {
    /// Instruction `at` of the function.
    fn ins(&self, at: usize) -> Result<&Ins<Reg>, Found> {
        let pc = self.laid.real(at).filter(|_| at < self.made.body.ins.len());
        let ins = pc.and_then(|pc| self.code.ins.get(pc));
        ins.ok_or((at, Wrong::Target))
    }

    /// Put the instructions that the one at `at` may jump to in `to`, each once.
    fn targets(&self, at: usize, ins: &Ins<Reg>, to: &mut Vec<usize>) -> Result<(), Found> {
        to.clear();
        let mut lost = false;
        ins.targets(
            &self.code.lists,
            &mut |Pc(pc)| match self.laid.index_of(pc) {
                Some(target) if target < self.made.body.ins.len() => to.push(target),
                Some(_) | None => lost = true,
            },
        );
        to.sort_unstable();
        to.dedup();
        match lost {
            true => Err((at, Wrong::Target)),
            false => Ok(()),
        }
    }

    fn check(
        &self,
        room: &mut Scratch,
        mut maps: Option<&mut BTreeMap<u32, RegSet>>,
    ) -> Result<(), Found> {
        self.count_ways(room)?;
        room.brought.clear();
        self.note_words(room);
        let mut walk = Some((0, self.at_start()));
        while let Some((at, mut state)) = walk.take() {
            let ins = *self.ins(at)?;
            if let Some(maps) = maps.as_deref_mut() {
                let pcs = self.laid.pcs(at);
                maps.extend(pcs.map(|pc| (pc, state.held())));
            }
            let jumped = self.step(at, &ins, &mut state, room, maps.as_deref_mut())?;
            let targets = std::mem::take(&mut room.targets);
            for target in &targets {
                let mut there = jumped;
                if let Ins::JumpUnlessTag { src, .. } | Ins::Switch { src, .. } = ins
                    && room.plain.binary_search(target).is_ok()
                {
                    there.let_go(src.0);
                }
                match target {
                    0 => self.goes_back(at, &there)?,
                    target => come(room, *target, &there),
                }
            }
            room.targets = targets;
            if ins.falls_through() {
                let next = at.saturating_add(1);
                // Nothing else comes there.
                if room.to_come.get(next) == Some(&1) && !room.brought.contains_key(&next) {
                    if let Some(ways) = room.to_come.get_mut(next) {
                        *ways = 0;
                    }
                    walk = Some((next, state));
                    continue;
                }
                come(room, next, &state);
            }
            walk = room.ready.pop().and_then(|at| {
                let state = room.brought.remove(&at)?;
                Some((at, state))
            });
        }
        // What is left comes to itself.
        match room.to_come.iter().position(|ways| *ways > 0) {
            Some(at) => Err((at, Wrong::Loop)),
            None => Ok(()),
        }
    }

    /// Count the ways to each instruction that can be come to at all, but for those back to the
    /// first.
    fn count_ways(&self, room: &mut Scratch) -> Result<(), Found> {
        let Scratch {
            to_come,
            ready,
            targets,
            ..
        } = room;
        to_come.clear();
        to_come.resize(self.made.body.ins.len(), 0);
        ready.clear();
        ready.push(0);
        while let Some(mut at) = ready.pop() {
            loop {
                let ins = self.ins(at)?;
                self.targets(at, ins, targets)?;
                for target in targets.iter().filter(|target| **target != 0) {
                    if let Some(ways) = to_come.get_mut(*target) {
                        if *ways == 0 {
                            ready.push(*target);
                        }
                        *ways = ways.saturating_add(1);
                    }
                }
                if !ins.falls_through() {
                    break;
                }
                let next = at.saturating_add(1);
                let ways = to_come.get_mut(next).ok_or((at, Wrong::Target))?;
                *ways = ways.saturating_add(1);
                if *ways > 1 {
                    break;
                }
                at = next;
            }
        }
        Ok(())
    }

    fn at_start(&self) -> State {
        let mut state = State {
            left: self.made.body.left,
            ..State::default()
        };
        if self.made.entry.closure.keeps() {
            state.fill(CLOSURE, Makes::Any);
        }
        self.made.params().for_each(|(r, kind)| state.fill(r, kind));
        state
    }

    /// Whether the registers are as they have to be where the function starts again: the
    /// parameters have what is passed, and beside them is only what it lets be left there, which
    /// is an Int or nothing.
    fn goes_back(&self, at: usize, state: &State) -> Result<(), Found> {
        let mut left = self.passes(at, state, &self.made)?;
        left.remove(CLOSURE);
        let mut ints = self.made.body.left;
        ints.remove_all(&state.any.with(&state.left_any));
        left.remove_all(&ints);
        self.none_left(at, left)
    }

    /// The registers that hold something beside what is passed to `to`, whose parameters hold
    /// it. What they may hold by their types is not asked, because the types of two functions
    /// need not say the same of one value.
    fn passes(&self, at: usize, state: &State, to: &Func<'_>) -> Result<RegSet, Found> {
        let mut left = state.held();
        for (r, _) in to.params() {
            if !state.full.has(r) {
                return Err((at, Wrong::Read(r)));
            }
            left.remove(r);
        }
        Ok(left)
    }

    fn none_left(&self, at: usize, mut left: RegSet) -> Result<(), Found> {
        match left.take_highest() {
            Some(r) => Err((at, Wrong::Left(r))),
            None => Ok(()),
        }
    }

    /// Whether an instruction may name `r` as one of the frame's values. A tail call may put an
    /// argument past the frame's end, where no callee of this frame's can be then.
    fn place(&self, at: usize, r: Reg, role: Role) -> Result<(), Found> {
        match r == LINK || r == CLOSURE && role != Role::Drop {
            true => Err((at, Wrong::NoPlace(r))),
            false => Ok(()),
        }
    }

    /// Go on past `ins`, which is at `at`. Gives what the registers hold where it jumps to, and
    /// leaves where that is in `room`.
    fn step(
        &self,
        at: usize,
        ins: &Ins<Reg>,
        state: &mut State,
        room: &mut Scratch,
        maps: Option<&mut BTreeMap<u32, RegSet>>,
    ) -> Result<State, Found> {
        let wrong = |why| Err((at, why));
        self.targets(at, ins, &mut room.targets)?;
        self.plain_targets(at, ins, room);
        let lists = &self.code.lists;
        let operands = &mut room.operands;
        operands.clear();
        ins.operands(lists, &mut |r, role| operands.push((r, role)));
        self.reads_closure(at, ins, state)?;
        room.passed.clear();
        if ins.moves() || ins.calls() {
            let read = operands.iter().filter(|(_, role)| !role.writes());
            room.passed.extend(read.map(|(r, _)| (*r, state.kind(*r))));
        }
        let mut jumped = *state;
        let (ends, own) = (ins.gives_up_all(), RegSet::first(self.made.entry.own.len()));
        for (r, role) in operands.iter().copied() {
            self.place(at, r, role)?;
            match role {
                Role::Write { .. } | Role::WriteOnHit { .. } => continue,
                // The end of a frame looks no further up than its own registers.
                Role::Drop if ends && !own.has(r) => return wrong(Wrong::NoPlace(r)),
                Role::Drop if state.holds(r) => {}
                Role::Drop => return wrong(Wrong::NotHeld(r)),
                Role::Look | Role::End(_) | Role::Share | Role::Pass { .. } | Role::Take => {
                    if !state.full.has(r) || !jumped.full.has(r) {
                        return wrong(Wrong::Read(r));
                    }
                }
            }
            if role.empties() {
                state.empty(r);
            }
            if let Role::End(on) = role
                && on.jumping()
            {
                jumped.empty(r);
            }
        }
        // Going on from here, the value is the constructor the test is for.
        if let Ins::JumpUnlessTag { src, tag, .. } = ins
            && !tag.is_cell()
        {
            state.let_go(src.0);
        }
        self.frame(at, ins)?;
        self.calls(at, ins, state, room, maps)?;
        self.writes(at, ins, state, room)?;
        if ins.gives_up_all() {
            self.none_left(at, state.held())?;
        }
        Ok(jumped)
    }

    /// Note which labels are places for a value that has no fields.
    fn note_words(&self, room: &mut Scratch) {
        room.words.clear();
        room.words.resize(self.made.body.labels.len(), false);
        for (Label(l), _) in &self.made.body.words {
            if let Some(word) = room.words.get_mut(*l as usize) {
                *word = true;
            }
        }
    }

    /// Put those targets of `ins` in `plain` that it goes to only with a value that has no
    /// fields.
    fn plain_targets(&self, at: usize, ins: &Ins<Reg>, room: &mut Scratch) {
        let Scratch {
            words,
            plain,
            other,
            ..
        } = room;
        plain.clear();
        other.clear();
        if self.made.body.words.is_empty()
            || !matches!(ins, Ins::JumpUnlessTag { .. } | Ins::Switch { .. })
        {
            return;
        }
        let body = self.made.body;
        if let Some(ins) = body.ins.get(at) {
            ins.targets(&body.lists, &mut |Label(l)| {
                if let Some(target) = body.labels.get(l as usize) {
                    match words.get(l as usize) {
                        Some(true) => plain.push(*target),
                        Some(false) | None => other.push(*target),
                    }
                }
            });
        }
        // One that it goes to with another value too is none of them.
        other.sort_unstable();
        plain.sort_unstable();
        plain.retain(|target| other.binary_search(target).is_err());
    }

    /// Whether `ins` reads the closure that the frame runs as only where it runs as one. It is
    /// given up by a return that says so.
    fn reads_closure(&self, at: usize, ins: &Ins<Reg>, state: &mut State) -> Result<(), Found> {
        let returns = matches!(ins, Ins::RetClosure { .. });
        let reads = matches!(
            ins,
            Ins::GetCapture { .. }
                | Ins::GetSelf { .. }
                | Ins::CallSelf { .. }
                | Ins::CallSelfWide { .. }
        );
        if (returns || reads) && !state.any.has(CLOSURE) {
            return Err((at, Wrong::Closure));
        }
        if returns {
            state.empty(CLOSURE);
        }
        Ok(())
    }

    /// Whether the size that `ins` has of the frame is its size.
    fn frame(&self, at: usize, ins: &Ins<Reg>) -> Result<(), Found> {
        let own = self.made.entry.own;
        let is = ins.own().is_none_or(|of| of == own);
        match is && ins.last().is_none_or(|last| last == own.last()) {
            true => Ok(()),
            false => Err((at, Wrong::Frame)),
        }
    }

    /// Whether `ins` passes what the function it calls takes. `state` is what the registers hold
    /// while that runs.
    fn calls(
        &self,
        at: usize,
        ins: &Ins<Reg>,
        state: &State,
        room: &Scratch,
        maps: Option<&mut BTreeMap<u32, RegSet>>,
    ) -> Result<(), Found> {
        if ins.calls() {
            // A callee's frame starts where this one ends.
            let mut past = state.full.with(&state.left);
            past.remove_all(&RegSet::first(self.made.entry.own.len()));
            if let Some(r) = past.take_highest() {
                return Err((at, Wrong::NoPlace(r)));
            }
        }
        if ins.calls()
            && let (Some(maps), Some(pc)) = (maps, self.laid.real(at))
            && let Ok(pc) = u32::try_from(pc)
        {
            maps.insert(pc, state.held());
        }
        let to = match ins.callee() {
            Some(Calls::Own(to)) => {
                Some(self.made).filter(|made| made.entry.pc.index() == to.index())
            }
            Some(Calls::Named(to)) => self.named(to),
            Some(Calls::Enters(to)) => {
                let to = self.named(to).ok_or((at, Wrong::Callee))?;
                let left = self.passes(at, state, &to)?;
                return self.none_left(at, left);
            }
            None => return Ok(()),
        };
        let to = to.ok_or((at, Wrong::Callee))?;
        match room.passed.len() == to.entry.params {
            true => Ok(()),
            false => Err((at, Wrong::Arity)),
        }
    }

    /// The function that a call by name goes to. One that keeps a closure has none.
    fn named(&self, to: EntryPc) -> Option<Func<'_>> {
        let starts = |made: &Func<'_>| made.entry.pc.index();
        let i = self.named.binary_search_by_key(&to.index(), starts).ok()?;
        let made = self.named.get(i).copied();
        made.filter(|made| !made.entry.closure.keeps())
    }

    /// What `ins` writes, once it has read.
    fn writes(
        &self,
        at: usize,
        ins: &Ins<Reg>,
        state: &mut State,
        room: &mut Scratch,
    ) -> Result<(), Found> {
        self.written_kinds(at, &mut room.kinds);
        let mut written = RegSet::default();
        let makes = ins.makes();
        let writes = room.operands.iter().filter_map(|(r, role)| match role {
            Role::Write { over } | Role::WriteOnHit { over } => Some((*r, *over)),
            Role::Look | Role::End(_) | Role::Share => None,
            Role::Pass { .. } | Role::Take | Role::Drop => None,
        });
        for (nth, (r, over)) in writes.enumerate() {
            if written.has(r) {
                return Err((at, Wrong::Twice(r)));
            }
            written.add(r);
            match (over, state.holds(r)) {
                (true, true) | (false, false) => {}
                (true, false) => return Err((at, Wrong::NotOver(r))),
                (false, true) => return Err((at, Wrong::Over(r))),
            }
            let makes = match ins.moves() {
                true => room.passed.get(nth).map_or(Makes::Any, |(_, kind)| *kind),
                false => makes,
            };
            let kind = match makes {
                Makes::NoCell => Makes::NoCell,
                Makes::Int | Makes::Any => {
                    makes.min(room.kinds.get(nth).copied().unwrap_or(Makes::Any))
                }
            };
            state.fill(r, kind);
        }
        Ok(())
    }

    /// Put what the types say of the values that instruction `at` writes in `to`, in order.
    fn written_kinds(&self, at: usize, to: &mut Vec<Makes>) {
        to.clear();
        let body = self.made.body;
        if let Some(ins) = body.ins.get(at) {
            ins.operands(&body.lists, &mut |VReg(v), role| {
                if role.writes() {
                    let kind = body.kinds.get(v as usize).copied().flatten();
                    to.push(kind.unwrap_or(Makes::Any));
                }
            });
        }
    }
}

/// Bring `state` to instruction `to`.
fn come(room: &mut Scratch, to: usize, state: &State) {
    let here = match room.brought.remove(&to) {
        Some(here) => here.or(state),
        None => *state,
    };
    room.brought.insert(to, here);
    if let Some(ways) = room.to_come.get_mut(to) {
        *ways = ways.saturating_sub(1);
        if *ways == 0 {
            room.ready.push(to);
        }
    }
}

#[cfg(test)]
mod tests;
