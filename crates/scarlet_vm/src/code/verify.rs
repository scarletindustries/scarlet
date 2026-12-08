//! The check of the instructions that are to run.
//!
//! The compiler's counts are checked in Core IR (`scarlet_ir`), and here what the loader made of
//! them is. Each function is gone over once, and for each register it is known what it holds: a
//! value with a reference the frame has to give up, a value that has none, or nothing that may be
//! read. A function is refused where an instruction reads a register that holds nothing, gives up
//! one it does not hold, writes over one and does not say so, says so of one that holds nothing,
//! or ends the frame with something held. So a frame gives up each reference once, and nothing
//! else does: the interpreter does not look at what it writes over or leaves.
//!
//! A value that is moved out of a register is still there as a word, and where a function starts
//! its registers hold what earlier frames left. Such a word is stale. It may look like a cell
//! that has been freed, or that something else holds. Where two ways come together and only one
//! of them has a reference in a register, the other must have what is no cell there, and the
//! register is [`State::left`]: what is in it may be given up, and may not be read. When the other
//! way may have a stale word, it is [`State::torn`], and can be neither given up nor left.
//!
//! Every way on but three goes to an instruction that the walk has not been to. A block is gone over
//! when every way to it has been, so each instruction is gone over once. The three are a jump back
//! to the function's first instruction, where the registers have to be as they are when it is
//! called, one behind a probe's miss that [`super::layout`] has put behind the rest, which is
//! no loop and comes in order with the others, and one from the function's first instructions where
//! those are again ([`super::turn`]). The last finds the registers as they are there when the
//! function starts, and has to leave them as they are behind its first instructions.
//!
//! What is not checked is what the types say a value may be ([`Body::kinds`]) and which
//! constructors of a type have no fields ([`Body::words`]). An audited run checks the first.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fmt;

use scarlet_ir::core_ir::MAX_PARTS;
use scarlet_ir::tivec::Idx;

use super::alloc::param;
use super::emit::Laid;
use super::ins::{Calls, EntryPc, Ins, Label, Makes, Pc, Reg, Role, Slot, VReg};
use super::moves::{Body, Fitted};
use super::regset::RegSet;
use super::slots::{Holds, Lending, Slots, Unspilled};
use super::turn::Turn;
use super::{Code, Entry, Made, Room};
use crate::frame::{self, CLOSURE, FIRST, LINK};
use crate::stop::{Broken, Stop};

/// A loaded program whose instructions balance. Only [`check`] makes one, and nothing else runs.
pub(crate) struct Checked {
    code: Code,
    maps: Box<[(u32, Map)]>,
}

/// What the registers and the slots of a frame are at an instruction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Map {
    /// Those that hold a reference, or what is no cell.
    pub(crate) held: RegSet,
    /// Those that hold what is no cell.
    pub(crate) plain: RegSet,
    /// Those that hold what is lent to the frame. The others are stale.
    pub(crate) lent: RegSet,
    pub(crate) slots: Slots,
}

impl std::ops::Deref for Checked {
    type Target = Code;

    fn deref(&self) -> &Code {
        &self.code
    }
}

impl Checked {
    /// What the registers are at instruction `pc`. At a call that is while its callee runs. Only a
    /// load for an audited run knows.
    pub(crate) fn map_at(&self, pc: usize) -> Option<&Map> {
        let pc = u32::try_from(pc).ok()?;
        let at = self.maps.binary_search_by_key(&pc, |(at, _)| *at).ok()?;
        self.maps.get(at).map(|(_, map)| map)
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
            Wrong::Torn(r) => write!(f, "gives up {r}, which may hold what is stale"),
            Wrong::NoPlace(r) => write!(f, "names {r}, which is no place for a value"),
            Wrong::Lent(r) => write!(f, "hands on {r}, which is only lent"),
            Wrong::NotLent(r) => write!(f, "lends {r} on as if it was lent"),
            Wrong::Unspills(Slot(s)) => write!(f, "reads slot {s}, which holds nothing"),
            Wrong::Spills(Slot(s)) => write!(f, "writes over a reference in slot {s}"),
            Wrong::LeftSlot(Slot(s)) => write!(f, "leaves a reference in slot {s}"),
            Wrong::NoSlot(Slot(s)) => write!(f, "names slot {s}, which its frame has not"),
            Wrong::Closure => f.write_str("needs the closure that its frame runs as"),
            Wrong::Callee => f.write_str("calls what cannot be called by name"),
            Wrong::Arity => f.write_str("passes the wrong number of arguments"),
            Wrong::Results => f.write_str("gives or takes back other values than the other end"),
            Wrong::Frame => f.write_str("has the size of another frame"),
            Wrong::Target => f.write_str("goes on where its function has no instruction"),
            Wrong::Loop => f.write_str("is come to only from itself"),
            Wrong::Turn => f.write_str("goes back to where the registers hold something else"),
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
    /// It gives up a register that holds a reference only when the run came one way, and may hold
    /// a stale word when it came another.
    Torn(Reg),
    /// It names a register that is no place for a value of this frame.
    NoPlace(Reg),
    /// It gives up, takes or hands on as held what is lent to the frame.
    Lent(Reg),
    /// It lends on, or reads a lent part of, what the frame holds or what may be stale.
    NotLent(Reg),
    /// It reads a slot that holds nothing to read.
    Unspills(Slot),
    /// It writes over a reference in a slot.
    Spills(Slot),
    /// It ends the frame, or goes back to its start, with a reference in a slot.
    LeftSlot(Slot),
    /// It names a slot that the frame does not have.
    NoSlot(Slot),
    /// It needs the closure that the frame runs as, and that keeps none, or the other way round.
    Closure,
    /// It calls no function's start, or one that only a function value runs.
    Callee,
    /// It passes as many arguments as the callee does not take.
    Arity,
    /// It takes back other values than its callee gives, or gives back other values than its
    /// function does: one, or the parts of a tuple and as many.
    Results,
    /// It keeps less of the frame than it may, or more than there is.
    Frame,
    /// It goes on where there is no instruction of the function.
    Target,
    /// It goes round in a loop that is none of the function's start.
    Loop,
    /// It goes back into the function's first instructions with other registers than come there
    /// from the start.
    Turn,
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
    let mut all = BTreeMap::new();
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
        let maps = maps.then_some(&mut all);
        function.check(&mut room, maps).map_err(|(at, why)| {
            let func = entry.name.clone();
            Stop::broken(Broken::Unchecked(Box::new(Unchecked { func, at, why })))
        })?;
    }
    let maps = all.into_iter().collect();
    Ok(Checked { code, maps })
}

/// What the registers and the slots of a frame hold. A register that is in none of these is
/// stale.
#[derive(Clone, Default, PartialEq)]
struct State {
    /// Those that hold something an instruction may read.
    full: RegSet,
    /// Those of them with a reference that has to be given up.
    any: RegSet,
    /// Those of them with one if what they hold is a big Int.
    int: RegSet,
    /// Those of them that hold what is lent to the frame.
    lent: RegSet,
    /// Those that hold either a reference that has to be given up or what is no cell.
    left: RegSet,
    /// Those that hold what is no cell, and that nothing may read.
    clear: RegSet,
    /// Those that hold a reference that has to be given up or a stale word.
    torn: RegSet,
    /// Nothing is read of what a slot lends once the slot has given it up.
    lending: Lending,
    /// Those of `lent` that hold a part of what another register holds, with that. They are stale
    /// once that is.
    parts: Vec<(Reg, Reg)>,
}

impl State {
    /// Those that hold something to give up, or may.
    fn held(&self) -> RegSet {
        self.any.with(&self.int).with(&self.left)
    }

    /// Those that hold no cell.
    fn plain(&self) -> RegSet {
        let counted = self.any.with(&self.int).with(&self.lent);
        self.clear.with(&self.full.without(&counted))
    }

    fn map(&self) -> Map {
        Map {
            held: self.held(),
            plain: self.plain(),
            lent: self.lent,
            slots: self.lending.slots(),
        }
    }

    fn kind(&self, r: Reg) -> Makes {
        match (self.any.has(r), self.int.has(r)) {
            (true, _) => Makes::Any,
            (false, true) => Makes::Int,
            (false, false) if self.lent.has(r) => Makes::Lent,
            (false, false) => Makes::NoCell,
        }
    }

    fn holds(&self, r: Reg) -> bool {
        self.any.has(r) || self.int.has(r) || self.left.has(r)
    }

    /// `r` is stale.
    fn stale(&mut self, r: Reg) {
        self.full.remove(r);
        self.any.remove(r);
        self.int.remove(r);
        self.lent.remove(r);
        self.left.remove(r);
        self.clear.remove(r);
        self.torn.remove(r);
        self.lending.end(r);
        self.parts.retain(|(part, _)| *part != r);
        while let Some((part, _)) = self.parts.iter().find(|(_, of)| *of == r) {
            self.stale(*part);
        }
    }

    /// The register that holds what lends `r`, when one does.
    fn lender(&self, r: Reg) -> Option<Reg> {
        let of = self.parts.iter().find(|(part, _)| *part == r);
        of.map(|(_, of)| *of)
    }

    /// The register that lends a part that is read of `r`.
    fn lends_part(&self, r: Reg) -> Option<Reg> {
        self.lender(r).or_else(|| self.any.has(r).then_some(r))
    }

    /// The parts that a register lends by one way or by both, of those in `full`. Where it is another
    /// register by each, the part is in `full` no more.
    fn parts_or(&self, other: &State, full: &mut RegSet) -> Vec<(Reg, Reg)> {
        for (part, of) in &self.parts {
            if other.lender(*part).is_some_and(|lender| lender != *of) {
                full.remove(*part);
            }
        }
        let mut all: Vec<(Reg, Reg)> = Vec::new();
        for lent in self.parts.iter().chain(&other.parts) {
            if full.has(lent.0) && !all.contains(lent) {
                all.push(*lent);
            }
        }
        all
    }

    /// `r` holds no cell, and nothing may read it.
    fn clear(&mut self, r: Reg) {
        self.stale(r);
        self.clear.add(r);
    }

    /// What `r` holds is no cell, and so is what is in the slot that lends it. It has no parts, so none
    /// that is there is lent by it.
    fn no_cell(&mut self, r: Reg) {
        self.lending.no_cell(r);
        self.parts.retain(|(_, of)| *of != r);
        match self.full.has(r) {
            true => self.fill(r, Makes::NoCell),
            false => self.clear(r),
        }
    }

    fn fill(&mut self, r: Reg, kind: Makes) {
        self.stale(r);
        self.full.add(r);
        match kind {
            Makes::NoCell => {}
            Makes::Lent => self.lent.add(r),
            Makes::Int => self.int.add(r),
            Makes::Any => self.any.add(r),
        }
    }

    /// What they hold at a place come to with `self` and with `other`.
    fn or(&self, other: &State) -> State {
        // Nothing may be read where one way holds it and to the other it is lent.
        let held_here = self.any.with(&self.int).within(&other.lent);
        let held_there = other.any.with(&other.int).within(&self.lent);
        let full = self.full.within(&other.full);
        let mut full = full.without(&held_here).without(&held_there);
        let lending = self.lending.or(&other.lending, &mut |r| full.remove(r));
        let parts = self.parts_or(other, &mut full);
        let any = self.any.with(&other.any).within(&full);
        let int = self.int.with(&other.int).within(&full).without(&any);
        let held = self.held().with(&other.held()).without(&full);
        // Where one way holds something, whether the other is sure to have no stale word.
        let sure = |state: &State| state.held().with(&state.plain());
        let sure = sure(self).within(&sure(other));
        let torn = held.without(&sure).with(&self.torn).with(&other.torn);
        State {
            full,
            any,
            int,
            lent: self.lent.with(&other.lent).within(&full),
            left: held.within(&sure),
            clear: self.plain().within(&other.plain()).without(&full),
            torn,
            lending,
            parts,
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
    /// Those of `targets` that its instruction goes to only with what is no cell, in order.
    plain: Vec<usize>,
    /// Those that it goes to with another.
    other: Vec<usize>,
    /// What the types say of the values that an instruction writes.
    kinds: Vec<Makes>,
    /// The registers that a move or a call reads, with what it does with each and what they hold.
    passed: Vec<(Reg, Role, Makes)>,
    /// The instructions that a [`Turn`] goes on at.
    heads: BTreeMap<usize, Head>,
}

/// What comes to an instruction that a [`Turn`] goes on at.
#[derive(Default)]
struct Head {
    /// From the function's start, once the walk has come there.
    first: Option<State>,
    /// From all the turns so far, with the instruction of one.
    back: Option<(usize, State)>,
}

impl Head {
    fn comes_back(&mut self, at: usize, state: &State) {
        match &mut self.back {
            None => self.back = Some((at, state.clone())),
            Some((_, so_far)) if so_far == state => {}
            Some((_, so_far)) => *so_far = so_far.or(state),
        }
    }

    /// Whether what comes back is no other than what came first.
    fn checks(&self) -> Result<(), Found> {
        match (&self.first, &self.back) {
            (Some(first), Some((_, back))) if first.or(back) == *first => Ok(()),
            (Some(_), Some((at, _))) => Err((*at, Wrong::Turn)),
            (None, Some((at, _))) => Err((*at, Wrong::Loop)),
            (Some(_) | None, None) => Ok(()),
        }
    }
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
            let kind = kind.unwrap_or(Makes::Any);
            match self.body.lent.has(i) {
                true => (r, kind.min(Makes::Lent)),
                false => (r, kind),
            }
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
        mut maps: Option<&mut BTreeMap<u32, Map>>,
    ) -> Result<(), Found> {
        self.count_ways(room)?;
        room.brought.clear();
        self.note_words(room);
        let mut walk = Some((0, self.at_start()));
        while let Some((at, mut state)) = walk.take() {
            let ins = *self.ins(at)?;
            // The first instructions are here again, and find what they do where they start.
            if let Some(turn) = self.turn_at(at).filter(|turn| turn.from == at) {
                state = self.starts_again(at, turn, &state)?;
            }
            if let Some(head) = room.heads.get_mut(&at) {
                head.first = Some(state.clone());
            }
            if let Some(maps) = maps.as_deref_mut() {
                let pcs = self.laid.pcs(at);
                let map = state.map();
                maps.extend(pcs.map(|pc| (pc, map.clone())));
            }
            let jumped = self.step(at, &ins, &mut state, room, maps.as_deref_mut())?;
            let targets = std::mem::take(&mut room.targets);
            let turn = self.turn_at(at);
            let by = goes_by(&ins);
            for target in &targets {
                let mut there = Cow::Borrowed(jumped.as_ref().unwrap_or(&state));
                if let Some(r) = by
                    && room.plain.binary_search(target).is_ok()
                {
                    there.to_mut().no_cell(r);
                }
                match target {
                    target if turn.is_some() => comes_back(room, at, *target, &there),
                    0 => self.goes_back(at, &there)?,
                    target => come(room, *target, &there),
                }
            }
            room.targets = targets;
            if let Some(r) = turn.and_then(|turn| self.no_cell_behind(at, turn, &room.words)) {
                state.no_cell(r);
            }
            let next = at.saturating_add(1);
            if ins.falls_through() && turn.is_some_and(|turn| turn.last == at) {
                comes_back(room, at, next, &state);
            } else if ins.falls_through() {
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
        if let Some(at) = room.to_come.iter().position(|ways| *ways > 0) {
            return Err((at, Wrong::Loop));
        }
        room.heads.values().try_for_each(Head::checks)
    }

    /// The turn that the instruction at `at` is part of. The walk comes from the function's start to
    /// wherever it goes on.
    fn turn_at(&self, at: usize) -> Option<Turn> {
        let turned = &self.made.body.turned;
        let up_to_here = turned.partition_point(|turn| turn.from <= at);
        let turn = up_to_here.checked_sub(1).and_then(|i| turned.get(i));
        turn.copied().filter(|turn| at <= turn.last)
    }

    /// The register that holds no cell where the instruction at `at` goes on, when that is the test of
    /// `turn`: the function's own test is for the same constructor, and jumps for those without
    /// fields.
    fn no_cell_behind(&self, at: usize, turn: Turn, words: &[bool]) -> Option<Reg> {
        let first = turn.test.checked_sub(turn.from)?.checked_add(turn.kept);
        let first = first.filter(|_| at == turn.test)?;
        let (
            Ok(Ins::JumpIfTag { src, tag, .. }),
            Ok(Ins::JumpUnlessTag {
                src: of, tag: is, ..
            }),
            Some(Ins::JumpUnlessTag { to: Label(l), .. }),
        ) = (self.ins(at), self.ins(first), self.made.body.ins.get(first))
        else {
            return None;
        };
        let word = words.get(*l as usize) == Some(&true);
        (src.0 == of.0 && tag == is && word).then_some(src.0)
    }

    /// Count the ways to each instruction that can be come to at all, but for those back to the
    /// first.
    fn count_ways(&self, room: &mut Scratch) -> Result<(), Found> {
        let Scratch {
            to_come,
            ready,
            targets,
            heads,
            ..
        } = room;
        heads.clear();
        to_come.clear();
        to_come.resize(self.made.body.ins.len(), 0);
        ready.clear();
        ready.push(0);
        while let Some(mut at) = ready.pop() {
            loop {
                let ins = self.ins(at)?;
                self.targets(at, ins, targets)?;
                let turn = self.turn_at(at);
                if turn.is_some() {
                    heads.extend(targets.drain(..).map(|target| (target, Head::default())));
                }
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
                if turn.is_some_and(|turn| turn.last == at) {
                    heads.insert(next, Head::default());
                    break;
                }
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
            lending: Lending::new(frame::slots(self.made.entry.own)),
            ..State::default()
        };
        if self.made.entry.closure.keeps() {
            state.fill(CLOSURE, Makes::Any);
        }
        self.made.params().for_each(|(r, kind)| state.fill(r, kind));
        state
    }

    /// Whether the registers are as they have to be where the function starts again: the
    /// parameters have what is passed, and beside them is nothing to give up.
    fn goes_back(&self, at: usize, state: &State) -> Result<(), Found> {
        let mut left = self.passes(at, state, &self.made)?;
        left.remove(CLOSURE);
        self.none_left(at, left, state)
    }

    /// What the registers hold where the function's first instructions are again, as `turn` says, when
    /// they are as they have to be there. Beside what they hold where the function starts are the
    /// constants that its loop keeps.
    fn starts_again(&self, at: usize, turn: Turn, state: &State) -> Result<State, Found> {
        self.goes_back(at, state)?;
        let mut start = self.at_start();
        for i in 0..turn.kept {
            let Ins::Const { dst, .. } = self.ins(i)? else {
                return Err((at, Wrong::Turn));
            };
            if !state.full.has(dst.0) || state.kind(dst.0) != Makes::NoCell {
                return Err((at, Wrong::Turn));
            }
            start.fill(dst.0, Makes::NoCell);
        }
        Ok(start)
    }

    /// The registers that hold something beside what is passed to `to`, whose parameters hold
    /// it. What they may hold by their types is not asked, because the types of two functions
    /// need not say the same of one value.
    fn passes(&self, at: usize, state: &State, to: &Func<'_>) -> Result<RegSet, Found> {
        let mut left = state.held().with(&state.torn);
        for (r, kind) in to.params() {
            if !state.full.has(r) {
                return Err((at, Wrong::Read(r)));
            }
            match (kind, state.kind(r)) {
                (Makes::Lent, Makes::Int | Makes::Any) => return Err((at, Wrong::NotLent(r))),
                (Makes::Int | Makes::Any, Makes::Lent) => return Err((at, Wrong::Lent(r))),
                (Makes::Lent, Makes::NoCell | Makes::Lent)
                | (Makes::Int | Makes::Any, Makes::NoCell | Makes::Int | Makes::Any)
                | (Makes::NoCell, _) => {}
            }
            // Neither the slot nor the register is to hold anything when the frame is another's.
            if state.lending.lender(r).is_some() || state.lender(r).is_some() {
                return Err((at, Wrong::NotLent(r)));
            }
            left.remove(r);
        }
        Ok(left)
    }

    /// Whether the registers in `left` are none, and no slot holds a reference.
    fn none_left(&self, at: usize, mut left: RegSet, state: &State) -> Result<(), Found> {
        match (left.take_highest(), state.lending.left()) {
            (Some(r), _) => Err((at, Wrong::Left(r))),
            (None, Some(slot)) => Err((at, Wrong::LeftSlot(slot))),
            (None, None) => Ok(()),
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

    /// Go on past `ins`, which is at `at`. Gives what the registers hold where it jumps to, if it
    /// may, and leaves where that is in `room`.
    fn step(
        &self,
        at: usize,
        ins: &Ins<Reg>,
        state: &mut State,
        room: &mut Scratch,
        maps: Option<&mut BTreeMap<u32, Map>>,
    ) -> Result<Option<State>, Found> {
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
            room.passed
                .extend(read.map(|(r, role)| (*r, *role, state.kind(*r))));
        }
        let mut jumped = (!room.targets.is_empty()).then(|| state.clone());
        self.spills(at, ins, state)?;
        let (ends, own) = (ins.leaves_frame(), RegSet::first(self.made.entry.own.len()));
        for (r, role) in operands.iter().copied() {
            self.place(at, r, role)?;
            match role {
                Role::Write { .. } | Role::WriteOnHit { .. } => continue,
                // The end of a frame looks no further up than its own registers.
                Role::Drop if ends && !own.has(r) => return wrong(Wrong::NoPlace(r)),
                Role::Drop if state.holds(r) => {}
                Role::Drop if state.torn.has(r) => return wrong(Wrong::Torn(r)),
                Role::Drop => return wrong(Wrong::NotHeld(r)),
                Role::Look | Role::End(_) | Role::Share | Role::Pass { .. } | Role::Take => {
                    let ended = jumped.as_ref().is_some_and(|jumped| !jumped.full.has(r));
                    if ended || !state.full.has(r) {
                        return wrong(Wrong::Read(r));
                    }
                }
            }
            self.lends(at, ins, r, role, state)?;
            match role {
                // An Int that ends leaves no cell behind.
                Role::End(on) => {
                    if on.going_on() {
                        state.clear(r);
                    }
                    if on.jumping()
                        && let Some(jumped) = &mut jumped
                    {
                        jumped.clear(r);
                    }
                }
                // What is no cell is still there, and has no reference that could go.
                Role::Pass { .. } | Role::Take if state.kind(r) == Makes::NoCell => {}
                Role::Pass { moved: true } | Role::Take | Role::Drop => state.stale(r),
                Role::Pass { moved: false } | Role::Look | Role::Share => {}
                Role::Write { .. } | Role::WriteOnHit { .. } => {}
            }
        }
        self.makes_function(at, ins)?;
        // Going on from here, the value is what the test is for.
        if let Some(r) = ins.no_cell_next() {
            state.no_cell(r);
        }
        self.frame(at, ins)?;
        self.results(at, ins)?;
        self.calls(at, ins, state, room, maps)?;
        self.writes(at, ins, state, room)?;
        if ins.leaves_frame() {
            self.none_left(at, state.held().with(&state.torn), state)?;
        }
        // It jumps where it has done something.
        if let (Some(_), Some(jumped)) = (ins.hit(), &mut jumped) {
            std::mem::swap(state, jumped);
        }
        Ok(jumped)
    }

    /// Whether `ins` may write the slot that it writes. It holds what the register did then.
    fn spills(&self, at: usize, ins: &Ins<Reg>, state: &mut State) -> Result<(), Found> {
        let Ins::Spill { to, src, .. } = *ins else {
            return Ok(());
        };
        match self.slot(at, to, state)? {
            Some(Holds::Counted | Holds::Torn) => Err((at, Wrong::Spills(to))),
            Some(Holds::NoCell | Holds::Lent) | None => {
                let kind = state.kind(src.0);
                state.lending.spill(to, kind);
                Ok(())
            }
        }
    }

    /// What `slot` holds, when the frame has it.
    fn slot(&self, at: usize, slot: Slot, state: &State) -> Result<Option<Holds>, Found> {
        match usize::from(slot.0) < frame::slots(self.made.entry.own) {
            true => Ok(state.lending.get(slot)),
            false => Err((at, Wrong::NoSlot(slot))),
        }
    }

    /// What `ins` gets out of a slot, when it reads one.
    fn unspills(
        &self,
        at: usize,
        ins: &Ins<Reg>,
        state: &mut State,
    ) -> Result<Option<Unspilled>, Found> {
        let Ins::Unspill { from, leaves, .. } = *ins else {
            return Ok(None);
        };
        self.slot(at, from, state)?;
        let mut gone = Vec::new();
        let lending = &mut state.lending;
        let got = lending.unspill(from, leaves, &mut |r| gone.push(r));
        gone.into_iter().for_each(|r| state.stale(r));
        got.map(Some).ok_or((at, Wrong::Unspills(from)))
    }

    /// Whether `ins` makes a value of no function that something is lent to. Whoever calls a value
    /// gives up what it passes.
    fn makes_function(&self, at: usize, ins: &Ins<Reg>) -> Result<(), Found> {
        let mut func = None;
        if let Ins::Closure { func: of, .. } | Ins::ClosureWide { func: of, .. } = *ins {
            func = Some(of);
        }
        if let Ins::Const { value, .. } | Ins::ConstOver { value, .. } = *ins {
            func = value.as_func();
        }
        let made = func.and_then(|func| self.named.get(func.index()));
        match made.is_some_and(|made| !made.body.lent.none() || made.entry.results != 1) {
            true => Err((at, Wrong::Callee)),
            false => Ok(()),
        }
    }

    /// Note which labels are places for a value that has no fields.
    fn note_words(&self, room: &mut Scratch) {
        room.words.clear();
        room.words.resize(self.made.body.labels.len(), false);
        for Label(l) in &self.made.body.words {
            if let Some(word) = room.words.get_mut(*l as usize) {
                *word = true;
            }
        }
    }

    /// Put those targets of `ins` in `plain` that it goes to only with a value that has no
    /// fields, or with a small Int.
    fn plain_targets(&self, at: usize, ins: &Ins<Reg>, room: &mut Scratch) {
        let Scratch {
            words,
            plain,
            other,
            ..
        } = room;
        plain.clear();
        other.clear();
        let body = self.made.body;
        let mut goes = |Label(l): Label, no_cell: bool| {
            if let Some(target) = body.labels.get(l as usize) {
                match no_cell {
                    true => plain.push(*target),
                    false => other.push(*target),
                }
            }
        };
        if let Ins::JumpIfTag { tag, .. } = ins {
            if let Some(ins) = body.ins.get(at) {
                ins.targets(&body.lists, &mut |l| goes(l, !tag.is_cell()));
            }
        } else if ins.tag_of().is_some() && !body.words.is_empty() {
            if let Some(ins) = body.ins.get(at) {
                ins.targets(&body.lists, &mut |l| {
                    goes(l, words.get(l.0 as usize) == Some(&true));
                });
            }
        } else if matches!(ins, Ins::SwitchInt { .. } | Ins::SwitchIntFar { .. }) {
            if let Some(ins) = body.ins.get(at) {
                ins.int_cases(&body.lists, &mut goes);
            }
        } else {
            return;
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
            state.stale(CLOSURE);
        }
        Ok(())
    }

    /// Whether what `ins` gives back is what the function does. A function value gives one.
    fn results(&self, at: usize, ins: &Ins<Reg>) -> Result<(), Found> {
        let own = self.made.entry.results;
        let gives_one = matches!(
            ins,
            Ins::Ret { .. }
                | Ins::RetDrop { .. }
                | Ins::RetClosure { .. }
                | Ins::TailCallValueFew { .. }
                | Ins::TailCallValue { .. }
                | Ins::TailCallValueWide { .. }
        );
        let fits = if let Ins::RetParts { srcs, .. } = *ins {
            parts(srcs.regs().len()) == Some(own)
        } else if let Ins::RetPartsWide { srcs, .. } = *ins {
            parts(srcs.regs(&self.code.lists).len()) == Some(own)
        } else {
            !gives_one || own == 1
        };
        match fits {
            true => Ok(()),
            false => Err((at, Wrong::Results)),
        }
    }

    /// Whether the size that `ins` has of the frame is its size.
    fn frame(&self, at: usize, ins: &Ins<Reg>) -> Result<(), Found> {
        let all = self.made.entry.own;
        let least = if ins.keeps_less() {
            usize::from(FIRST.0)
        } else {
            all.len()
        };
        let is = |of: Room| (least..=all.len()).contains(&of.len());
        match ins.own().is_none_or(is) {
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
        state: &mut State,
        room: &Scratch,
        maps: Option<&mut BTreeMap<u32, Map>>,
    ) -> Result<(), Found> {
        if ins.calls() {
            // A callee's frame starts behind what the call keeps of this one, so what is up there
            // is the callee's to write.
            let all = self.made.entry.own;
            let own = RegSet::first(ins.own().unwrap_or(all).len());
            let past = state.full.without(&RegSet::first(all.len()));
            let mut past = past.with(&state.held().with(&state.torn).without(&own));
            if let Some(r) = past.take_highest() {
                return Err((at, Wrong::NoPlace(r)));
            }
            state.clear.keep(&own);
            let past = state.full.without(&own);
            past.highest_first().for_each(|r| state.stale(r));
        }
        if ins.calls()
            && let (Some(maps), Some(pc)) = (maps, self.laid.real(at))
            && let Ok(pc) = u32::try_from(pc)
        {
            maps.insert(pc, state.map());
        }
        let to = match ins.callee() {
            Some(Calls::Own(to)) => {
                Some(self.made).filter(|made| made.entry.pc.index() == to.index())
            }
            Some(Calls::Named(to)) => self.named(to),
            Some(Calls::Enters(to)) => {
                let to = self.named(to).ok_or((at, Wrong::Callee))?;
                if to.entry.results != self.made.entry.results {
                    return Err((at, Wrong::Results));
                }
                let left = self.passes(at, state, &to)?;
                return self.none_left(at, left, state);
            }
            None => return Ok(()),
        };
        let to = to.ok_or((at, Wrong::Callee))?;
        // Any other call takes back one.
        let takes = if let Ins::CallParts { dsts, .. } = *ins {
            parts(dsts.dsts().len())
        } else if let Ins::CallPartsWide { dsts, .. } = *ins {
            parts(dsts.dsts(&self.code.lists).len())
        } else {
            Some(1)
        };
        if takes != Some(to.entry.results) {
            return Err((at, Wrong::Results));
        }
        if room.passed.len() != to.entry.params {
            return Err((at, Wrong::Arity));
        }
        for ((r, role, has), (_, kind)) in room.passed.iter().zip(to.params()) {
            let lends = *role == Role::Look;
            match kind {
                // What is lent has to be there when the callee is done.
                Makes::Lent if lends && !state.full.has(*r) => return Err((at, Wrong::Read(*r))),
                Makes::Lent if !lends && *has != Makes::NoCell => {
                    return Err((at, Wrong::NotLent(*r)));
                }
                Makes::Int | Makes::Any if lends && *has != Makes::NoCell => {
                    return Err((at, Wrong::Lent(*r)));
                }
                Makes::Lent | Makes::Int | Makes::Any | Makes::NoCell => {}
            }
        }
        Ok(())
    }

    /// Whether `ins`, which does `role` with `r`, may do that with what it holds. What is lent may
    /// be looked at, lent on and shared. Only a move may take it, and only where it is not a slot or
    /// a register that lends it. A part that is lent is read of what is lent, or of what the frame
    /// holds in a register.
    fn lends(
        &self,
        at: usize,
        ins: &Ins<Reg>,
        r: Reg,
        role: Role,
        state: &State,
    ) -> Result<(), Found> {
        let lent_part = matches!(ins, Ins::FieldLent { .. });
        let of_slot = state.lending.lender(r).is_some();
        if lent_part && of_slot {
            return Err((at, Wrong::NotLent(r)));
        }
        let of_frame = of_slot || state.lender(r).is_some();
        let wrong = match (state.kind(r), role) {
            (Makes::Lent, Role::End(_) | Role::Drop) => true,
            (Makes::Lent, Role::Take | Role::Pass { moved: true }) => of_frame || !ins.moves(),
            (Makes::Lent, Role::Look | Role::Share | Role::Pass { moved: false }) => false,
            (Makes::Lent, Role::Write { .. } | Role::WriteOnHit { .. }) => false,
            (Makes::Int, _) if lent_part => return Err((at, Wrong::NotLent(r))),
            (Makes::NoCell | Makes::Int | Makes::Any, _) => false,
        };
        match wrong {
            true => Err((at, Wrong::Lent(r))),
            false => Ok(()),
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
        let slot = self.unspills(at, ins, state)?;
        let mut lender = None;
        if let Ins::FieldLent { src, .. } = *ins {
            lender = state.lends_part(src.0);
        }
        let makes = slot.as_ref().map_or(ins.makes(), |slot| slot.makes);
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
            match (over, state.holds(r), state.torn.has(r)) {
                (true, true, false) | (false, false, false) => {}
                (true, _, true) => return Err((at, Wrong::Torn(r))),
                (true, false, false) => return Err((at, Wrong::NotOver(r))),
                (false, _, _) => return Err((at, Wrong::Over(r))),
            }
            let makes = match ins.moves() {
                true => room.passed.get(nth).map_or(Makes::Any, |(_, role, kind)| {
                    kind.handed_on(*role != (Role::Pass { moved: false }))
                }),
                false => makes,
            };
            let kind = match (makes, room.kinds.get(nth).copied().unwrap_or(Makes::Any)) {
                (Makes::NoCell | Makes::Lent, kind) => makes.min(kind),
                // What has a reference is not lent, whatever is said of it.
                (Makes::Int | Makes::Any, Makes::Lent) => makes,
                (Makes::Int | Makes::Any, kind) => makes.min(kind),
            };
            state.fill(r, kind);
            if let Some(lender) = slot.as_ref().and_then(|slot| slot.lender) {
                state.lending.lend(r, lender);
            }
            if let Some(of) = lender
                && state.lent.has(r)
            {
                state.parts.push((r, of));
            }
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

/// How many parts `n` values are: none for fewer than two or more than [`MAX_PARTS`].
fn parts(n: usize) -> Option<usize> {
    (2..=MAX_PARTS).contains(&n).then_some(n)
}

/// Bring `state` to instruction `to`.
fn come(room: &mut Scratch, to: usize, state: &State) {
    let here = match room.brought.remove(&to) {
        Some(here) => here.or(state),
        None => state.clone(),
    };
    room.brought.insert(to, here);
    if let Some(ways) = room.to_come.get_mut(to) {
        *ways = ways.saturating_sub(1);
        if *ways == 0 {
            room.ready.push(to);
        }
    }
}

/// Bring `state` to instruction `to` from a turn's instruction at `at`.
fn comes_back(room: &mut Scratch, at: usize, to: usize, state: &State) {
    room.heads.entry(to).or_default().comes_back(at, state);
}

/// The register of the value that says where `ins` goes on.
fn goes_by(ins: &Ins<Reg>) -> Option<Reg> {
    if let Ins::JumpIfTag { src, .. } | Ins::SwitchInt { src, .. } | Ins::SwitchIntFar { src, .. } =
        ins
    {
        return Some(src.0);
    }
    ins.tag_of()
}

#[cfg(test)]
mod tests;
