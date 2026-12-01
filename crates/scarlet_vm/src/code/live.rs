//! What is still to be read after each instruction.
//!
//! Every jump goes forward, so one walk from a function's end to its start
//! meets each instruction after everything that can run after it. The walk
//! keeps the values held at the point it has reached, and what it kept at each
//! label for the jumps there.
//!
//! It finds which values are held at once and so need a register each. A `Drop` is
//! a read for that, because it names the register. But a `Drop` that a return comes
//! soon after is left out, and the return gives the value up. What runs in between
//! makes no cell and calls nothing ([`Ins::brief`]). For a string or an Int it need only call
//! nothing, append to nothing and wait for nothing, because the end of one closes no handle.
//! A value that has no count, which by its type is no cell, is handed on from wherever it is,
//! and the compiler says so of each operand. But to take one empties its register while the
//! interpreter stores `Nil` there. So one that is still to be read is made one that is shared,
//! which adds nothing to it.
//!
//! A `Drop` straight after an instruction that writes a register is left out when that
//! register is the dropped value's, because the write gives up what the register held. So
//! such a value does not keep its register from what is written there.

use super::Unfit;
use super::ins::{Dst, Ins, Label, Lists, Makes, Role, Src, VReg};
use super::moves::labels_by_place;
use super::translate::{Draft, Step};
use crate::frame::MAX_VALUES;
use crate::stop::{Broken, Limit};

/// What [`settle`] found out about a function's values.
pub(super) struct Held {
    /// Each pair of values that a register cannot hold both of: one was
    /// written while the other was still held.
    pub(super) clashes: Vec<(VReg, VReg)>,
    /// Whether the instructions name each value, by its number.
    pub(super) named: Vec<bool>,
    /// Whether each step does nothing: a constant that nothing names, or a `Drop` that a
    /// return comes soon after.
    pub(super) idle: Vec<bool>,
    /// The `Drop`s that do nothing when the value they are of shares its register
    /// with one that the instruction in front writes.
    pub(super) overwritten: Vec<Overwritten>,
    /// Whether every way on from each step stops the run. The compiler gives up nothing on
    /// such a way.
    pub(super) doomed: Vec<bool>,
}

/// A `Drop` behind an instruction that writes a value, with nothing but others between.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Overwritten {
    /// The step that the `Drop` is.
    pub(super) step: usize,
    pub(super) dropped: VReg,
    /// The step that writes.
    pub(super) writer: usize,
    pub(super) written: VReg,
}

/// The values held where a label stands.
#[derive(Clone)]
struct AtLabel {
    held: Box<[VReg]>,
    /// [`Walk::end`].
    end: End,
    /// [`Walk::goes_on`].
    goes_on: bool,
    /// [`Walk::doomed`].
    doomed: bool,
}

/// What every way from a point comes to, past nothing but [`Ins::brief`]
/// instructions and `Drop`s that do nothing. Of two ways the later one here counts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum End {
    /// A return, or a tail call of a function value, either of which gives up
    /// every register.
    Return,
    /// The same, and a cell is taken apart on the way there. A value that holds
    /// that cell is better dropped before it, because then the cell has one holder
    /// and its fields move out.
    Open,
    /// Something else.
    Other,
}

/// Go over `draft` once from its end.
///
/// Fails when a path reads a value that nothing on it wrote, or when the
/// function holds more values at once than there are registers.
pub(super) fn settle(draft: &mut Draft) -> Result<Held, Unfit> {
    // A function's code is followed by the next one's, so nothing may go on
    // past its end, and no jump may go there.
    let end = draft.steps.len();
    let ends = draft.steps.last().is_some_and(|s| !s.falls_through());
    if !ends || draft.labels.iter().any(|at| *at >= end) {
        return Err(Unfit::Broken(Broken::RunsOff));
    }
    let values = draft.values as usize;
    let mut parts = vec![false; values];
    for step in &draft.steps {
        if let Step::Ins(ins) = step
            && let Some(Src(v)) = ins.reads_part_of()
            && let Some(part) = parts.get_mut(v.0 as usize)
        {
            *part = true;
        }
    }
    let mut walk = Walk {
        held: Set::new(values),
        labels: vec![None; draft.labels.len()],
        end: End::Other,
        goes_on: false,
        kinds: &draft.kinds,
        closes_nothing: &draft.closes_nothing,
        late: &mut draft.late,
        parts,
        next: Vec::new(),
        out: Held {
            clashes: Vec::new(),
            named: vec![false; values],
            idle: vec![false; draft.steps.len()],
            overwritten: Vec::new(),
            doomed: vec![false; draft.steps.len()],
        },
        doomed: false,
        operands: Vec::new(),
        targets: Vec::new(),
    };
    let mut labels = labels_by_place(&draft.labels).into_iter().peekable();
    for (at, step) in draft.steps.iter_mut().enumerate().rev() {
        walk.step(at, step, &mut draft.lists)?;
        walk.stand(&mut labels, at);
    }
    // Where the function starts, only its parameters have values.
    if !walk.held.items.iter().all(|v| draft.params.contains(v)) {
        return Err(Unfit::Broken(Broken::ReadBeforeWritten));
    }
    Ok(walk.out)
}

/// The walk, at the point it has reached.
struct Walk<'d> {
    /// The values that are read or given up from here on before anything
    /// writes them again.
    held: Set,
    /// What [`Self::held`] was at each label passed.
    labels: Vec<Option<AtLabel>>,
    end: End,
    /// Whether some way from here on calls a function and goes on behind that, waits, or
    /// appends to a string or a binary, which is done in place only where nothing else holds
    /// it. A tail call gives up what is left and would be held.
    goes_on: bool,
    /// [`Held::doomed`] of here.
    doomed: bool,
    /// [`Draft::kinds`].
    kinds: &'d [Option<Makes>],
    /// [`Draft::closes_nothing`].
    closes_nothing: &'d [bool],
    /// [`Draft::late`].
    late: &'d mut [bool],
    /// The values that something is read out of.
    parts: Vec<bool>,
    /// The `Drop`s that run straight after here, as their steps and what they are
    /// of, when nothing jumps to one of them.
    next: Vec<(usize, VReg)>,
    out: Held,
    // Space for one instruction's operands, kept between instructions.
    operands: Vec<(VReg, Role)>,
    targets: Vec<Label>,
}

impl Walk<'_> {
    /// Keep what is held at `at` for each label that stands there.
    fn stand(
        &mut self,
        labels: &mut std::iter::Peekable<impl Iterator<Item = (usize, Label)>>,
        at: usize,
    ) {
        while let Some((_, label)) = labels.next_if(|(place, _)| *place == at) {
            self.next.clear();
            let here = AtLabel {
                held: self.held.items.as_slice().into(),
                end: self.end,
                goes_on: self.goes_on,
                doomed: self.doomed,
            };
            if let Some(kept) = self.labels.get_mut(label.0 as usize) {
                *kept = Some(here);
            }
        }
    }

    /// Go back over `step`, which is step `at`.
    fn step(&mut self, at: usize, step: &mut Step, lists: &mut Lists<VReg>) -> Result<(), Unfit> {
        // Every instruction that names a constant comes after it, so the walk
        // has met them all. One that names none is the case of a number that
        // each instruction reading it holds.
        if let Step::Ins(Ins::Const { dst, .. }) = step {
            let Dst { reg: VReg(v), .. } = *dst;
            if self.out.named.get(v as usize) == Some(&false) {
                self.leave_out(at);
                return Ok(());
            }
        }
        if let Step::Ins(Ins::Drop { reg }) = step {
            let v = reg.0;
            let given_up = match self.end {
                End::Return => true,
                End::Open => self.parts.get(v.0 as usize) == Some(&false),
                End::Other => false,
            };
            let closes_nothing = self.closes_nothing.get(v.0 as usize) == Some(&true);
            if given_up || closes_nothing && !self.goes_on {
                if let Some(late) = self.late.get_mut(v.0 as usize) {
                    *late = true;
                }
                self.leave_out(at);
                return Ok(());
            }
            self.next.push((at, v));
        }
        step.targets(lists, &mut |l| self.targets.push(l));
        // A table names one place again and again.
        self.targets.sort_unstable();
        self.targets.dedup();
        self.end = match step {
            Step::Ins(ins) => self.end_from(ins, lists),
            Step::TailCall { .. } => End::Other,
        };
        if !step.falls_through() {
            self.held.clear();
            self.goes_on = false;
            self.doomed = step.stops() || !self.targets.is_empty();
        }
        if let Step::Ins(ins) = step {
            self.goes_on |= ins.calls() || ins.appends() || ins.waits();
        }
        self.operands.clear();
        step.operands(lists, &mut |v, role| self.operands.push((v, role)));
        if let Step::Ins(ins) = step {
            self.hand_over(ins, lists);
        }
        let on_hit = |role| matches!(role, Role::WriteOnHit { .. });
        // A value that is written only when it does not jump clashes with what is held
        // on that way alone, so this comes before what the landing holds is added.
        self.clash(at, on_hit);
        let mut targets = std::mem::take(&mut self.targets);
        for Label(l) in &targets {
            let kept = self.labels.get(*l as usize).and_then(Option::as_ref);
            let landing = kept.ok_or(Unfit::Broken(Broken::JumpsBack))?;
            self.goes_on |= landing.goes_on;
            self.doomed &= landing.doomed;
            landing.held.iter().for_each(|v| self.held.add(*v));
        }
        self.clash(at, |role| role.writes() && !on_hit(role));
        for (v, role) in &self.operands {
            if let Some(named) = self.out.named.get_mut(v.0 as usize) {
                *named = true;
            }
            // A jump writes nothing, so a value held where it lands is
            // held here too, even the one that is written otherwise.
            let jumps_there = || {
                let landing = targets.first();
                let landing = landing.and_then(|l| self.labels.get(l.0 as usize)?.as_ref());
                landing.is_some_and(|l| l.held.contains(v))
            };
            if role.writes() && !(on_hit(*role) && jumps_there()) {
                self.held.remove(*v);
            }
        }
        for (v, role) in &self.operands {
            if !role.writes() {
                self.held.add(*v);
            }
        }
        targets.clear();
        self.targets = targets;
        if let Some(doomed) = self.out.doomed.get_mut(at) {
            *doomed = self.doomed;
        }
        if !matches!(step, Step::Ins(Ins::Drop { .. })) {
            self.next.clear();
        }
        if self.held.items.len() > MAX_VALUES {
            return Err(Unfit::TooMany(Limit::Values));
        }
        Ok(())
    }

    /// Have `ins` take each value that has no count where nothing reads its register again, and
    /// share it where something does.
    fn hand_over(&mut self, ins: &mut Ins<VReg>, lists: &mut Lists<VReg>) {
        let uncounted = |v: VReg| self.kinds.get(v.0 as usize) == Some(&Some(Makes::NoCell));
        let passes = |role| matches!(role, Role::Pass { .. });
        let mut left: &[(VReg, Role)] = &self.operands;
        if left.iter().any(|(v, role)| passes(*role) && uncounted(*v)) {
            ins.hand_over(lists, &mut |v, moved| {
                // Those that come after this one.
                while let Some(((of, role), rest)) = left.split_first() {
                    left = rest;
                    if passes(*role) && *of == v {
                        break;
                    }
                }
                let again = || left.iter().any(|(of, role)| *of == v && !role.writes());
                match uncounted(v) {
                    true => !self.held.has(v) && !again(),
                    false => moved,
                }
            });
        }
        if let Some(taking) = ins.taking() {
            *ins = taking;
        }
    }

    /// Note that step `at` does nothing.
    fn leave_out(&mut self, at: usize) {
        if let Some(idle) = self.out.idle.get_mut(at) {
            *idle = true;
        }
    }

    /// What every way from `ins` on comes to.
    fn end_from(&self, ins: &Ins<VReg>, lists: &Lists<VReg>) -> End {
        if ins.gives_up_all() {
            return End::Return;
        }
        if !ins.brief() {
            return End::Other;
        }
        let mut there = None;
        ins.targets(lists, &mut |Label(l)| {
            let kept = self.labels.get(l as usize).and_then(Option::as_ref);
            there = there.max(Some(kept.map_or(End::Other, |landing| landing.end)));
        });
        let next = ins.falls_through().then_some(self.end);
        let opens = ins.opens().then_some(End::Open);
        let all = [there, next, opens].into_iter().flatten();
        all.max().unwrap_or(End::Other)
    }

    /// Note what the values that step `at` writes with a role of `which` clash with:
    /// everything held where they are written, and each other written value, whether
    /// or not they are read.
    fn clash(&mut self, at: usize, which: impl Fn(Role) -> bool) {
        let mut written: &[(VReg, Role)] = &self.operands;
        while let Some(((v, role), rest)) = written.split_first() {
            written = rest;
            if !which(*role) {
                continue;
            }
            for h in self.held.items.iter().filter(|h| *h != v) {
                let next = self.next.iter().find(|(_, of)| of == h);
                match next {
                    Some((step, dropped)) => self.out.overwritten.push(Overwritten {
                        step: *step,
                        dropped: *dropped,
                        writer: at,
                        written: *v,
                    }),
                    None => self.out.clashes.push((*v, *h)),
                }
            }
            let others = rest.iter().filter(|(w, role)| role.writes() && w != v);
            self.out.clashes.extend(others.map(|(w, _)| (*v, *w)));
        }
    }
}

/// A set of values. Asking, adding and removing take no longer for a large
/// one, and neither does going over a small one out of many values.
struct Set {
    items: Vec<VReg>,
    /// One past where each value is in `items`, or 0.
    at: Vec<u32>,
}

impl Set {
    fn new(values: usize) -> Set {
        Set {
            items: Vec::new(),
            at: vec![0; values],
        }
    }

    fn has(&self, v: VReg) -> bool {
        self.at.get(v.0 as usize).is_some_and(|at| *at != 0)
    }

    fn add(&mut self, v: VReg) {
        if let Some(at) = self.at.get_mut(v.0 as usize)
            && *at == 0
            && let Ok(end) = u32::try_from(self.items.len())
        {
            *at = end.saturating_add(1);
            self.items.push(v);
        }
    }

    fn remove(&mut self, v: VReg) {
        let Some(at) = self.at.get_mut(v.0 as usize) else {
            return;
        };
        let Some(i) = std::mem::take(at).checked_sub(1) else {
            return;
        };
        // The last item goes where this one was, unless it is this one.
        if let Some(last) = self.items.pop()
            && let Some(hole) = self.items.get_mut(i as usize)
        {
            *hole = last;
            if let Some(at) = self.at.get_mut(last.0 as usize) {
                *at = i.saturating_add(1);
            }
        }
    }

    fn clear(&mut self) {
        for v in self.items.drain(..) {
            if let Some(at) = self.at.get_mut(v.0 as usize) {
                *at = 0;
            }
        }
    }
}

#[cfg(test)]
mod tests;
