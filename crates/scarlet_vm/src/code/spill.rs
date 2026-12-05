//! Slots for a function that has more values at once than a frame has registers.
//!
//! A value that goes to a slot is there from where it is made to where it ends. Around each
//! instruction that names it, it is in a register: in front of one that reads it an `Unspill`
//! puts it there, and behind one that writes it a `Spill` takes it from there. Each of those
//! times it is another value to the passes behind this one. So such a value needs a register
//! only next to what it is for, and those are few.
//!
//! An instruction that gives a value away gets it with its reference. One that only looks at it
//! gets it lent, and the slot goes on holding it. Where a value is given away on one way on from
//! an instruction and not on the other, it goes back to its slot on that.
//!
//! [`choose`] says which values go to slots, and [`share`] has the function give values up in few
//! places.

use std::cell::Cell;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::Unfit;
use super::add;
use super::ins::{
    Assign, Callee, Dst, Ins, Label, Leaves, Lists, Makes, OwnBack, OwnEntry, OwnRoom, Place,
    Places, RetGives, Role, Slot, SplitWide, Table, TailGives, Taken, Unplaced, VReg,
};
use super::moves::labels_by_place;
use super::translate::{Draft, Step};
use crate::stop::{Broken, Limit};
use choose::{choose, crowded, is_crowded};

mod choose;
mod share;

/// `draft` with values in slots, so that it holds no more than `room` in registers at once, but
/// for an instruction that names more.
pub(super) fn spill(mut draft: Draft, room: usize) -> Result<Draft, Unfit> {
    if room > 0 && !is_crowded(&draft, room)? {
        return Ok(draft);
    }
    share::last_made_first(&mut draft)?;
    share::share(&mut draft)?;
    let spans = spans(&draft);
    let crowded = crowded(&draft, &spans, room)?;
    let spilled = choose(&draft, &spans, &crowded, room)?;
    let (slots, used) = place(&spans, &spilled, &doomed(&draft)?)?;
    match used {
        0 => Ok(draft),
        _ => Rewrite::new(draft, slots, used).all(),
    }
}

/// What is so of each step, by what `says` of it, or else of every way on from it.
fn every_way(
    draft: &Draft,
    says: impl Fn(usize, &Step) -> Option<bool>,
) -> Result<Vec<bool>, Unfit> {
    let mut all = vec![false; draft.steps.len()];
    let mut next = false;
    for (at, step) in draft.steps.iter().enumerate().rev() {
        let mut every = step.falls_through().then_some(next);
        let mut lost = false;
        step.targets(&draft.lists, &mut |Label(l)| {
            let to = draft.labels.get(l as usize).and_then(|to| all.get(*to));
            every = to.map(|to| *to && every.unwrap_or(true));
            lost |= to.is_none();
        });
        if lost {
            return Err(Broken::NoPlace.into());
        }
        next = says(at, step).or(every).unwrap_or(false);
        if let Some(of) = all.get_mut(at) {
            *of = next;
        }
    }
    Ok(all)
}

/// The first step that names a value, and the last.
#[derive(Clone, Copy)]
struct Span {
    first: usize,
    last: usize,
}

/// The span of each value that the steps name, by its number.
fn spans(draft: &Draft) -> Vec<Option<Span>> {
    let mut spans: Vec<Option<Span>> = vec![None; draft.values as usize];
    for (at, step) in draft.steps.iter().enumerate() {
        step.operands(&draft.lists, &mut |v, _| {
            if let Some(span) = spans.get_mut(v.0 as usize) {
                let first = span.map_or(at, |span| span.first);
                *span = Some(Span { first, last: at });
            }
        });
    }
    for v in &draft.params {
        if let Some(Some(span)) = spans.get_mut(v.0 as usize) {
            span.first = 0;
        }
    }
    spans
}

/// Whether every way on from each step stops the run.
fn doomed(draft: &Draft) -> Result<Vec<bool>, Unfit> {
    every_way(draft, |_, step| step.stops().then_some(true))
}

/// The slot of each value in `spilled`, and how many slots that takes. Two values have one slot
/// when the first is behind its last step where the other is made. On a way that stops nothing is
/// given up, so what is made there has a slot that no other has.
fn place(
    spans: &[Option<Span>],
    spilled: &[bool],
    doomed: &[bool],
) -> Result<(Vec<Option<Slot>>, usize), Unfit> {
    let mut slots = vec![None; spans.len()];
    let mut all: Vec<(Span, usize)> = Vec::new();
    for (v, (span, spilled)) in spans.iter().zip(spilled).enumerate() {
        if let (Some(span), true) = (span, spilled) {
            all.push((*span, v));
        }
    }
    all.sort_unstable_by_key(|(span, _)| span.first);
    let mut used = 0usize;
    let mut busy: BinaryHeap<Reverse<(usize, Slot)>> = BinaryHeap::new();
    let mut free: Vec<Slot> = Vec::new();
    for (span, v) in all {
        while let Some(Reverse((last, slot))) = busy.pop() {
            if last >= span.first {
                busy.push(Reverse((last, slot)));
                break;
            }
            free.push(slot);
        }
        let stops = doomed.get(span.first) == Some(&true);
        let slot = match free.pop() {
            Some(slot) if !stops => slot,
            kept => {
                free.extend(kept);
                let slot = u16::try_from(used).map_err(|_| Unfit::TooMany(Limit::Values))?;
                used = used.saturating_add(1);
                Slot(slot)
            }
        };
        busy.push(Reverse((span.last, slot)));
        if let Some(of) = slots.get_mut(v) {
            *of = Some(slot);
        }
    }
    Ok((slots, used))
}

/// A value that is in a slot, where one step names it.
#[derive(Clone, Copy)]
struct Named {
    v: VReg,
    slot: Slot,
    /// What it is in its register.
    here: VReg,
    reads: bool,
    writes: bool,
    /// Whether it is given away where the run goes on at the next step.
    gone_next: bool,
    /// The same where it jumps.
    gone_jumping: bool,
    /// Whether the frame has a reference to it that is given up somewhere.
    counted: bool,
}

impl Named {
    /// Whether the register gets its reference.
    fn taken(&self) -> bool {
        self.counted && (self.gone_next || self.gone_jumping)
    }

    /// Whether it goes to its slot behind the step.
    fn spills_next(&self) -> bool {
        self.writes || self.taken() && !self.gone_next
    }

    fn spills_jumping(&self) -> bool {
        self.taken() && !self.gone_jumping
    }
}

/// A way to a label that goes past some spills first.
struct Detour {
    from: Label,
    spills: Vec<(VReg, Slot)>,
}

struct Rewrite {
    draft: Draft,
    slots: Vec<Option<Slot>>,
    /// The steps so far.
    steps: Vec<Step>,
    /// Where each label is, those of the detours behind the draft's own.
    labels: Vec<usize>,
    /// The detours to each of the draft's labels.
    detours: Vec<Vec<Detour>>,
}

impl Rewrite {
    fn new(mut draft: Draft, slots: Vec<Option<Slot>>, used: usize) -> Rewrite {
        draft.slots = used;
        draft.words.retain(|(l, v)| {
            let slot = slots.get(v.0 as usize).copied().flatten();
            draft.slot_words.extend(slot.map(|_| *l));
            slot.is_none()
        });
        Rewrite {
            steps: Vec::with_capacity(draft.steps.len()),
            labels: vec![0; draft.labels.len()],
            detours: draft.labels.iter().map(|_| Vec::new()).collect(),
            draft,
            slots,
        }
    }

    fn all(mut self) -> Result<Draft, Unfit> {
        for v in self.draft.params.clone() {
            if let Some(slot) = self.slot(v) {
                self.put(v, slot);
            }
        }
        let steps = std::mem::take(&mut self.draft.steps);
        let mut labels = labels_by_place(&self.draft.labels);
        for (at, step) in steps.into_iter().enumerate() {
            let mut here = Vec::new();
            while let Some((_, label)) = labels.pop_if(|(place, _)| *place <= at) {
                here.push(label);
            }
            self.arrive(&here);
            self.step(step)?;
        }
        self.draft.steps = self.steps;
        self.draft.labels = self.labels;
        Ok(self.draft)
    }

    fn slot(&self, v: VReg) -> Option<Slot> {
        self.slots.get(v.0 as usize).copied().flatten()
    }

    /// Spill `v`, which is in a register.
    fn put(&mut self, v: VReg, to: Slot) {
        let (own, src) = (OwnRoom::ALL, Taken(v));
        self.steps.push(Step::Ins(Ins::Spill { own, to, src }));
    }

    /// Come to where `labels` stand. The detours to them are in front.
    fn arrive(&mut self, labels: &[Label]) {
        for label in labels {
            let of = self.detours.get_mut(label.0 as usize);
            for detour in of.map(std::mem::take).unwrap_or_default() {
                if self.steps.last().is_some_and(Step::falls_through) {
                    let to = *label;
                    self.steps.push(Step::Ins(Ins::Jump { to }));
                }
                self.stand(detour.from);
                for (v, slot) in detour.spills {
                    self.put(v, slot);
                }
                let to = *label;
                self.steps.push(Step::Ins(Ins::Jump { to }));
            }
        }
        labels.iter().for_each(|label| self.stand(*label));
    }

    fn stand(&mut self, label: Label) {
        if let Some(at) = self.labels.get_mut(label.0 as usize) {
            *at = self.steps.len();
        }
    }

    /// Those that `step` names.
    fn named(&mut self, step: &Step) -> Result<Vec<Named>, Unfit> {
        let mut named: Vec<Named> = Vec::new();
        let (slots, kinds) = (&self.slots, &self.draft.kinds);
        step.operands(&self.draft.lists, &mut |v, role| {
            let Some(slot) = slots.get(v.0 as usize).copied().flatten() else {
                return;
            };
            let at = named.binary_search_by_key(&v, |n| n.v);
            let at = at.unwrap_or_else(|at| {
                let counted = match kinds.get(v.0 as usize).copied().flatten() {
                    Some(Makes::NoCell | Makes::Lent) => false,
                    Some(Makes::Int | Makes::Any) | None => true,
                };
                let one = Named {
                    v,
                    slot,
                    here: v,
                    reads: false,
                    writes: false,
                    gone_next: false,
                    gone_jumping: false,
                    counted,
                };
                named.insert(at, one);
                at
            });
            if let Some(n) = named.get_mut(at) {
                n.reads |= !role.writes();
                n.writes |= role.writes();
                n.gone_next |= role.gives_away();
                // Nothing else is given away by a jump.
                n.gone_jumping |= matches!(role, Role::End(on) if on.jumping());
            }
        });
        for n in &mut named {
            n.here = self.brief(n)?;
        }
        Ok(named)
    }

    /// A value of its own for `n` at one step.
    fn brief(&mut self, n: &Named) -> Result<VReg, Unfit> {
        let here = VReg(self.draft.values);
        let next = here.0.checked_add(1);
        self.draft.values = next.ok_or(Unfit::TooMany(Limit::Values))?;
        let of = n.v.0 as usize;
        let kind = self.draft.kinds.get(of).copied().flatten();
        let lent = n.counted && !n.taken() && !n.writes;
        self.draft.kinds.push(match lent {
            true => Some(Makes::Lent),
            false => kind,
        });
        let closes_nothing = self.draft.closes_nothing.get(of) == Some(&true);
        self.draft.closes_nothing.push(closes_nothing);
        Ok(here)
    }

    fn step(&mut self, step: Step) -> Result<(), Unfit> {
        let named = self.named(&step)?;
        if named.is_empty() {
            self.steps.push(step);
            return Ok(());
        }
        for n in named.iter().filter(|n| n.reads) {
            let leaves = match n.taken() {
                true => Leaves::Nothing,
                false => Leaves::Value,
            };
            let (dst, own, from) = (Dst(n.here), OwnRoom::ALL, n.slot);
            self.steps.push(Step::Ins(Ins::Unspill {
                dst,
                own,
                from,
                leaves,
            }));
        }
        let detour = self.detour(&step, &named)?;
        let renamed = self.renamed(step, &named, detour)?;
        self.steps.push(renamed);
        for n in named.iter().filter(|n| n.spills_next()) {
            self.put(n.here, n.slot);
        }
        Ok(())
    }

    /// Where `step` jumps to, and where it goes instead when there is something to spill on the
    /// way.
    fn detour(&mut self, step: &Step, named: &[Named]) -> Result<Option<(Label, Label)>, Unfit> {
        let spills = named.iter().filter(|n| n.spills_jumping());
        let spills: Vec<(VReg, Slot)> = spills.map(|n| (n.here, n.slot)).collect();
        let mut to = Vec::new();
        step.targets(&self.draft.lists, &mut |l| to.push(l));
        let label = match to.as_slice() {
            _ if spills.is_empty() => return Ok(None),
            [] => return Ok(None),
            [label] => *label,
            // What goes to many places gives nothing away.
            [_, _, ..] => return Err(Broken::NoPlace.into()),
        };
        let from = add(&mut self.labels, 0).map(Label)?;
        let of = self
            .detours
            .get_mut(label.0 as usize)
            .ok_or(Broken::NoPlace)?;
        of.push(Detour { from, spills });
        Ok(Some((label, from)))
    }

    /// `step` with each of `named` by what it is there, and its jump by the `detour`.
    fn renamed(
        &mut self,
        step: Step,
        named: &[Named],
        detour: Option<(Label, Label)>,
    ) -> Result<Step, Unfit> {
        let names = Names {
            named,
            detour,
            lists: Cell::new([None; 2]),
        };
        let lost = |_| Unfit::Broken(Broken::NoPlace);
        Ok(match step {
            Step::Ins(ins) => {
                let ins = ins.place(&names).map_err(lost)?;
                for list in names.lists.take().into_iter().flatten() {
                    names.rename(list, &mut self.draft.lists).map_err(lost)?;
                }
                Step::Ins(ins)
            }
            Step::End(v) => Step::End(names.of(v)),
            Step::TailCall { to, args } => {
                let args = args.iter().map(|v| names.of(*v)).collect();
                Step::TailCall { to, args }
            }
        })
    }
}

/// A list that an instruction has operands in. Nothing else has it.
#[derive(Clone, Copy)]
enum Listed {
    Regs(u32),
    Args(u32),
    Calls(u32),
    Dsts(u32),
    Sets(u32),
    Splits(u32),
}

/// What the values of one instruction are called.
struct Names<'n> {
    named: &'n [Named],
    /// Where it goes instead of to the first.
    detour: Option<(Label, Label)>,
    /// The lists that it names. A call that gives back parts has two.
    lists: Cell<[Option<Listed>; 2]>,
}

impl Names<'_> {
    fn of(&self, v: VReg) -> VReg {
        let at = self.named.binary_search_by_key(&v, |n| n.v);
        let n = at.ok().and_then(|at| self.named.get(at));
        n.map_or(v, |n| n.here)
    }

    fn lists(&self, i: u32, list: Listed) -> Result<u32, Unplaced> {
        let mut all = self.lists.get();
        let free = all.iter_mut().find(|of| of.is_none());
        *free.ok_or(Unplaced::NoPlace)? = Some(list);
        self.lists.set(all);
        Ok(i)
    }

    /// Rename what is in `list`.
    fn rename(&self, list: Listed, lists: &mut Lists<VReg>) -> Result<(), Unplaced> {
        fn each<P: Place<VReg, Placed = P> + Copy>(
            names: &Names<'_>,
            all: &mut [Box<[P]>],
            i: u32,
        ) -> Result<(), Unplaced> {
            let list = all.get_mut(i as usize).ok_or(Unplaced::NoPlace)?;
            for of in list {
                *of = of.place(names)?;
            }
            Ok(())
        }
        match list {
            Listed::Regs(i) => {
                let list = lists.regs.get_mut(i as usize).ok_or(Unplaced::NoPlace)?;
                list.iter_mut().for_each(|v| *v = self.of(*v));
                Ok(())
            }
            Listed::Args(i) => each(self, &mut lists.args, i),
            Listed::Calls(i) => each(self, &mut lists.calls, i),
            Listed::Dsts(i) => each(self, &mut lists.dsts, i),
            Listed::Sets(i) => {
                let list = lists.sets.get_mut(i as usize).ok_or(Unplaced::NoPlace)?;
                for Assign { value, .. } in list {
                    value.reg = self.of(value.reg);
                }
                Ok(())
            }
            Listed::Splits(i) => {
                let split = lists.splits.get_mut(i as usize);
                let SplitWide { elements, .. } = split.ok_or(Unplaced::NoPlace)?;
                for of in elements {
                    *of = of.place(self)?;
                }
                Ok(())
            }
        }
    }
}

impl Places<VReg> for Names<'_> {
    fn reg(&self, v: VReg) -> Result<VReg, Unplaced> {
        Ok(self.of(v))
    }

    fn label(&self, l: Label) -> Result<Label, Unplaced> {
        Ok(match self.detour {
            Some((to, instead)) if to == l => instead,
            Some(_) | None => l,
        })
    }

    fn entry(&self, f: Callee) -> Result<Callee, Unplaced> {
        Ok(f)
    }

    fn own_entry(&self) -> OwnEntry {
        OwnEntry
    }

    fn own(&self, of: OwnRoom) -> OwnRoom {
        of
    }

    fn back(&self, dst: VReg, of: OwnRoom) -> OwnBack {
        OwnBack(dst, of)
    }

    fn ret(&self, gives: RetGives) -> RetGives {
        gives
    }

    fn gone(&self, gives: TailGives) -> Result<TailGives, Unplaced> {
        Ok(gives)
    }

    fn reg_list(&self, i: u32) -> Result<u32, Unplaced> {
        self.lists(i, Listed::Regs(i))
    }

    fn arg_list(&self, i: u32) -> Result<u32, Unplaced> {
        self.lists(i, Listed::Args(i))
    }

    fn call_list(&self, i: u32) -> Result<u32, Unplaced> {
        self.lists(i, Listed::Calls(i))
    }

    fn dst_list(&self, i: u32) -> Result<u32, Unplaced> {
        self.lists(i, Listed::Dsts(i))
    }

    fn set_list(&self, i: u32) -> Result<u32, Unplaced> {
        self.lists(i, Listed::Sets(i))
    }

    fn table(&self, table: Table) -> Result<Table, Unplaced> {
        Ok(table)
    }

    fn place_list(&self, i: u32) -> Result<u32, Unplaced> {
        Ok(i)
    }

    fn split_list(&self, i: u32) -> Result<u32, Unplaced> {
        self.lists(i, Listed::Splits(i))
    }
}

#[cfg(test)]
mod tests;
