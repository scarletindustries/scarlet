//! Which values go to slots.
//!
//! Every jump goes forward, so a walk from a function's end to its start knows what is held at
//! each step. Where that is more than there is room for, one that the step does not name goes to
//! a slot, and the walk goes on without it. The first walk keeps only as much as tells which steps
//! are *crowded*, and the second chooses. Each keeps no more than there is room for at a label, so
//! they take time in proportion to the function's length.
//!
//! A value in a slot costs a move each time it is named, and on a way that is never crowded that
//! is for nothing. So the first to go is the one that is named on such ways the least. Of those it
//! is the one with the fewest names for the crowded steps it is held over, and then the one that
//! was made first.

use std::cmp::Reverse;

use super::super::Unfit;
use super::super::ins::{Label, Role, VReg};
use super::super::live::Set;
use super::super::moves::labels_by_place;
use super::super::translate::{Draft, Step};
use super::{Span, every_way};
use crate::stop::Broken;

/// Whether more than `room` values are held somewhere.
pub(super) fn is_crowded(draft: &Draft, room: usize) -> Result<bool, Unfit> {
    let rank = vec![0u8; draft.values as usize];
    let mut walk = Walk::new(draft, room, &rank);
    walk.up_to(|held| held > room)?;
    Ok(walk.most.iter().any(|held| *held > room))
}

/// Whether more than `room` values are held in front of each step or behind it, or it names more.
pub(super) fn crowded(
    draft: &Draft,
    spans: &[Option<Span>],
    room: usize,
) -> Result<Vec<bool>, Unfit> {
    // Those that were made first are held the longest going back, so one more than there is room
    // for of them is there wherever more than there is room for are held.
    let made = |span: &Option<Span>| Reverse(span.map_or(0, |span| span.first));
    let rank: Vec<_> = spans.iter().map(made).collect();
    let mut walk = Walk::new(draft, room.saturating_add(1), &rank);
    walk.up_to(|_| false)?;
    Ok(walk.most.iter().map(|held| *held > room).collect())
}

/// Which values go to a slot, by number, so that no more than `room` are held in registers at
/// once but for what one step names. With no room all do, but for one that only one step names.
pub(super) fn choose(
    draft: &Draft,
    spans: &[Option<Span>],
    crowded: &[bool],
    room: usize,
) -> Result<Vec<bool>, Unfit> {
    if room == 0 {
        let apart = |span: &Span| span.first < span.last;
        return Ok(spans
            .iter()
            .map(|s| s.as_ref().is_some_and(apart))
            .collect());
    }
    let rank = ranks(draft, spans, crowded)?;
    let mut walk = Walk::new(draft, room, &rank);
    walk.chooses = true;
    walk.up_to(|_| false)?;
    Ok(walk.gone)
}

/// What says which value goes first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Rank {
    /// How many steps name it on ways that are never crowded.
    calm: u32,
    /// How many name it for each crowded step that it is held over, in parts of `1 << 20`.
    names: u64,
    /// The first that does.
    first: usize,
}

fn ranks(draft: &Draft, spans: &[Option<Span>], crowded: &[bool]) -> Result<Vec<Rank>, Unfit> {
    let calm = calm(draft, crowded)?;
    // How many steps are crowded in front of each.
    let mut before = Vec::with_capacity(crowded.len());
    let mut n = 0u64;
    for of in crowded {
        before.push(n);
        n = n.saturating_add(u64::from(*of));
    }
    let mut calm_names = vec![0u32; spans.len()];
    let mut names = vec![0u64; spans.len()];
    let mut name = |v: VReg, at: usize| {
        let v = v.0 as usize;
        if let (Some(all), Some(of)) = (names.get_mut(v), calm_names.get_mut(v)) {
            *all = all.saturating_add(1);
            *of = of.saturating_add(u32::from(calm.get(at) == Some(&true)));
        }
    };
    // A parameter goes to its slot where the function starts.
    draft.params.iter().for_each(|v| name(*v, 0));
    for (at, step) in draft.steps.iter().enumerate() {
        step.operands(&draft.lists, &mut |v, _| name(v, at));
    }
    let of = spans.iter().zip(names).zip(calm_names);
    let rank = of.map(|((span, names), calm)| {
        let Span { first, last } = span.unwrap_or(Span { first: 0, last: 0 });
        let up_to = |at: usize| before.get(at).copied().unwrap_or(0);
        let over = up_to(last).saturating_sub(up_to(first)).max(1);
        Rank {
            calm,
            names: (names << 20).checked_div(over).unwrap_or(0),
            first,
        }
    });
    Ok(rank.collect())
}

/// Whether each step is on a way that is never crowded.
fn calm(draft: &Draft, crowded: &[bool]) -> Result<Vec<bool>, Unfit> {
    let after = every_way(draft, |at, _| {
        (crowded.get(at) == Some(&true)).then_some(true)
    })?;
    // Whether every way that comes to each step from in front has been crowded.
    let mut came: Vec<Option<bool>> = vec![None; draft.steps.len()];
    let mut calm = vec![false; draft.steps.len()];
    if let Some(start) = came.first_mut() {
        *start = Some(false);
    }
    for (at, step) in draft.steps.iter().enumerate() {
        let here = came.get(at).copied().flatten().unwrap_or(false);
        let here = here || crowded.get(at) == Some(&true);
        if let Some(of) = calm.get_mut(at) {
            *of = !here && after.get(at) != Some(&true);
        }
        let mut come = |to: usize| {
            if let Some(of) = came.get_mut(to) {
                *of = Some(here && of.unwrap_or(true));
            }
        };
        if step.falls_through() {
            come(at.saturating_add(1));
        }
        step.targets(&draft.lists, &mut |Label(l)| {
            if let Some(to) = draft.labels.get(l as usize) {
                come(*to);
            }
        });
    }
    Ok(calm)
}

/// A walk from a function's end to its start, with what is held at the point it has reached.
struct Walk<'d, K> {
    draft: &'d Draft,
    /// How many are held at once but for what a step names.
    room: usize,
    /// The order that those which are too many go in, by the value's number.
    rank: &'d [K],
    held: Set,
    /// What was held at each label.
    labels: Vec<Option<Box<[VReg]>>>,
    /// Whether one that went is not held again further up, and what a step names does not go there.
    chooses: bool,
    /// Which went.
    gone: Vec<bool>,
    /// The most that a step has had in front of it or behind it, by its number.
    most: Vec<usize>,
    /// What the step names, in order.
    here: Vec<(VReg, Role)>,
    /// What is held where it jumps to.
    there: Vec<VReg>,
}

impl<'d, K: Ord + Copy> Walk<'d, K> {
    fn new(draft: &'d Draft, room: usize, rank: &'d [K]) -> Walk<'d, K> {
        Walk {
            draft,
            room,
            rank,
            held: Set::new(rank.len()),
            labels: vec![None; draft.labels.len()],
            chooses: false,
            gone: vec![false; rank.len()],
            most: vec![0; draft.steps.len()],
            here: Vec::new(),
            there: Vec::new(),
        }
    }

    /// Go back to the function's start, or to a step that has as many as `ends` says.
    fn up_to(&mut self, ends: impl Fn(usize) -> bool) -> Result<(), Unfit> {
        let mut labels = labels_by_place(&self.draft.labels).into_iter().peekable();
        for (at, step) in self.draft.steps.iter().enumerate().rev() {
            self.step(at, step)?;
            if self.most.get(at).copied().is_some_and(&ends) {
                return Ok(());
            }
            while let Some((place, Label(l))) = labels.next_if(|(place, _)| *place >= at) {
                if place == at
                    && let Some(of) = self.labels.get_mut(l as usize)
                {
                    *of = Some(self.held.items.as_slice().into());
                }
            }
        }
        Ok(())
    }

    /// Go back over `step`, which is step `at`.
    fn step(&mut self, at: usize, step: &Step) -> Result<(), Unfit> {
        let lists = &self.draft.lists;
        let mut here = std::mem::take(&mut self.here);
        here.clear();
        step.operands(lists, &mut |v, role| here.push((v, role)));
        here.sort_unstable_by_key(|(v, _)| *v);
        if !step.falls_through() {
            self.held.clear();
        }
        let mut lost = false;
        self.there.clear();
        step.targets(lists, &mut |Label(l)| match self
            .labels
            .get(l as usize)
            .and_then(Option::as_deref)
        {
            Some(held) => self.there.extend_from_slice(held),
            None => lost = true,
        });
        if lost {
            return Err(Broken::NoPlace.into());
        }
        for v in &self.there {
            if self.gone.get(v.0 as usize) == Some(&false) {
                self.held.add(*v);
            }
        }
        self.make_room(at, &here, Role::writes);
        for (v, role) in here.iter().filter(|(_, role)| role.writes()) {
            // A jump writes nothing.
            let on_hit = matches!(role, Role::WriteOnHit { .. });
            if !(on_hit && self.there.contains(v)) {
                self.held.remove(*v);
            }
        }
        for (v, _) in here.iter().filter(|(_, role)| !role.writes()) {
            if self.gone.get(v.0 as usize) == Some(&false) {
                self.held.add(*v);
            }
        }
        self.make_room(at, &here, |role| !role.writes());
        self.here = here;
        Ok(())
    }

    /// Have no more held than there is room for, beside those of `here` that `which` says are in a
    /// register too.
    fn make_room(&mut self, at: usize, here: &[(VReg, Role)], which: impl Fn(Role) -> bool) {
        let mut beside = 0usize;
        let mut last = None;
        for (v, role) in here {
            if which(*role) && !self.held.has(*v) && last != Some(*v) {
                beside = beside.saturating_add(1);
                last = Some(*v);
            }
        }
        if let Some(most) = self.most.get_mut(at) {
            *most = (*most).max(self.held.items.len().saturating_add(beside));
        }
        if !self.chooses {
            beside = 0;
        }
        while self.held.items.len().saturating_add(beside) > self.room {
            let mut least: Option<(K, VReg)> = None;
            for v in &self.held.items {
                let rank = self.rank.get(v.0 as usize).copied();
                if let Some(rank) = rank.filter(|rank| least.is_none_or(|(least, _)| *rank < least))
                    && !(self.chooses && here.binary_search_by_key(v, |(v, _)| *v).is_ok())
                {
                    least = Some((rank, *v));
                }
            }
            let Some((_, v)) = least else {
                return;
            };
            self.held.remove(v);
            if let Some(gone) = self.gone.get_mut(v.0 as usize) {
                *gone = self.chooses;
            }
        }
    }
}

#[cfg(test)]
mod tests;
