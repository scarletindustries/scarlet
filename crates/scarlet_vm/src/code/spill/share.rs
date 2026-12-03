//! One run of `Drop`s for what many ways give up.
//!
//! Where a test deep in a pattern fails, everything that was bound so far is given up, so with
//! hundreds of tests the `Drop`s are as many as the square of that. In a function without slots
//! they become a `DropWide` each, and here each would be moves too. But what one test gives up the
//! next does as well, and then one thing more. So with the last made given up first each can jump
//! to where another one's `Drop`s go on.

use std::cmp::Reverse;
use std::collections::HashMap;

use super::super::Unfit;
use super::super::add;
use super::super::ins::{Ins, Label, VReg};
use super::super::translate::{Draft, Step};
use super::every_way;
use crate::stop::Broken;

/// Put each run of `Drop`s in an order in which other runs end too. Where a return comes soon
/// behind it, that is the order that a return gives up registers in, from the highest down, and
/// those are mostly of what was made last. [`live`] leaves such `Drop`s to the return, and what is
/// in slots ends in the same order this way. Anywhere else what may close a handle stays as it
/// is, and what closes nothing comes behind that.
///
/// [`live`]: super::super::live
pub(super) fn last_made_first(draft: &mut Draft) -> Result<(), Unfit> {
    let soon = every_way(draft, |_, step| match step {
        Step::Ins(ins) if ins.leaves_frame() => Some(true),
        Step::Ins(Ins::Drop { .. }) | Step::End(_) => None,
        Step::Ins(ins) if ins.brief() => None,
        Step::Ins(_) | Step::TailCall { .. } => Some(false),
    })?;
    let mut landings = vec![false; draft.steps.len()];
    for at in &draft.labels {
        if let Some(landing) = landings.get_mut(*at) {
            *landing = true;
        }
    }
    let closes_nothing = &draft.closes_nothing;
    // What closes nothing is behind what may, the last made first.
    let order = |step: &Step| {
        let v = ended(step).filter(|v| closes_nothing.get(v.0 as usize) == Some(&true));
        v.map(Reverse)
    };
    let mut first = 0usize;
    for at in 0..draft.steps.len() {
        if landings.get(at) == Some(&true) {
            first = at;
        }
        if draft.steps.get(at).and_then(ended).is_none() {
            if let Some(run) = draft.steps.get_mut(first..at) {
                match soon.get(at) == Some(&true) {
                    true => run.reverse(),
                    false => run.sort_by_key(order),
                }
            }
            first = at.saturating_add(1);
        }
    }
    Ok(())
}

/// The value that `step` says ends, when it does nothing else.
fn ended(step: &Step) -> Option<VReg> {
    match step {
        Step::Ins(Ins::Drop { reg }) => Some(reg.0),
        Step::End(v) => Some(*v),
        Step::Ins(_) | Step::TailCall { .. } => None,
    }
}

/// Have each run of `Drop`s go on at another's where the rest of both is the same.
pub(super) fn share(draft: &mut Draft) -> Result<(), Unfit> {
    let place = |labels: &[usize], Label(l): Label| labels.get(l as usize).copied();
    // For each step one that does the same and goes on the same, the last of them.
    let mut does: Vec<usize> = (0..draft.steps.len()).collect();
    // The `Drop` of each value, by its number, in front of where it goes on.
    let mut drops: HashMap<(u32, usize), usize> = HashMap::new();
    let mut shared = false;
    for (at, step) in draft.steps.iter().enumerate().rev() {
        let goes_on = |at: usize| does.get(at).copied();
        let same = match (step, ended(step)) {
            (Step::Ins(Ins::Jump { to }), _) => {
                let to = place(&draft.labels, *to).and_then(goes_on);
                to.filter(|to| *to > at).ok_or(Broken::NoPlace)?
            }
            (_, Some(v)) => match goes_on(at.saturating_add(1)) {
                Some(next) => *drops.entry((v.0, next)).or_insert(at),
                None => at,
            },
            (Step::Ins(_) | Step::End(_) | Step::TailCall { .. }, None) => at,
        };
        shared |= same != at && ended(step).is_some();
        if let Some(of) = does.get_mut(at) {
            *of = same;
        }
    }
    if !shared {
        return Ok(());
    }
    // Each step that another does goes, and what came to it goes to that. A jump goes with the
    // others, because every run of them ends in one, and what comes to a jump may go past it.
    let went = |at: usize| does.get(at) != Some(&at);
    for at in &mut draft.labels {
        if went(*at) {
            *at = does.get(*at).copied().ok_or(Broken::NoPlace)?;
        }
    }
    let mut steps: Vec<Step> = Vec::with_capacity(draft.steps.len());
    let mut moved_to = Vec::with_capacity(draft.steps.len());
    for (at, step) in std::mem::take(&mut draft.steps).into_iter().enumerate() {
        moved_to.push(steps.len());
        if !went(at) {
            steps.push(step);
        } else if steps.last().is_none_or(Step::falls_through) {
            let same = does.get(at).copied().ok_or(Broken::NoPlace)?;
            let to = add(&mut draft.labels, same).map(Label)?;
            steps.push(Step::Ins(Ins::Jump { to }));
        }
    }
    for at in &mut draft.labels {
        *at = moved_to.get(*at).copied().ok_or(Broken::NoPlace)?;
    }
    draft.steps = steps;
    Ok(())
}

#[cfg(test)]
mod tests;
