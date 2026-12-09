//! Loops that end in their test.
//!
//! A loop is a jump back to its function's first instruction. What is there is most often the test
//! of whether the loop goes on, so a turn would run the jump and then the test. Here the test is put
//! in the place of the jump, with the few instructions that may be in front of it, and a turn runs
//! one instruction fewer. Where the loop goes on is most often one way of the test. That one the
//! copy jumps to, and behind it is a jump to the other, unless that comes next anyway.
//!
//! A constant that each turn makes is made in front of the loop then ([`keep`]).
//!
//! This is the last thing done to a function, because it makes jumps back that are not to the start.

use super::Unfit;
use super::add;
use super::ins::{Ins, Label, Role, VReg};
use super::moves::Body;
use super::translate::other_way;
use crate::stop::Broken;

mod constants;

/// A copy of a function's first instructions, up to its test, in the place of a jump to them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Turn {
    /// How many constants are in front of them in the function, which the loop keeps.
    pub(super) kept: usize,
    /// The first of them.
    pub(super) from: usize,
    pub(super) test: usize,
    /// The last of them: the test, or the jump behind it.
    pub(super) last: usize,
}

/// The most instructions that are copied with the test. Each is one more for each place that the
/// loop goes round from.
const IN_FRONT: usize = 3;

/// The most places that the copies of a function's test go to, all together. Each is one to check, so
/// a match of very many that goes round from each is left as it is.
const PLACES: usize = 1024;

/// Have `body` make the constants that each turn of it makes at its start, if it is a loop that [`turn`] has
/// end in its test. Says how many those are.
pub(super) fn keep(body: &mut Body) -> usize {
    let back: Vec<usize> = goes_back(body).collect();
    match turned(body, 0, back.len()) {
        Some(_) => constants::keep(body, &back),
        None => 0,
    }
}

/// Put a copy of the test that `body` starts with, behind the `kept` constants of [`keep`], in the place of
/// each jump to its start.
pub(super) fn turn(mut body: Body, kept: usize) -> Result<Body, Unfit> {
    let back: Vec<usize> = goes_back(&body).collect();
    let Some(at) = turned(&body, kept, back.len()) else {
        return Ok(body);
    };
    let test = body.ins.get(at).copied().ok_or(Broken::NoPlace)?;
    let mut to = None;
    test.targets(&body.lists, &mut |l| to = Some(l));
    let first = body.ins.get(kept..at).ok_or(Broken::NoPlace)?.to_vec();
    let next = at.saturating_add(1);
    // Where the test goes on, and the same test that goes there.
    let mut other = None;
    if let (true, Some(to)) = (test.falls_through(), to) {
        let there = add(&mut body.labels, next).map(Label)?;
        other = Some((to, there, other_way(&test, there)));
    }
    let from_next = come_to(&body, next, None);
    let jumped = to.and_then(|Label(l)| body.labels.get(l as usize).copied());
    let from_jump = jumped.map(|jumped| come_to(&body, jumped, None));
    let mut out = Vec::with_capacity(body.ins.len());
    let mut moved_to = Vec::with_capacity(body.ins.len());
    let mut jumps = back.into_iter().peekable();
    for (i, ins) in body.ins.iter().enumerate() {
        moved_to.push(out.len());
        if jumps.next_if_eq(&i).is_none() {
            out.push(*ins);
            continue;
        }
        let comes_by_jump = from_jump.as_ref().and_then(|all| all.get(i)) == Some(&true);
        let comes_by_next = from_next.get(i) == Some(&true);
        let copy = match other {
            None => Some((test, None)),
            Some((_, there, _)) if comes_by_jump || !comes_by_next => Some((test, Some(there))),
            Some((to, _, other)) => other.map(|other| (other, Some(to))),
        };
        let Some((copy, then)) = copy else {
            out.push(*ins);
            continue;
        };
        // It may go on at what comes next anyway.
        let next = i.saturating_add(1);
        let then = then.filter(|Label(l)| body.labels.get(*l as usize) != Some(&next));
        let from = out.len();
        out.extend(&first);
        let test = out.len();
        out.push(copy);
        out.extend(then.map(|to| Ins::Jump { to }));
        let last = out.len().saturating_sub(1);
        body.turned.push(Turn {
            kept,
            from,
            test,
            last,
        });
    }
    for at in &mut body.labels {
        if let Some(to) = moved_to.get(*at) {
            *at = *to;
        }
    }
    body.ins = out;
    Ok(body)
}

/// The test of `body` behind its first `kept` instructions, when that is to be in the place of each of the
/// `back` jumps to its start.
fn turned(body: &Body, kept: usize, back: usize) -> Option<usize> {
    let at = test(body, kept).filter(|_| back > 0)?;
    let mut places = 0usize;
    body.ins.get(at)?.targets(&body.lists, &mut |_| {
        places = places.saturating_add(1);
    });
    (places.saturating_mul(back) <= PLACES).then_some(at)
}

/// The jumps of `body` to its start.
fn goes_back(body: &Body) -> impl Iterator<Item = usize> {
    let all = body.ins.iter().enumerate();
    all.filter_map(|(at, ins)| {
        let Ins::Jump { to } = ins else {
            return None;
        };
        (body.labels.get(to.0 as usize) == Some(&0)).then_some(at)
    })
}

/// The test that `body` starts with behind its first `kept` instructions: the first that only says where
/// the run goes on, with no more than a few in front.
fn test(body: &Body, kept: usize) -> Option<usize> {
    let few = body.ins.iter().enumerate().skip(kept);
    for (at, ins) in few.take(IN_FRONT.saturating_add(1)) {
        if matches!(ins, Ins::Jump { .. }) || ins.calls() {
            return None;
        }
        // This one says where the run goes on and takes the array apart for it.
        if asks(body, ins) || matches!(ins, Ins::ArrayUncons { .. }) {
            return Some(at);
        }
        if !ins.falls_through() {
            return None;
        }
    }
    None
}

/// Whether `ins` may jump, and does nothing else but look at what it asks.
pub(super) fn asks(body: &Body, ins: &Ins<VReg>) -> bool {
    let (mut jumps, mut looks) = (false, true);
    ins.targets(&body.lists, &mut |_| jumps = true);
    ins.operands(&body.lists, &mut |_, role| match role {
        Role::Look | Role::End(_) => {}
        Role::Share | Role::Pass { .. } | Role::Take => looks = false,
        Role::Drop | Role::Write { .. } | Role::WriteOnHit { .. } => looks = false,
    });
    jumps && looks
}

/// Which instructions of `body` can be come to from the one at `from`, without going to its start
/// again and past the one at `but`.
pub(super) fn come_to(body: &Body, from: usize, but: Option<usize>) -> Vec<bool> {
    let mut all = vec![false; body.ins.len()];
    let mut todo = vec![from];
    while let Some(at) = todo.pop() {
        let Some(seen) = all.get_mut(at).filter(|_| Some(at) != but) else {
            continue;
        };
        if std::mem::replace(seen, true) {
            continue;
        }
        let Some(ins) = body.ins.get(at) else {
            continue;
        };
        if ins.falls_through() {
            todo.push(at.saturating_add(1));
        }
        ins.targets(&body.lists, &mut |Label(l)| {
            let to = body.labels.get(l as usize).copied();
            todo.extend(to.filter(|to| *to > 0));
        });
    }
    all
}

#[cfg(test)]
mod tests;
