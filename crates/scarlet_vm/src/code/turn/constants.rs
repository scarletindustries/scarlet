//! Constants that a loop makes once.
//!
//! A constant that each turn of a loop puts in a register is put there in front of the loop, in a
//! register of its own that the loop keeps. That is only in a function that calls none, so no frame is
//! above the one that gets wider for it.

use super::super::alloc::room;
use super::super::ins::{Ins, Label, Reg, Role, VReg};
use super::super::moves::Body;
use super::come_to;
use crate::frame::{FIRST, MAX_VALUES};

/// The most constants of a function that are looked at, because each takes time in proportion to the
/// function's length.
const MOST: usize = 8;

/// Put the constants that each turn of `body` makes at its start, and say how many those are. It goes
/// round at each of `back`.
pub(super) fn keep(body: &mut Body, back: &[usize]) -> usize {
    if body.ins.iter().any(Ins::calls) {
        return 0;
    }
    let constants = body.ins.iter().enumerate().filter_map(|(at, ins)| {
        let Ins::Const { dst, .. } = ins else {
            return None;
        };
        Some((at, dst.0))
    });
    let constants: Vec<(usize, VReg)> = constants
        .take(MOST)
        .filter(|(at, v)| every_turn(body, *at, back) && alone(body, *at, *v))
        .collect();
    let regs = body.regs.iter().flatten().map(|Reg(r)| usize::from(*r));
    let used = regs.map(|r| r.saturating_add(1)).max().unwrap_or(0);
    let used = used.max(body.own.len());
    let kept = constants.len();
    let end = used.saturating_add(kept);
    if kept == 0 || end > MAX_VALUES {
        return 0;
    }
    for ((_, v), r) in constants.iter().zip(used..end) {
        if let Some(reg) = body.regs.get_mut(v.0 as usize) {
            *reg = u8::try_from(r).ok().map(Reg);
        }
    }
    body.own = room(end);
    let moves = |at: &usize| constants.binary_search_by_key(at, |(at, _)| *at).is_ok();
    let mut moved_to = Vec::with_capacity(body.ins.len());
    let (mut first, mut others) = (Vec::new(), Vec::new());
    for (at, ins) in body.ins.iter().enumerate() {
        moved_to.push(kept.saturating_add(others.len()));
        match moves(&at) {
            true => first.push(*ins),
            false => others.push(*ins),
        }
    }
    // Where the function starts is where it did.
    for at in body.labels.iter_mut().filter(|at| **at > 0) {
        if let Some(to) = moved_to.get(*at) {
            *at = *to;
        }
    }
    first.append(&mut others);
    body.ins = first;
    kept
}

/// Whether no way from the start of `body` to one of `back` is without instruction `at`.
fn every_turn(body: &Body, at: usize, back: &[usize]) -> bool {
    let without = come_to(body, 0, Some(at));
    back.iter().all(|i| without.get(*i) == Some(&false))
}

/// Whether `v`, which instruction `at` of `body` writes, can be in another register: nothing else writes
/// it, and as long as it is in its register nothing reads that for another value or gives it up.
fn alone(body: &Body, at: usize, v: VReg) -> bool {
    let reg = |v: VReg| body.regs.get(v.0 as usize).copied().flatten();
    let Some(r) = reg(v) else {
        return false;
    };
    let mut written = 0usize;
    for ins in &body.ins {
        ins.operands(&body.lists, &mut |w, role| {
            written = written.saturating_add(usize::from(w == v && role.writes()));
        });
    }
    // A parameter is read where the function starts again.
    let param = usize::from(r.0) < usize::from(FIRST.0).saturating_add(body.params.len());
    let mut alone = written == 1;
    let mut seen = vec![false; body.ins.len()];
    let mut todo = vec![at.saturating_add(1)];
    while let Some(at) = todo.pop().filter(|_| alone) {
        let (Some(seen), Some(ins)) = (seen.get_mut(at), body.ins.get(at)) else {
            return false;
        };
        if std::mem::replace(seen, true) {
            continue;
        }
        let (mut ends, mut ends_on_hit) = (false, false);
        ins.operands(&body.lists, &mut |w, role| {
            if reg(w) != Some(r) {
                return;
            }
            match role {
                Role::Look | Role::Share | Role::Pass { .. } | Role::Take => alone &= w == v,
                Role::Write { over: false } => ends = true,
                Role::WriteOnHit { over: false } => ends_on_hit = true,
                Role::Write { over: true } | Role::WriteOnHit { over: true } => alone = false,
                Role::End(_) | Role::Drop => alone = false,
            }
        });
        alone &= !ins.gives_up().has(r) && !matches!(ins, Ins::Enter { .. });
        if ends {
            continue;
        }
        ins.targets(
            &body.lists,
            &mut |Label(l)| match body.labels.get(l as usize) {
                Some(0) => alone &= !param,
                Some(to) => todo.push(*to),
                None => alone = false,
            },
        );
        if ins.falls_through() && !ends_on_hit {
            todo.push(at.saturating_add(1));
        }
    }
    alone
}

#[cfg(test)]
mod tests;
