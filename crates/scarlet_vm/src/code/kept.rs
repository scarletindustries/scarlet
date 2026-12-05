//! How much of its frame each call keeps.
//!
//! A callee's frame starts behind the highest register that the caller still needs, and not
//! behind all that the caller ever uses. So a level of a recursion takes as much of the stack as
//! it holds across the call, whatever the function does elsewhere.

use scarlet_ir::core_ir::{FuncIdx, MAX_PARAMS};

use super::alloc::param;
use super::ins::{Ins, Role, VReg};
use super::moves::Body;
use super::regset::RegSet;
use super::{Reg, Room};
use crate::frame::{FIRST, WINDOW};

/// Say of each call in `body` how many registers it keeps. Every jump in it goes forward but for
/// those to the first instruction, so one walk from the end is enough.
///
/// `takes` says how many arguments a function takes.
pub(super) fn shorten(body: &mut Body, takes: &dyn Fn(FuncIdx) -> Option<usize>) {
    // A slot has its place behind the whole window.
    if body.own.len() > WINDOW || !body.ins.iter().any(|ins| ins.calls()) {
        return;
    }
    let start = params(body.params.len());
    let mut labels: Vec<(usize, usize)> = body.labels.iter().copied().zip(0..).collect();
    labels.sort_unstable();
    // What is needed at each label that has been passed.
    let mut at: Vec<Option<RegSet>> = vec![None; labels.len()];
    let mut needed = RegSet::default();
    for (i, ins) in body.ins.iter_mut().enumerate().rev() {
        if !ins.falls_through() {
            needed = ins.gives_up();
        }
        if let Ins::Bad { .. } = ins {
            // The run stops with all that the frame holds.
            needed = RegSet::first(body.own.len());
        }
        if let Ins::Enter { to } = ins {
            needed = params(takes(to.0).unwrap_or(MAX_PARAMS));
        }
        let calls = ins.calls();
        let [mut read, mut lent, mut written] = [RegSet::default(); 3];
        ins.operands(&body.lists, &mut |VReg(v), role| {
            let Some(r) = body.regs.get(v as usize).copied().flatten() else {
                return;
            };
            match role {
                Role::Write { over: false } => written.add(r),
                Role::WriteOnHit { over: false } => needed.remove(r),
                // What is lent has to be there until the callee is done.
                Role::Look if calls => lent.add(r),
                Role::Write { over: true }
                | Role::WriteOnHit { over: true }
                | Role::Look
                | Role::End(_)
                | Role::Share
                | Role::Pass { .. }
                | Role::Take
                | Role::Drop => read.add(r),
            }
        });
        ins.targets(&body.lists, &mut |l| {
            let there = at.get(l.0 as usize).copied().flatten();
            needed.add_all(&there.unwrap_or(start));
        });
        needed.remove_all(&written);
        needed.add_all(&lent);
        if calls {
            ins.keep(up_to(needed));
        }
        needed.add_all(&read);
        while let Some((place, l)) = labels.pop_if(|(place, _)| *place >= i) {
            if let Some(there) = at.get_mut(l).filter(|_| place == i) {
                *there = Some(needed);
            }
        }
    }
}

/// The registers of the first `n` parameters.
fn params(n: usize) -> RegSet {
    let mut regs = RegSet::default();
    (0..n).filter_map(param).for_each(|r| regs.add(r));
    regs
}

/// Room for `needed`, and for the link and the closure.
fn up_to(mut needed: RegSet) -> Room {
    let last = needed.take_highest().unwrap_or(Reg(0)).0;
    Room(u16::from(last).saturating_add(1).max(u16::from(FIRST.0)))
}

#[cfg(test)]
mod tests;
