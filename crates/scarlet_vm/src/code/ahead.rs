//! What a jump goes to, in the place of the jump.
//!
//! Where two ways come together, one of them jumps over the other. Here the first instructions that
//! the jump goes to are put in its place, up to the first that says where the run goes on. A run that
//! comes that way runs a jump fewer. Behind a test is a jump to what comes behind the test, so a
//! run that goes on from it has as many as it had. That is why nothing is copied up to what looks for
//! something and goes on when it finds it.
//!
//! An Int that is made straight in front of the jump, and that the copy adds or takes away, is in the
//! copy's instruction then, and nothing makes it ([`Copy::hold`]).
//!
//! Nothing is copied that gives up what a register holds. On one way there it may hold no cell, and in
//! a copy for that way the check of the instructions finds nothing to give up ([`super::verify`]).
//!
//! This is behind [`super::layout`], which takes jumps away, and in front of [`super::turn`], which has
//! a place for each jump back. But the constants that a loop makes once are found in front of it, because
//! of those in a copy there are two.

use std::collections::BTreeSet;

use super::Unfit;
use super::add;
use super::ins::{Ins, IntSrc, Label, Reg, Role, VReg};
use super::moves::Body;
use super::translate::int_step;
use super::turn::{asks, come_to};
use crate::ops::Arith;
use crate::stop::Broken;
use crate::value::SmallInt;

/// The most instructions that are copied in front of the one that says where the run goes on. So a
/// function has at most four more for each jump, with the jump that may be behind it.
const MOST: usize = 3;

/// The most places that the copies of a function go to, all together. Each is one to check.
const PLACES: usize = 1024;

/// The most instructions behind a copy that are looked at to see whether a constant is needed.
const BEHIND: usize = 64;

/// Instructions that are put in the place of a jump to them.
struct Ahead {
    jump: usize,
    from: usize,
    /// Behind the last of them.
    end: usize,
    /// Whether the last of them may go on there.
    goes_on: bool,
}

/// Put what each jump of `body` goes to in its place, where that is to be done.
pub(super) fn copy(mut body: Body) -> Result<Body, Unfit> {
    let mut left = PLACES;
    let jumps = 0..body.ins.len();
    let copies: Vec<Ahead> = jumps.filter_map(|at| ahead(&body, at, &mut left)).collect();
    if copies.is_empty() {
        return Ok(body);
    }
    let all = std::mem::take(&mut body.ins);
    let mut place = vec![false; all.len()];
    for at in &body.labels {
        if let Some(place) = place.get_mut(*at) {
            *place = true;
        }
    }
    // What is in front of the first that is copied may still go on to it.
    let reached = |ahead: &Ahead| {
        let front = ahead.from.checked_sub(1).and_then(|at| all.get(at));
        front.is_some_and(Ins::falls_through)
    };
    let all_reached = copies.iter().all(reached);
    let mut copies = copies.into_iter().peekable();
    let mut out: Vec<Ins<VReg>> = Vec::with_capacity(all.len());
    let mut moved_to = Vec::with_capacity(all.len());
    for (at, ins) in all.iter().enumerate() {
        moved_to.push(out.len());
        let Some(ahead) = copies.next_if(|ahead| ahead.jump == at) else {
            out.push(*ins);
            continue;
        };
        let copied = all.get(ahead.from..ahead.end).ok_or(Broken::NoPlace)?;
        let goes_on = match ahead.goes_on {
            true => Some(add(&mut body.labels, ahead.end).map(Label)?),
            false => None,
        };
        // Nothing comes to the copy but past these, and to none of them but the first.
        let consts = all.get(..at).unwrap_or_default().iter().rev();
        let consts = consts.zip((0..=at).rev()).take_while(|(ins, behind)| {
            matches!(ins, Ins::Const { .. }) && place.get(*behind) == Some(&false)
        });
        let consts = consts.count();
        let first = out.len().saturating_sub(consts);
        let ins = out.drain(first..).chain(copied.iter().copied());
        let ins = ins.chain(goes_on.map(|to| Ins::Jump { to }));
        let mut copy = Copy {
            ins: ins.map(Some).collect(),
            body: &body,
            all: &all,
            consts,
        };
        copy.hold();
        out.extend(copy.ins.into_iter().flatten());
    }
    body.ins = out;
    for at in &mut body.labels {
        if let Some(to) = moved_to.get(*at) {
            *at = *to;
        }
    }
    Ok(match all_reached {
        true => body,
        false => without_unreached(body),
    })
}

/// What is put in the place of instruction `at` of `body`, when that is a jump to what can be copied.
fn ahead(body: &Body, at: usize, left: &mut usize) -> Option<Ahead> {
    let Ins::Jump { to } = body.ins.get(at)? else {
        return None;
    };
    let from = body.labels.get(to.0 as usize).copied()?;
    let here = body.ins.get(from..).filter(|_| from > at)?;
    // A jump by itself is what is there already.
    if matches!(here.first(), Some(Ins::Jump { .. })) {
        return None;
    }
    for (ins, end) in here
        .iter()
        .zip(from.saturating_add(1)..)
        .take(MOST.saturating_add(1))
    {
        if !can_be_copied(body, ins) {
            return None;
        }
        let mut places = 0usize;
        ins.targets(&body.lists, &mut |_| places = places.saturating_add(1));
        let goes_on = ins.falls_through();
        // What looks for something goes on when it finds it, as it nearly always does.
        if goes_on && places > 0 && !asks(body, ins) {
            return None;
        }
        if !goes_on || places > 0 {
            *left = left.checked_sub(places)?;
            let jump = at;
            return Some(Ahead {
                jump,
                from,
                end,
                goes_on,
            });
        }
    }
    None
}

/// Whether `ins` may be somewhere else too. One that calls is dear next to a jump.
fn can_be_copied(body: &Body, ins: &Ins<VReg>) -> bool {
    let mut can = !ins.calls() && ins.gives_up().len() == 0;
    can &= !matches!(ins, Ins::Spill { .. } | Ins::Unspill { .. });
    ins.operands(&body.lists, &mut |_, role| match role {
        Role::Write { over } | Role::WriteOnHit { over } => can &= !over,
        Role::Drop => can = false,
        Role::Look | Role::End(_) | Role::Share | Role::Pass { .. } | Role::Take => {}
    });
    can
}

/// Instructions that are put in the place of a jump.
struct Copy<'b> {
    body: &'b Body,
    /// What the instructions of `body` are without any copy.
    all: &'b [Ins<VReg>],
    /// What stood in front of the jump and is constants, and then the copy. One that is not needed is none.
    ins: Vec<Option<Ins<VReg>>>,
    /// How many of them are constants.
    consts: usize,
}

impl Copy<'_> {
    fn reg(&self, v: VReg) -> Option<Reg> {
        self.body.regs.get(v.0 as usize).copied().flatten()
    }

    /// Have each addition and each subtraction in the copy hold the constant that it reads, and leave
    /// the constant out when that was all that read it.
    fn hold(&mut self) {
        for at in self.consts..self.ins.len() {
            let Some(Some(ins)) = self.ins.get(at).copied() else {
                continue;
            };
            let mut held = None;
            if let Ins::IntAdd { dst, a, b } = ins {
                let one = |of: IntSrc<VReg>, other| {
                    let (i, k) = self.constant(of.reg, at)?;
                    Some((i, of, dst, int_step(Arith::Add, dst, other, k)?))
                };
                held = one(b, a).or_else(|| one(a, b));
            } else if let Ins::IntSub { dst, a, b } = ins {
                held = self.constant(b.reg, at).and_then(|(i, k)| {
                    let step = int_step(Arith::Sub, dst, a, k)?;
                    Some((i, b, dst, step))
                });
            }
            let Some((i, of, dst, step)) = held else {
                continue;
            };
            let over = self.reg(dst.0) == self.reg(of.reg)
                || of.ends.is_some() && self.is_written_next(of.reg, at.saturating_add(1));
            if let Some(ins) = self.ins.get_mut(at) {
                *ins = Some(step);
            }
            if over
                && !self.is_read(of.reg, i.saturating_add(1), at)
                && let Some(constant) = self.ins.get_mut(i)
            {
                *constant = None;
            }
        }
    }

    /// The constant that the register of `v` holds in front of instruction `at`, and which makes it.
    fn constant(&self, v: VReg, at: usize) -> Option<(usize, SmallInt)> {
        let reg = self.reg(v)?;
        let written = |ins: &Ins<VReg>| {
            let mut written = false;
            ins.operands(&self.body.lists, &mut |v, role| {
                written |= role.writes() && self.reg(v) == Some(reg);
            });
            written
        };
        let mut front = self.ins.get(..at)?.iter().enumerate().rev();
        let (i, ins) = front.find_map(|(i, ins)| Some((i, ins.filter(written)?)))?;
        let Ins::Const { value, .. } = ins else {
            return None;
        };
        Some((i, SmallInt::new(value.small_int()?)?))
    }

    /// Whether one of the instructions `from` up to and with `to` reads the register of `v`.
    fn is_read(&self, v: VReg, from: usize, to: usize) -> bool {
        let mut read = false;
        let some = self.ins.get(from..=to).unwrap_or_default();
        for ins in some.iter().flatten() {
            ins.operands(&self.body.lists, &mut |x, role| {
                read |= !role.writes() && self.reg(x) == self.reg(v);
            });
        }
        read
    }

    /// Whether it does not matter what the register of `v` holds in front of instruction `at`, because nothing
    /// names it before it is written. Otherwise something may give up what another way leaves in it, behind
    /// where the two come together, and on this way it has to find what is no cell.
    fn is_written_next(&self, v: VReg, at: usize) -> bool {
        let Body { lists, labels, .. } = self.body;
        let mut todo: Vec<usize> = Vec::new();
        let goes_to = |ins: &Ins<VReg>, todo: &mut Vec<usize>| {
            ins.targets(lists, &mut |Label(l)| {
                // Where the function starts again nothing is left in it.
                todo.extend(labels.get(l as usize).filter(|to| **to > 0));
            });
        };
        for ins in self.ins.get(at..).unwrap_or_default().iter().flatten() {
            match self.done_by(ins, v) {
                Done::Names => return false,
                Done::Writes => break,
                Done::WritesOnHit | Done::Nothing => goes_to(ins, &mut todo),
            }
        }
        let mut seen = BTreeSet::new();
        while let Some(at) = todo.pop() {
            if !seen.insert(at) {
                continue;
            }
            let Some(ins) = self.all.get(at).filter(|_| seen.len() <= BEHIND) else {
                return false;
            };
            match self.done_by(ins, v) {
                Done::Names => return false,
                Done::Writes => continue,
                Done::WritesOnHit => {}
                Done::Nothing if ins.falls_through() => todo.push(at.saturating_add(1)),
                Done::Nothing => {}
            }
            goes_to(ins, &mut todo);
        }
        true
    }

    /// What `ins` does with the register of `v`.
    fn done_by(&self, ins: &Ins<VReg>, v: VReg) -> Done {
        let reg = self.reg(v);
        let mut done = match reg {
            Some(r) if !ins.gives_up().has(r) => Done::Nothing,
            Some(_) | None => Done::Names,
        };
        ins.operands(&self.body.lists, &mut |x, role| {
            if self.reg(x) == reg && done != Done::Names {
                done = match role {
                    Role::Write { over: false } => Done::Writes,
                    Role::WriteOnHit { over: false } => Done::WritesOnHit,
                    Role::Write { over: true } | Role::WriteOnHit { over: true } => Done::Names,
                    Role::Look | Role::End(_) | Role::Share => Done::Names,
                    Role::Pass { .. } | Role::Take | Role::Drop => Done::Names,
                };
            }
        });
        done
    }
}

/// What an instruction does with a register.
#[derive(Clone, Copy, PartialEq)]
enum Done {
    /// It reads it, or gives up what is in it.
    Names,
    Writes,
    /// It writes it, unless it jumps.
    WritesOnHit,
    Nothing,
}

/// `body` without what nothing comes to any more.
fn without_unreached(mut body: Body) -> Body {
    let reached = come_to(&body, 0, None);
    let mut kept = 0usize;
    let mut moved_to = Vec::with_capacity(reached.len());
    for reached in &reached {
        moved_to.push(kept);
        kept = kept.saturating_add(usize::from(*reached));
    }
    for at in &mut body.labels {
        if let Some(to) = moved_to.get(*at) {
            *at = *to;
        }
    }
    let mut reached = reached.into_iter();
    body.ins.retain(|_| reached.next() == Some(true));
    body
}

#[cfg(test)]
mod tests;
