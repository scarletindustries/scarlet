//! Fields and globals that are read without a reference, because what they are read of is held for
//! longer.
//!
//! A field that is read gets a reference of its own, and that is given up where the field ends. When
//! the frame holds the cell from the read to there anyway, the cell's reference to the field is
//! enough, and the field needs none: it is lent by the cell ([`Ins::FieldLent`]). What is done with
//! it until then is only to look at it and to make other references to it. Of a lent field another
//! can be read and be lent in turn, by the same cell. A global is there until the run ends, so one
//! that is only looked at is lent too ([`Ins::GetGlobalLent`]).
//!
//! The compiler has said where each value ends, and nothing ends elsewhere for this. So nothing lives
//! longer, what can be changed in place still can, and no handle is closed at another time.

use std::collections::{BTreeMap, BTreeSet};

use super::ins::{Dead, Dst, Ins, Makes, Role, Src, VReg};
use super::translate::{Draft, Step};

/// The most fields that are looked at at once, so that the time this takes does not grow faster than
/// the function.
const MOST: usize = 64;

/// A field or a global that may be lent.
#[derive(Debug, Clone, Copy)]
struct Part {
    /// What it is read of. For a global that is itself, and so is what lends it.
    of: VReg,
    /// The value that the frame holds and that lends it. It is `of`, or lends that.
    lender: VReg,
    /// Whether it is none after all.
    refused: bool,
}

impl Part {
    fn new(of: VReg, lender: VReg) -> Part {
        Part {
            of,
            lender,
            refused: false,
        }
    }
}

/// Lend each field and each global in `draft` that can be.
pub(super) fn lend(draft: &mut Draft) {
    // Most functions read neither, and loading them is to cost no more for this.
    let reads = |step: &Step| matches!(step, Step::Ins(Ins::Field { .. } | Ins::GetGlobal { .. }));
    if !draft.steps.iter().any(reads) {
        return;
    }
    let mut walk = Walk {
        parts: BTreeMap::new(),
        brought: vec![None; draft.labels.len()],
        labels: BTreeMap::new(),
    };
    for (l, at) in draft.labels.iter().enumerate() {
        walk.labels.entry(*at).or_default().push(l);
    }
    walk.go(draft);
    let lent: BTreeSet<VReg> = walk.lent().collect();
    if lent.is_empty() {
        return;
    }
    for v in &lent {
        if let Some(kind) = draft.kinds.get_mut(v.0 as usize) {
            *kind = Some(Makes::Lent);
        }
    }
    let ended = |step: &Step| match step {
        Step::Ins(Ins::Drop { reg: Dead(v) }) => lent.contains(v),
        Step::Ins(_) | Step::End(_) | Step::TailCall { .. } => false,
    };
    // How many steps in front of each are there no more.
    let mut less = 0usize;
    let mut gone = Vec::with_capacity(draft.steps.len());
    for step in &draft.steps {
        gone.push(less);
        less = less.saturating_add(usize::from(ended(step)));
    }
    for at in &mut draft.labels {
        *at = at.saturating_sub(gone.get(*at).copied().unwrap_or(less));
    }
    draft.steps.retain(|step| !ended(step));
    for step in &mut draft.steps {
        let Step::Ins(ins) = step else { continue };
        if let Ins::Field { dst, src, at } = *ins
            && lent.contains(&dst.0)
        {
            *ins = Ins::FieldLent { dst, src, at };
        }
        if let Ins::GetGlobal { dst, slot } = *ins
            && lent.contains(&dst.0)
        {
            *ins = Ins::GetGlobalLent { dst, slot };
        }
    }
}

/// The walk over the steps of a function, in which every jump goes forward.
struct Walk {
    parts: BTreeMap<VReg, Part>,
    /// Those that the jumps so far bring to each label.
    brought: Vec<Option<Vec<VReg>>>,
    /// The labels that stand at each step.
    labels: BTreeMap<usize, Vec<usize>>,
}

impl Walk {
    /// Those that are lent. A part of one that is not is none, because what that is read of does not
    /// lend it.
    fn lent(&self) -> impl Iterator<Item = VReg> {
        let part = |v: &VReg| self.parts.get(v).filter(|part| !part.refused);
        let all = self.parts.keys().copied();
        all.filter(move |v| {
            let mut at = *v;
            while let Some(Part { of, lender, .. }) = part(&at) {
                if of == lender {
                    return true;
                }
                at = *of;
            }
            false
        })
    }

    fn go(&mut self, draft: &Draft) {
        // The fields that have not ended here.
        let mut here: Vec<VReg> = Vec::new();
        let mut falls = true;
        for (at, step) in draft.steps.iter().enumerate() {
            for l in self.labels.get(&at).into_iter().flatten() {
                let came = self.brought.get_mut(*l).and_then(Option::take);
                let Some(came) = came else { continue };
                match falls {
                    // One that has ended on another way is read on none from here on.
                    true => here.retain(|v| came.contains(v)),
                    false => here = came,
                }
                falls = true;
            }
            if !falls {
                here.clear();
            }
            match step {
                Step::Ins(Ins::Drop { reg: Dead(v) }) => {
                    here.retain(|x| x != v);
                    let lends = |x: &VReg| self.parts.get(x).is_some_and(|p| p.lender == *v);
                    let dropped = match here.iter().any(lends) {
                        true => self.dropped_next(draft, at),
                        false => Vec::new(),
                    };
                    here.retain(|x| {
                        let Some(part) = self.parts.get_mut(x) else {
                            return false;
                        };
                        if part.lender != *v {
                            return true;
                        }
                        // It is given up with its cell then, and not behind it.
                        let quiet = draft.quiet.get(x.0 as usize) == Some(&true);
                        part.refused |= !(quiet && dropped.contains(x));
                        false
                    });
                }
                Step::Ins(_) | Step::End(_) | Step::TailCall { .. } => {
                    self.uses(draft, step, &mut here);
                }
            }
            step.targets(&draft.lists, &mut |l| {
                if let Some(brought) = self.brought.get_mut(l.0 as usize) {
                    match brought {
                        Some(came) => came.retain(|v| here.contains(v)),
                        None => *brought = Some(here.clone()),
                    }
                }
            });
            if let Step::Ins(Ins::Field { dst, src, .. }) = step {
                self.part(draft, *dst, *src, &mut here);
            }
            if let Step::Ins(Ins::GetGlobal { dst, .. }) = step {
                self.global(draft, *dst, &mut here);
            }
            falls = step.falls_through();
        }
    }

    /// What the drops straight behind step `at` drop, up to where a jump may go.
    fn dropped_next(&self, draft: &Draft, at: usize) -> Vec<VReg> {
        let behind = draft.steps.iter().enumerate().skip(at.saturating_add(1));
        let behind = behind.map_while(|(i, step)| match step {
            Step::Ins(Ins::Drop { reg }) if !self.labels.contains_key(&i) => Some(reg.0),
            Step::Ins(_) | Step::End(_) | Step::TailCall { .. } => None,
        });
        behind.collect()
    }

    /// Refuse those in `here` that `step` takes, or takes what lends them.
    fn uses(&mut self, draft: &Draft, step: &Step, here: &mut Vec<VReg>) {
        if here.is_empty() {
            return;
        }
        step.operands(&draft.lists, &mut |v, role| {
            let only_looks = match role {
                Role::Look | Role::Share | Role::Pass { moved: false } => true,
                Role::End(_)
                | Role::Pass { moved: true }
                | Role::Take
                | Role::Drop
                | Role::Write { .. }
                | Role::WriteOnHit { .. } => false,
            };
            if only_looks {
                return;
            }
            here.retain(|x| match self.parts.get_mut(x) {
                Some(part) if *x == v || part.lender == v => {
                    part.refused = true;
                    false
                }
                Some(_) => true,
                None => false,
            });
        });
    }

    /// Note that `dst` may be lent, which is read of `src`.
    fn part(
        &mut self,
        draft: &Draft,
        Dst(dst): Dst<VReg>,
        Src(of): Src<VReg>,
        here: &mut Vec<VReg>,
    ) {
        let is = |v: VReg| draft.kinds.get(v.0 as usize).copied().flatten();
        let held = |v| is(v) == Some(Makes::Any);
        if !held(dst) || !held(of) || dst == of || here.len() >= MOST {
            return;
        }
        let lender = match here.contains(&of) {
            true => self.parts.get(&of).map_or(of, |part| part.lender),
            false => of,
        };
        self.add(dst, Part::new(of, lender), here);
    }

    /// Note that `dst` may be lent, which is read of a global.
    fn global(&mut self, draft: &Draft, Dst(dst): Dst<VReg>, here: &mut Vec<VReg>) {
        let kind = draft.kinds.get(dst.0 as usize).copied().flatten();
        if kind == Some(Makes::Any) && here.len() < MOST {
            self.add(dst, Part::new(dst, dst), here);
        }
    }

    fn add(&mut self, dst: VReg, part: Part, here: &mut Vec<VReg>) {
        match self.parts.insert(dst, part) {
            // It is read in two places.
            Some(_) => {
                if let Some(part) = self.parts.get_mut(&dst) {
                    part.refused = true;
                }
            }
            None => here.push(dst),
        }
    }
}

#[cfg(test)]
mod tests;
