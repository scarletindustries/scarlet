//! What the slots of a frame hold, as the loader goes over its instructions. What it finds out of
//! a value while that is in a register, it knows of the slot that lent it too.

use super::Reg;
use super::ins::{Leaves, Makes, Slot};

/// What one slot holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Holds {
    /// What has no count.
    NoCell,
    /// What is lent to the frame.
    Lent,
    /// A reference that has to be given up.
    Counted,
    /// A reference that has to be given up or a stale word.
    Torn,
}

/// The slots of a frame, and what they lend. Few frames have any.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct Lending(Option<Box<Lent>>);

#[derive(Debug, Clone, PartialEq)]
struct Lent {
    slots: Slots,
    /// The registers that hold what a slot lends, with the slot.
    to: Vec<(Reg, Slot)>,
}

impl Lent {
    fn lender(&self, r: Reg) -> Option<Slot> {
        let lent = self.to.iter().find(|(of, _)| *of == r);
        lent.map(|(_, slot)| *slot)
    }
}

/// What an instruction gets out of a slot.
pub(super) struct Unspilled {
    pub(super) makes: Makes,
    /// The slot, when it lends it.
    pub(super) lender: Option<Slot>,
}

impl Lending {
    /// Those of a frame that has `n` slots.
    pub(super) fn new(n: usize) -> Lending {
        let of = || Lent {
            slots: Slots::new(n),
            to: Vec::new(),
        };
        Lending((n > 0).then(|| Box::new(of())))
    }

    pub(super) fn slots(&self) -> Slots {
        self.0
            .as_ref()
            .map(|of| of.slots.clone())
            .unwrap_or_default()
    }

    /// [`Slots::get`].
    pub(super) fn get(&self, slot: Slot) -> Option<Holds> {
        self.0.as_ref()?.slots.get(slot)
    }

    /// [`Slots::left`].
    pub(super) fn left(&self) -> Option<Slot> {
        self.0.as_ref()?.slots.left()
    }

    /// The slot that lends what `r` holds, when one does.
    #[inline]
    pub(super) fn lender(&self, r: Reg) -> Option<Slot> {
        self.0.as_ref()?.lender(r)
    }

    /// What is in `r` is what `slot` lends.
    pub(super) fn lend(&mut self, r: Reg, slot: Slot) {
        if let Some(of) = &mut self.0 {
            of.to.push((r, slot));
        }
    }

    /// Whatever `r` held is not there any more.
    #[inline]
    pub(super) fn end(&mut self, r: Reg) {
        if let Some(of) = &mut self.0 {
            of.to.retain(|(of, _)| *of != r);
        }
    }

    /// What `r` holds is no cell.
    #[inline]
    pub(super) fn no_cell(&mut self, r: Reg) {
        if let Some(of) = &mut self.0
            && let Some(slot) = of.lender(r)
        {
            of.slots.set(slot, Some(Holds::NoCell));
        }
    }

    /// `to` holds what may be `kind`.
    pub(super) fn spill(&mut self, to: Slot, kind: Makes) {
        let holds = match kind {
            Makes::NoCell => Holds::NoCell,
            Makes::Lent => Holds::Lent,
            Makes::Int | Makes::Any => Holds::Counted,
        };
        if let Some(of) = &mut self.0 {
            // What it lent before was another value, which had no cell.
            of.to.retain(|(_, slot)| *slot != to);
            of.slots.set(to, Some(holds));
        }
    }

    /// Get what `from` holds out of it, unless that is stale. `gone` is called with each register
    /// that it was lent to when it is not there any more.
    pub(super) fn unspill(
        &mut self,
        from: Slot,
        leaves: Leaves,
        gone: &mut impl FnMut(Reg),
    ) -> Option<Unspilled> {
        let of = self.0.as_mut()?;
        let (makes, lender) = match (of.slots.get(from)?, leaves) {
            (Holds::NoCell, _) => (Makes::NoCell, None),
            (Holds::Lent, _) => (Makes::Lent, None),
            (Holds::Counted, Leaves::Value) => (Makes::Lent, Some(from)),
            (Holds::Counted, Leaves::Nothing) => {
                of.slots.set(from, None);
                of.to.retain(|(r, slot)| {
                    if *slot == from {
                        gone(*r);
                    }
                    *slot != from
                });
                (Makes::Any, None)
            }
            (Holds::Torn, _) => return None,
        };
        Some(Unspilled { makes, lender })
    }

    /// What they are at a place come to with `self` and with `other`. `gone` is called with each
    /// register that holds what one of them alone lends.
    pub(super) fn or(&self, other: &Lending, gone: &mut impl FnMut(Reg)) -> Lending {
        let (Some(a), Some(b)) = (&self.0, &other.0) else {
            return Lending(None);
        };
        for (r, slot) in a.to.iter().chain(&b.to) {
            if [a, b].iter().any(|of| of.lender(*r) != Some(*slot)) {
                gone(*r);
            }
        }
        let both = a.to.iter().filter(|lent| b.to.contains(lent));
        Lending(Some(Box::new(Lent {
            to: both.copied().collect(),
            slots: a.slots.or(&b.slots),
        })))
    }
}

/// The slots of a frame. One that holds none of [`Holds`] is stale.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Slots {
    /// How many there are.
    n: usize,
    rows: Vec<Some64>,
}

/// Sixty-four slots in a row, a bit for each.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct Some64 {
    plain: u64,
    lent: u64,
    counted: u64,
    torn: u64,
}

impl Some64 {
    fn stale(&self) -> u64 {
        !(self.plain | self.lent | self.counted | self.torn)
    }

    /// What they hold at a place come to with `self` and with `other`.
    fn or(self, other: Some64) -> Some64 {
        let both = !self.stale() & !other.stale();
        let torn = self.torn | other.torn;
        let counted = self.counted | other.counted;
        let lent = self.lent | other.lent;
        // A reference on one way alone can be given up only where the other has no cell.
        let sure = |here: Some64| here.counted | here.plain;
        let sure = sure(self) & sure(other);
        Some64 {
            plain: self.plain & other.plain,
            lent: lent & !counted & !torn & both,
            counted: counted & sure,
            torn: torn | counted & !sure,
        }
    }
}

impl Slots {
    /// Those of a frame that has `n`, which are all stale.
    fn new(n: usize) -> Slots {
        let rows = vec![Some64::default(); n.div_ceil(64)];
        Slots { n, rows }
    }

    /// What `slot` holds, unless that is stale.
    fn get(&self, Slot(slot): Slot) -> Option<Holds> {
        let here = self.rows.get(usize::from(slot / 64))?;
        let bit = 1u64 << (slot % 64);
        if here.plain & bit != 0 {
            Some(Holds::NoCell)
        } else if here.lent & bit != 0 {
            Some(Holds::Lent)
        } else if here.counted & bit != 0 {
            Some(Holds::Counted)
        } else if here.torn & bit != 0 {
            Some(Holds::Torn)
        } else {
            None
        }
    }

    /// Have `slot` hold `what`, or be stale.
    fn set(&mut self, Slot(slot): Slot, what: Option<Holds>) {
        let Some(here) = self.rows.get_mut(usize::from(slot / 64)) else {
            return;
        };
        let bit = 1u64 << (slot % 64);
        let all = [
            (&mut here.plain, Holds::NoCell),
            (&mut here.lent, Holds::Lent),
            (&mut here.counted, Holds::Counted),
            (&mut here.torn, Holds::Torn),
        ];
        for (bits, holds) in all {
            match what == Some(holds) {
                true => *bits |= bit,
                false => *bits &= !bit,
            }
        }
    }

    /// What they hold at a place come to with `self` and with `other`.
    fn or(&self, other: &Slots) -> Slots {
        let both = self.rows.iter().zip(&other.rows);
        Slots {
            n: self.n,
            rows: both.map(|(a, b)| a.or(*b)).collect(),
        }
    }

    /// One that holds a reference to give up, or may.
    fn left(&self) -> Option<Slot> {
        self.each(|here| here.counted | here.torn).next()
    }

    /// Those that hold something to read, with what that may be.
    pub(crate) fn full(&self) -> impl Iterator<Item = (Slot, Makes)> + '_ {
        let kinds = [
            (Makes::NoCell, Holds::NoCell),
            (Makes::Lent, Holds::Lent),
            (Makes::Any, Holds::Counted),
        ];
        let full = self.each(|here| here.plain | here.lent | here.counted);
        full.filter_map(move |slot| {
            let has = self.get(slot)?;
            let (makes, _) = kinds.iter().find(|(_, holds)| *holds == has)?;
            Some((slot, *makes))
        })
    }

    /// Those that hold nothing to read.
    pub(crate) fn stale(&self) -> impl Iterator<Item = Slot> + '_ {
        let stale = self.each(|here| here.stale() | here.torn);
        stale.take_while(|slot| usize::from(slot.0) < self.n)
    }

    /// The slots whose bit is in what `which` gives of each row.
    fn each(&self, which: impl Fn(&Some64) -> u64) -> impl Iterator<Item = Slot> {
        let rows = (0u16..).step_by(64).zip(&self.rows);
        let bits: Vec<(u16, u64)> = rows.map(|(first, row)| (first, which(row))).collect();
        bits.into_iter().flat_map(|(first, mut left)| {
            std::iter::from_fn(move || {
                let rest = left & left.checked_sub(1)?;
                let [bit, ..] = left.trailing_zeros().to_le_bytes();
                left = rest;
                first.checked_add(u16::from(bit)).map(Slot)
            })
        })
    }
}

#[cfg(test)]
mod tests;
