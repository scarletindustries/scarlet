//! Sets of registers.

use super::Reg;

/// A set of registers, one bit each.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct RegSet([u64; 4]);

impl RegSet {
    /// The first `n` registers there are.
    pub(crate) fn first(n: usize) -> RegSet {
        let mut regs = RegSet::default();
        for (word, below) in regs.0.iter_mut().zip([0usize, 64, 128, 192]) {
            *word = match n.saturating_sub(below) {
                here @ 0..64 => (1u64 << here).wrapping_sub(1),
                _ => u64::MAX,
            };
        }
        regs
    }

    /// How many there are.
    pub(crate) fn len(&self) -> u32 {
        let words = self.0.iter().map(|word| word.count_ones());
        words.fold(0, u32::saturating_add)
    }

    pub(crate) fn add(&mut self, Reg(r): Reg) {
        if let Some(word) = self.0.get_mut(usize::from(r / 64)) {
            *word |= 1 << (r % 64);
        }
    }

    pub(crate) fn remove(&mut self, Reg(r): Reg) {
        if let Some(word) = self.0.get_mut(usize::from(r / 64)) {
            *word &= !(1 << (r % 64));
        }
    }

    pub(crate) fn has(&self, Reg(r): Reg) -> bool {
        let word = self.0.get(usize::from(r / 64));
        word.is_some_and(|word| word & (1 << (r % 64)) != 0)
    }

    /// Add everything in `other`.
    pub(crate) fn add_all(&mut self, other: &RegSet) {
        for (word, more) in self.0.iter_mut().zip(other.0) {
            *word |= more;
        }
    }

    /// Leave only what is in `other` too.
    pub(crate) fn keep(&mut self, other: &RegSet) {
        for (word, kept) in self.0.iter_mut().zip(other.0) {
            *word &= kept;
        }
    }

    /// Take out everything in `other`.
    pub(crate) fn remove_all(&mut self, other: &RegSet) {
        for (word, gone) in self.0.iter_mut().zip(other.0) {
            *word &= !gone;
        }
    }

    /// Those that are here and not in `other`.
    pub(crate) fn without(mut self, other: &RegSet) -> RegSet {
        self.remove_all(other);
        self
    }

    /// Those of both.
    pub(crate) fn with(mut self, other: &RegSet) -> RegSet {
        self.add_all(other);
        self
    }

    /// Those that are in both.
    pub(crate) fn within(mut self, other: &RegSet) -> RegSet {
        self.keep(other);
        self
    }

    /// Take out the highest register here.
    pub(crate) fn take_highest(&mut self) -> Option<Reg> {
        let words = self.0.iter_mut().zip([0u8, 64, 128, 192]);
        let (word, below) = words.rev().find(|(word, _)| **word != 0)?;
        let bit = u8::try_from(word.ilog2()).ok()?;
        *word &= !(1 << bit);
        Some(Reg(below | bit))
    }

    /// Them all, from the highest down.
    pub(super) fn highest_first(mut self) -> impl Iterator<Item = Reg> {
        std::iter::from_fn(move || self.take_highest())
    }

    /// The lowest register not here, or 256 when every one is.
    pub(super) fn lowest_free(&self) -> usize {
        self.0
            .iter()
            .zip([0usize, 64, 128, 192])
            .find(|(word, _)| **word != u64::MAX)
            .map_or(256, |(word, below)| {
                below.saturating_add(word.trailing_ones() as usize)
            })
    }
}

#[cfg(test)]
mod tests;
