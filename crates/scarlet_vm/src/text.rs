//! A string, as everything that reads one sees it.
//!
//! A string is a cell in the process's heap or a literal of the loaded program
//! ([`crate::frozen`]). Both have its length in bytes in their first word, then
//! its bytes, eight to a word with the first lowest, and zeros after them in the
//! last word. [`of`] gives either, and [`of_literal`] gives a literal to what has
//! one in hand and no value.

use crate::frozen::{Frozen, Lit, LitKind};
use crate::heap::{Cell, Heap, Kind};
use crate::value::Value;
use crate::word::to_usize;

/// The bytes of a string, where they lie.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Text<'h> {
    len: usize,
    words: &'h [u64],
}

// Two that are equal have the same words, as the last one has zeros behind the
// bytes.
impl PartialEq for Text<'_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len
            && match (self.words, other.words) {
                // To compare two slices is a call, and most strings are short.
                ([x], [y]) => x == y,
                (x, y) => x == y,
            }
    }
}

impl Eq for Text<'_> {}

/// The string `v`, or `None` when it is none.
#[inline]
pub(crate) fn of(heap: &Heap, v: Value) -> Option<Text<'_>> {
    match v.as_cell() {
        Some(cell) => of_cell(heap, cell),
        None => of_literal(heap.frozen(), v.as_frozen()?),
    }
}

/// The string `cell`.
#[inline]
pub(crate) fn of_cell(heap: &Heap, cell: Cell) -> Option<Text<'_>> {
    Text::at(heap.data_of(cell, Kind::String)?)
}

/// The string `lit`.
#[inline]
pub(crate) fn of_literal(frozen: &Frozen, lit: Lit) -> Option<Text<'_>> {
    match lit.kind() {
        LitKind::String => Text::at(frozen.onward(lit)),
        LitKind::Binary => None,
    }
}

/// Whether `v` is a string.
#[inline]
pub(crate) fn is(heap: &Heap, v: Value) -> bool {
    match v.as_cell() {
        Some(cell) => heap.is(cell, Kind::String),
        None => v.as_frozen().is_some_and(|l| l.kind() == LitKind::String),
    }
}

impl<'h> Text<'h> {
    /// The string whose words `words` starts with.
    #[inline]
    fn at(words: &'h [u64]) -> Option<Text<'h>> {
        let (len, words) = words.split_first()?;
        let len = to_usize(*len);
        let words = words.get(..len.div_ceil(8))?;
        Some(Text { len, words })
    }

    /// How many bytes it has.
    #[inline]
    pub(crate) fn len(self) -> usize {
        self.len
    }

    /// Its bytes, eight to a word, with zeros behind them in the last.
    #[inline]
    pub(crate) fn words(self) -> &'h [u64] {
        self.words
    }

    /// How many bytes its words are, which is what [`Self::read`] wants room for.
    #[inline]
    pub(crate) fn room(self) -> usize {
        self.words.len().saturating_mul(8)
    }

    /// Put its bytes at the end of `out`.
    pub(crate) fn read(self, out: &mut Vec<u8>) {
        out.reserve(self.room());
        let end = out.len().saturating_add(self.len);
        // A copy of as many bytes as the last word has left would be a call, so
        // all of that word goes in.
        for word in self.words {
            out.extend_from_slice(&word.to_le_bytes());
        }
        out.truncate(end);
    }

    pub(crate) fn to_vec(self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(self.room());
        self.read(&mut bytes);
        bytes
    }
}

#[cfg(test)]
mod tests;
