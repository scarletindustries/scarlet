//! A string, as everything that reads one sees it.
//!
//! A string is a cell in the process's heap or a literal of the loaded program
//! ([`crate::frozen`]). Both have its length in bytes in their first word, then
//! its bytes, eight to a word with the first lowest, and zeros after them in the
//! last word. [`of`] gives either, and [`of_literal`] gives a literal to what has
//! one in hand and no value.

use crate::frozen::{Frozen, Lit, LitKind};
use crate::heap::{Heap, Kind};
use crate::value::Value;
use crate::word::to_usize;

/// The bytes of a string, where they lie.
// Two that are equal have the same words, as the last one has zeros behind the
// bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Text<'h> {
    len: usize,
    words: &'h [u64],
}

/// The string `v`, or `None` when it is none.
#[inline]
pub(crate) fn of(heap: &Heap, v: Value) -> Option<Text<'_>> {
    match v.as_cell() {
        Some(cell) => Text::at(heap.data_of(cell, Kind::String)?),
        None => of_literal(heap.frozen(), v.as_frozen()?),
    }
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

/// Fewer than eight bytes.
pub(crate) struct Last([u8; 8], usize);

impl Last {
    #[inline]
    pub(crate) fn as_slice(&self) -> &[u8] {
        self.0.get(..self.1).unwrap_or_default()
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

    /// Its bytes: the words that are all bytes of it, and those of the last word
    /// when that is not.
    #[inline]
    pub(crate) fn split(self) -> (&'h [u64], Last) {
        let left = self.len % 8;
        match self.words.split_last() {
            Some((last, whole)) if left > 0 => (whole, Last(last.to_le_bytes(), left)),
            Some(_) | None => (self.words, Last([0; 8], 0)),
        }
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
