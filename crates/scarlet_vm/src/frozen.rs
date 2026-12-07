//! The strings and binaries a program spells, which are part of the loaded
//! program and not of any process's heap.
//!
//! The loader puts each of them once in one run of words ([`Frozen`]), and
//! nothing writes there once the program is loaded. A value that is one of them
//! is a word that says where its words start ([`Lit`]). It is no cell, so it
//! has no count, and holding one, copying one and letting one go touch no
//! memory.
//!
//! A literal's words are those a cell of its kind has after its header: how long
//! it is, and then its bytes, eight to a word. It has no header. Its word says
//! what kind it is, and how long it is says how many words it has. So there is
//! no limit on those but how many words all of them may have together.
//!
//! [`crate::text`] and [`crate::binary`] give the bytes of a string and the bits
//! of a binary, of a literal and of a cell alike. A match on what a value is
//! (`View`) has an arm for a literal, which says what kind it is. `==` and a test
//! of a string against a pattern's lean on one thing more: that two literal
//! strings which are different words are different strings.

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::sync::Arc;

use crate::binary;
use crate::heap::text_words;
use crate::word::{low_u16, low_u32};

/// What a literal is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LitKind {
    /// As [`Kind::String`](crate::heap::Kind::String) is.
    String,
    /// As [`Kind::Binary`](crate::heap::Kind::Binary) is.
    Binary,
}

/// A literal, as its value's word names it: where its first word is, in bits 0
/// to 31, and 1 above them for a binary.
///
/// It means something only with the [`Frozen`] it was put in, and a heap has one
/// of those for as long as it lives. A value that goes to another program has to
/// be copied out. A string is put in once, so two of these that differ are two
/// strings. Two binaries may be equal and differ here.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Lit(u64);

const BINARY: u64 = 1 << 32;

impl Lit {
    /// The one of `kind` whose first word is word `at` of them all.
    fn new(kind: LitKind, at: usize) -> Result<Lit, NotFrozen> {
        let at = u32::try_from(at).map_err(|_| NotFrozen::Full)?;
        Ok(match kind {
            LitKind::String => Lit(u64::from(at)),
            LitKind::Binary => Lit(BINARY | u64::from(at)),
        })
    }

    /// The literal as a value word's payload, in 48 bits.
    pub(crate) fn bits(self) -> u64 {
        self.0
    }

    /// The payload [`Self::bits`] gave.
    pub(crate) fn from_bits(bits: u64) -> Lit {
        Lit(bits)
    }

    #[inline]
    pub(crate) fn kind(self) -> LitKind {
        if low_u16(self.0 >> 32) == 0 {
            LitKind::String
        } else {
            LitKind::Binary
        }
    }

    /// The string literal that `bits` are of, when they are of one.
    #[inline(always)]
    pub(crate) fn string(bits: u64) -> Option<Lit> {
        (bits >> 32 == 0).then_some(Lit(bits))
    }

    fn at(self) -> usize {
        low_u32(self.0) as usize
    }
}

impl std::fmt::Debug for Lit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?} {}", self.kind(), self.at())
    }
}

/// Every literal of a loaded program.
#[derive(Clone, Default)]
pub(crate) struct Frozen(Arc<[u64]>);

impl Frozen {
    /// The words from the first of `lit` on, its own and what is after them.
    /// There are none for a literal the program does not have.
    #[inline]
    pub(crate) fn onward(&self, lit: Lit) -> &[u64] {
        self.0.get(lit.at()..).unwrap_or(&[])
    }

    /// The first two of them, when there are as many.
    #[inline(always)]
    pub(crate) fn start(&self, lit: Lit) -> Option<&[u64; 2]> {
        self.0
            .get(lit.at()..lit.at().wrapping_add(2))?
            .first_chunk()
    }
}

/// Why a literal cannot be one of a program's.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum NotFrozen {
    /// The program's literals have more words than a value can name.
    Full,
    /// It is a binary with fewer bytes than its bits are.
    TooFewBytes,
}

/// What a literal is the same as another by.
#[derive(PartialEq, Eq, Hash)]
enum Key<'p> {
    String(&'p str),
    Binary(&'p [u8], u64),
}

/// The literals put in so far, while a program is loaded.
#[derive(Default)]
pub(crate) struct Freezing<'p> {
    words: Vec<u64>,
    put: HashMap<Key<'p>, Lit>,
}

impl<'p> Freezing<'p> {
    pub(crate) fn string(&mut self, text: &'p str) -> Result<Lit, NotFrozen> {
        self.put(LitKind::String, Key::String(text), || {
            std::iter::once(text.len() as u64).chain(text_words(text.as_bytes()))
        })
    }

    /// The first `len` bits of `bytes`.
    pub(crate) fn binary(&mut self, bytes: &'p [u8], len: u64) -> Result<Lit, NotFrozen> {
        if binary::bit_len(bytes.len()).is_none_or(|bits| bits < len) {
            return Err(NotFrozen::TooFewBytes);
        }
        self.put(LitKind::Binary, Key::Binary(bytes, len), || {
            binary::words(bytes, len)
        })
    }

    fn put<W: IntoIterator<Item = u64>>(
        &mut self,
        kind: LitKind,
        key: Key<'p>,
        words: impl FnOnce() -> W,
    ) -> Result<Lit, NotFrozen> {
        let free = match self.put.entry(key) {
            Entry::Occupied(put) => return Ok(*put.get()),
            Entry::Vacant(free) => free,
        };
        let lit = *free.insert(Lit::new(kind, self.words.len())?);
        self.words.extend(words());
        Ok(lit)
    }

    /// Nothing more is put in.
    pub(crate) fn finish(self) -> Frozen {
        Frozen(self.words.into())
    }
}

#[cfg(test)]
mod tests;
