//! Binaries, which are strings of bits. They work as the old VM's did (that
//! was `vm/binary.rs`, before the rewrite).
//!
//! Bits are counted from the most significant bit of the first byte.
//!
//! A binary is one of two kinds of cell:
//!
//! - An **owner** holds the bits. It has a word with its length in bits, then
//!   its bytes, eight to a word, with the first byte in the lowest bits. What is
//!   behind its last bit in that bit's word is zeros, because an append writes over
//!   them ([`Sole`]). The words behind those are spare and may hold anything
//!   (`rounded` and `grown` in `heap.rs`).
//! - A **slice** holds the owner's value, a bit offset and a length in bits.
//!   `binary.slice_bits` and a pattern's `rest:binary` make one, so they copy
//!   nothing, as their docs promise. A slice of a slice points at the owner, so
//!   there is never a chain of them. Nothing that reads a slice asks whether what
//!   it holds is an owner with those bits. [`slice`] makes no other, and an audit
//!   finds one that is ([`audit`]).
//!
//! A literal of the loaded program ([`crate::frozen`]) is an owner too. It is no
//! cell, and its words are those an owner's cell has after its header.
//!
//! [`Bits`] stands for any of them, meaning "these bits of this owner". Everything
//! that reads a binary reads it through [`Bits`], so which it is doesn't matter.

use std::borrow::Cow;

use num_bigint::{BigInt, Sign};

use crate::Stop;
use crate::array::{self, Stored};
use crate::frame::Given;
use crate::frozen::{Frozen, Lit, LitKind};
use crate::heap::{Cell, Fault, Heap, Kind, text_words};
use crate::stop::{Broken, fault};
use crate::text;
use crate::value::Value;
use crate::word::{low_byte, to_usize};

/// The most bits one binary can hold, because a cell is at most
/// [`crate::heap::MAX_CELL_WORDS`] words and a word holds 64 bits. A longer
/// one makes the heap full instead.
pub(crate) const MAX_BITS: u64 = crate::heap::MAX_CELL_WORDS as u64 * 64;

/// How many words a slice's cell has after its header.
pub(crate) const SLICE: usize = 3;

/// `len` bits of `owner`'s bytes, from bit `at`.
#[derive(Clone, Copy)]
pub(crate) struct Bits {
    owner: Value,
    at: u64,
    pub(crate) len: u64,
}

/// The most bytes a binary can hold. That is a cell's worth of words, less
/// its header and the word holding its length.
pub(crate) const MAX_BYTES: usize = (crate::heap::MAX_CELL_WORDS - 2) * 8;

/// The bits `v` holds, or `None` when it is not a binary.
#[inline]
pub(crate) fn bits(heap: &Heap, v: Value) -> Option<Bits> {
    match v.as_cell() {
        Some(cell) => match heap.data_of(cell, Kind::Binary) {
            Some(data) => Some(Bits {
                owner: v,
                at: 0,
                len: *data.first()?,
            }),
            None => bits_of_slice(heap, cell),
        },
        None => {
            let lit = v.as_frozen()?;
            let len = len_of_literal(heap.frozen(), lit)?;
            Some(Bits {
                owner: v,
                at: 0,
                len,
            })
        }
    }
}

/// How many bits the binary `lit` has.
pub(crate) fn len_of_literal(frozen: &Frozen, lit: Lit) -> Option<u64> {
    literal(frozen, lit)?.first().copied()
}

/// The words of the binary `lit`, as [`Heap::binary_data`] gives an owner's.
fn literal(frozen: &Frozen, lit: Lit) -> Option<&[u64]> {
    let words = match lit.kind() {
        LitKind::Binary => frozen.onward(lit),
        LitKind::String => return None,
    };
    let len = to_usize(words.first()?.div_ceil(64));
    words.get(..len.checked_add(1)?)
}

/// [`bits`] of a slice.
#[inline]
fn bits_of_slice(heap: &Heap, cell: Cell) -> Option<Bits> {
    let [owner, at, len] = *heap.chunk::<SLICE>(cell, Kind::BinarySlice)?;
    let owner = Value::from_bits(owner);
    Some(Bits { owner, at, len })
}

/// Whether the slice `cell` is of an owner, and of no more bits than that has.
pub(crate) fn audit(heap: &Heap, cell: Cell) -> bool {
    let Some(slice) = bits_of_slice(heap, cell) else {
        return false;
    };
    let is_slice = |owner: Cell| heap.is(owner, Kind::BinarySlice);
    if slice.owner.as_cell().is_some_and(is_slice) {
        return false;
    }
    let end = slice.at.checked_add(slice.len);
    bits(heap, slice.owner).is_some_and(|owner| end.is_some_and(|end| end <= owner.len))
}

/// Whether the owner `cell` has the words its bits are in, with zeros behind them in the last.
pub(crate) fn audit_owner(heap: &Heap, cell: Cell) -> bool {
    let Some(b) = open(heap, Value::cell(cell)) else {
        return false;
    };
    let last = b.in_place().map(|words| words.last().copied());
    let before = b.len.saturating_sub(1) & !63;
    last.is_some_and(|last| last.unwrap_or(0) & !first_bits(b.len.abs_diff(before)) == 0)
}

/// A new owner holding the first `len` bits of `bytes`. The bits past `len`
/// in the last byte are cleared.
pub(crate) fn make(heap: &mut Heap, bytes: &[u8], len: u64) -> Result<Cell, Fault> {
    if len > MAX_BITS {
        return Err(Fault::Full);
    }
    owner(heap, &words(bytes, len))
}

/// A new owner of `words`, which are its length in bits and then its bits, with zeros behind
/// them in the last.
fn owner(heap: &mut Heap, words: &[u64]) -> Result<Cell, Fault> {
    heap.make(Kind::Binary, words)
}

/// The words of an owner that holds the first `len` bits of `bytes`, and zeros for
/// what `bytes` does not have. `len` is no more than a binary may have, or than there
/// are bits in `bytes`, so this never asks for much more room than the caller has.
pub(crate) fn words(bytes: &[u8], len: u64) -> Vec<u64> {
    let n = to_usize(len.div_ceil(8));
    let count = n.div_ceil(8).saturating_add(1);
    let mut words = Vec::with_capacity(count);
    words.push(len);
    words.extend(text_words(bytes.get(..n).unwrap_or(bytes)));
    words.resize(count, 0);
    // Keep the top `len % 8` bits of a last byte that is not whole.
    let rem = len % 8;
    if rem != 0
        && let Some(last) = words.last_mut()
    {
        let byte = n.saturating_sub(1) % 8;
        *last &= !(0xFF >> rem << (byte << 3));
    }
    words
}

/// How many bits `n` whole bytes are, or `None` past what a word counts.
pub(crate) fn bit_len(n: usize) -> Option<u64> {
    u64::try_from(n).ok()?.checked_mul(8)
}

/// A new owner holding all of `bytes`.
pub(crate) fn from_bytes(heap: &mut Heap, bytes: &[u8]) -> Result<Cell, Fault> {
    make(heap, bytes, bit_len(bytes.len()).ok_or(Fault::Full)?)
}

/// Bits `from .. from + len` of `b`, sharing its owner. The caller has
/// checked that they are inside it.
pub(crate) fn slice(heap: &mut Heap, b: Bits, from: u64, len: u64) -> Result<Cell, Fault> {
    let at = b.at.checked_add(from).ok_or(Fault::Full)?;
    let owner = heap.own(b.owner)?;
    heap.make(Kind::BinarySlice, &[owner.bits(), at, len])
}

/// Byte `i` of an owner's data words, or 0 past its end. The data's first
/// word is the owner's length, and its bytes start after it.
fn data_byte(data: &[u64], i: u64) -> u8 {
    match data.get(1..).and_then(|words| words.get(to_usize(i / 8))) {
        Some(w) => low_byte(w >> ((i % 8) << 3)),
        None => 0,
    }
}

/// Some [`Bits`] with their owner's words in hand. Whatever reads more than
/// one byte or word reads through this, so that it looks the owner up once and
/// not each time.
#[derive(Clone, Copy)]
pub(crate) struct Opened<'h> {
    data: &'h [u64],
    at: u64,
    len: u64,
}

/// The words of `owner`, its length first.
#[inline]
fn data(heap: &Heap, owner: Value) -> &[u64] {
    match owner.as_cell() {
        Some(cell) => heap.binary_data(cell),
        None => owner
            .as_frozen()
            .and_then(|lit| literal(heap.frozen(), lit))
            .unwrap_or(&[]),
    }
}

fn opened(heap: &Heap, b: Bits) -> Opened<'_> {
    Opened {
        data: data(heap, b.owner),
        at: b.at,
        len: b.len,
    }
}

/// The bits `v` holds, opened, or `None` when it is not a binary.
#[inline]
pub(crate) fn open(heap: &Heap, v: Value) -> Option<Opened<'_>> {
    let whole = v.as_cell().and_then(|c| heap.data_of(c, Kind::Binary));
    let Some(data) = whole else {
        return open_other(heap, v);
    };
    let len = *data.first()?;
    Some(Opened { data, at: 0, len })
}

/// [`open`] of a slice or a literal. It is out of line so that a read of an owner,
/// which a parser makes for each byte, stays short where it is made.
#[inline(never)]
fn open_other(heap: &Heap, v: Value) -> Option<Opened<'_>> {
    let b = match v.as_cell() {
        Some(cell) => bits_of_slice(heap, cell),
        None => bits(heap, v),
    };
    b.map(|b| opened(heap, b))
}

/// Whole byte `i` of `v`, when that is an owner that has it.
#[inline(always)]
pub(crate) fn near_byte(heap: &Heap, v: Value, i: i64) -> Option<u8> {
    let data = heap.data_of(v.as_cell()?, Kind::Binary)?;
    let (len, words) = data.split_first()?;
    let i = u64::try_from(i).ok()?;
    if i >= len / 8 {
        return None;
    }
    let word = words.get(to_usize(i / 8))?;
    Some(low_byte(word >> ((i % 8) << 3)))
}

impl<'h> Opened<'h> {
    /// How many bits there are.
    #[inline]
    pub(crate) fn len(self) -> u64 {
        self.len
    }

    /// Whole byte `i`, or `None` past the last whole one.
    #[inline]
    pub(crate) fn whole_byte(self, i: u64) -> Option<u8> {
        if i >= self.len / 8 {
            return None;
        }
        let at = i.checked_mul(8)?;
        Some(if self.at.is_multiple_of(8) {
            data_byte(self.data, (self.at / 8).checked_add(i)?)
        } else {
            low_byte(self.bits_at(at) >> 56)
        })
    }

    /// The bytes the bits are in, when they start on one of the owner's. The last may have
    /// more bits than these.
    #[inline]
    fn in_bytes(self) -> Option<&'h [u8]> {
        if !self.at.is_multiple_of(8) {
            return None;
        }
        let bytes: &[u8] = bytemuck::must_cast_slice(self.data.get(1..)?);
        let bytes = bytes.get(to_usize(self.at / 8)..)?;
        bytes.get(..to_usize(self.len.div_ceil(8)))
    }

    /// As whole bytes, the last one padded with zero bits. They are where they lie when they
    /// are whole bytes of the owner.
    #[inline]
    pub(crate) fn bytes(self) -> Cow<'h, [u8]> {
        match self.in_bytes() {
            Some(bytes) if self.len.is_multiple_of(8) => Cow::Borrowed(bytes),
            Some(_) | None => Cow::Owned(self.copied_bytes()),
        }
    }

    #[inline(never)]
    fn copied_bytes(self) -> Vec<u8> {
        let mut bytes: Vec<u8> = self.words().flat_map(u64::to_le_bytes).collect();
        bytes.truncate(to_usize(self.len.div_ceil(8)));
        bytes
    }

    /// The whole bytes alone. A last byte that is not whole is left out, which is how the
    /// ASCII built-ins read a binary.
    #[inline]
    pub(crate) fn whole(self) -> Opened<'h> {
        Opened {
            len: whole_bits(self.len),
            ..self
        }
    }

    /// Bits `from` to `from + len`, which are inside it.
    #[inline]
    fn part(self, from: u64, len: u64) -> Opened<'h> {
        Opened {
            at: self.at.saturating_add(from),
            len,
            ..self
        }
    }

    /// Whether the two hold the same bits.
    // Nearly every two runs that are compared are short or differ in their first
    // word, as a pattern's prefix does, so that word is asked first.
    #[inline]
    pub(crate) fn same(self, b: Opened<'_>) -> bool {
        if self.len != b.len {
            return false;
        }
        match self.len {
            0 => true,
            n @ 1..=64 => (self.first() ^ b.first()) >> 64u64.abs_diff(n) == 0,
            65.. => {
                self.first() == b.first()
                    && match (self.in_place(), b.in_place()) {
                        (Some(x), Some(y)) => same_bits(x, y, self.len),
                        (None, _) | (_, None) => self.same_rest(b),
                    }
            }
        }
    }

    /// The first 64 bits, the first one highest. Those past the end are whatever
    /// the owner has there.
    #[inline]
    fn first(self) -> u64 {
        self.bits_at(0)
    }

    /// The 64 bits from bit `i`, as [`Self::first`] has them.
    #[inline]
    fn bits_at(self, i: u64) -> u64 {
        let at = self.at.saturating_add(i);
        let (i, s) = (at / 64, at % 64);
        let hi = self.owner_word(i).swap_bytes();
        if s == 0 {
            return hi;
        }
        let lo = self.owner_word(i.saturating_add(1)).swap_bytes();
        hi << s | lo >> 64u64.abs_diff(s)
    }

    /// [`Self::same`] of two of one length that start with the same word.
    #[inline(never)]
    fn same_rest(self, b: Opened<'_>) -> bool {
        (1..self.len.div_ceil(64)).all(|k| self.word(k) == b.word(k))
    }

    /// The bits, eight bytes to a word with the first byte lowest, as an owner
    /// has them, and zeros behind them in the last.
    pub(crate) fn words(self) -> impl Iterator<Item = u64> {
        (0..self.len.div_ceil(64)).map(move |k| self.word(k))
    }

    /// The owner's words that the bits are in, when they start on one. The last may
    /// have more bits than these.
    fn in_place(self) -> Option<&'h [u64]> {
        if !self.at.is_multiple_of(64) {
            return None;
        }
        let words = self.data.get(1..)?.get(to_usize(self.at / 64)..)?;
        words.get(..to_usize(self.len.div_ceil(64)))
    }

    /// Word `k` of [`Self::words`].
    fn word(self, k: u64) -> u64 {
        let start = k.saturating_mul(64);
        let at = self.at.saturating_add(start);
        let (i, s) = (at / 64, at % 64);
        // The word may straddle two of the owner's. Bits run from a byte's highest
        // down, so they are in order in a word whose first byte is highest.
        let hi = self.owner_word(i).swap_bytes();
        let lo = self.owner_word(i.saturating_add(1)).swap_bytes();
        let word = (hi << s | (lo >> 1) >> 63u64.abs_diff(s)).swap_bytes();
        word & first_bits(self.len.saturating_sub(start))
    }

    /// Word `i` of the owner's bytes, or 0 past its end.
    fn owner_word(self, i: u64) -> u64 {
        let words = self.data.get(1..).unwrap_or_default();
        words.get(to_usize(i)).copied().unwrap_or(0)
    }
}

/// Whether `x` and `y`, which are as many words as `len` bits are in, have the same
/// ones.
fn same_bits(x: &[u64], y: &[u64], len: u64) -> bool {
    match (x.split_last(), y.split_last()) {
        (Some((x, xs)), Some((y, ys))) => {
            let before = (xs.len() as u64).saturating_mul(64);
            (x ^ y) & first_bits(len.saturating_sub(before)) == 0 && xs == ys
        }
        (None, _) | (_, None) => x.len() == y.len(),
    }
}

/// The first `n` bits of a word of bytes, which are all of it from 64 on.
fn first_bits(n: u64) -> u64 {
    match n {
        0..64 => (!(u64::MAX >> n)).swap_bytes(),
        64.. => u64::MAX,
    }
}

/// Word `k` of `b`'s bytes, little-endian. That is bytes `8k` to `8k + 7`,
/// with the first in the lowest bits. It is `None` when it runs past `b`'s
/// end. When `b` starts on a word of its owner, as a whole binary does, this
/// is that word unchanged, so a JSON tape (`json.rs`) reads a node without
/// copying the tape.
pub(crate) fn word(heap: &Heap, b: Bits, k: u64) -> Option<u64> {
    let end = k.checked_add(1)?.checked_mul(64)?;
    if end > b.len {
        return None;
    }
    if b.at.is_multiple_of(64) {
        let at = usize::try_from((b.at / 64).checked_add(k)?).ok()?;
        return data(heap, b.owner).get(1..)?.get(at).copied();
    }
    Some(opened(heap, b).word(k))
}

/// Bytes `from` to `from + n` of `b`, or `None` when they run past its end.
pub(crate) fn byte_range(heap: &Heap, b: Bits, from: u64, n: u64) -> Option<Cow<'_, [u8]>> {
    let end = from.checked_add(n)?.checked_mul(8)?;
    if end > b.len {
        return None;
    }
    let part = opened(heap, b).part(from.checked_mul(8)?, n.checked_mul(8)?);
    Some(part.bytes())
}

/// Up to `n` whole bytes of `b` from byte `from`, fewer where it ends first.
pub(crate) fn bytes_from(heap: &Heap, b: Bits, from: u64, n: u64) -> Cow<'_, [u8]> {
    // Bit positions, clamped to the last whole byte's end.
    let whole = whole_bits(b.len);
    let start = from.saturating_mul(8).min(whole);
    let end = from.saturating_add(n).saturating_mul(8).min(whole);
    let part = opened(heap, b).part(start, end.saturating_sub(start));
    part.bytes()
}

/// `b` as whole bytes, the last one padded with zero bits.
pub(crate) fn bytes(heap: &Heap, b: Bits) -> Cow<'_, [u8]> {
    opened(heap, b).bytes()
}

/// Where the last whole byte of `len` bits ends, in bits.
fn whole_bits(len: u64) -> u64 {
    len & !7
}

/// Whether `b` holds `prefix` from bit `at`.
pub(crate) fn has_at(b: Opened<'_>, at: u64, prefix: Opened<'_>) -> bool {
    let end = at.checked_add(prefix.len);
    end.is_some_and(|end| end <= b.len) && b.part(at, prefix.len).same(prefix)
}

/// An owner that an instruction was given the last reference to, so nothing else can see what
/// is done to it. A slice of it would hold it too. Only [`sole`] makes one, and nothing
/// writes behind a finished owner without one.
pub(crate) struct Sole(Cell);

/// `given`, when it is an owner that nothing else holds.
#[inline(always)]
pub(crate) fn sole(heap: &Heap, given: &Given) -> Option<Sole> {
    let cell = given.value().as_cell()?;
    heap.is_alone(cell, Kind::Binary).then_some(Sole(cell))
}

/// [`sole`], when it is in a box.
#[inline(always)]
pub(crate) fn sole_in_box(heap: &Heap, given: &Given) -> Option<Sole> {
    let cell = given.value().as_cell()?;
    heap.is_alone_in_box(cell, Kind::Binary)
        .then_some(Sole(cell))
}

/// What came of a [`Sole::push`].
pub(crate) enum Behind {
    Put,
    /// Nothing has changed, because there is no room or what was to go there is no binary.
    Not,
    /// Nothing has changed. A [`Sole::append`] may put it there.
    More(Sole),
}

impl Sole {
    /// Put the bits `more` behind it, when they are no more than a word, this one is in the
    /// arena and there is room.
    #[inline(always)]
    pub(crate) fn push(self, heap: &mut Heap, more: Value) -> Behind {
        let Some(more) = open(heap, more) else {
            return Behind::Not;
        };
        let (len, word) = match more.len {
            0 => return Behind::Put,
            len @ 1..=64 => (len, Some(more.word(0))),
            len @ 65.. => (len, None),
        };
        // A long one has none here.
        let Some((now, words)) = heap.short_mut(self.0).split_first_mut() else {
            return Behind::More(self);
        };
        let end = now.wrapping_add(len);
        if end.div_ceil(64) > words.len() as u64 {
            return Behind::Not;
        }
        let Some(word) = word else {
            return Behind::More(self);
        };
        if put_behind(words, *now, word, len).is_none() {
            return Behind::Not;
        }
        *now = end;
        Behind::Put
    }

    /// Put the bits `more` behind it, when there is room for them or its box can be made longer,
    /// and say whether they are there. When they are not, nothing that can be read has changed.
    #[inline(never)]
    pub(crate) fn append(self, heap: &mut Heap, more: Value) -> bool {
        let put = match self.put(heap, more) {
            Some(()) => Some(()),
            None => self.put_in_more(heap, more),
        };
        put.is_some()
    }

    /// [`Self::put`], where there is no room yet.
    #[cold]
    #[inline(never)]
    fn put_in_more(&self, heap: &mut Heap, more: Value) -> Option<()> {
        let len = self.len_behind(heap, more)?;
        self.make_room(heap, len)?;
        self.put(heap, more)
    }

    /// Put the first `len` bits of `word` behind it, one at least and no more than there are, when there is
    /// room for them or its box can be made longer, and say whether they are there. There are zeros behind
    /// them in `word`.
    #[inline(always)]
    pub(crate) fn push_word(self, heap: &mut Heap, word: u64, len: u64) -> bool {
        let put = put_word(heap.short_mut(self.0), word, len);
        put.is_some() || self.push_long(heap, word, len)
    }

    /// [`Self::push_word`] of one in a box.
    #[inline(never)]
    fn push_long(self, heap: &mut Heap, word: u64, len: u64) -> bool {
        self.make_room(heap, len).is_some() && put_word(heap.data_mut(self.0), word, len).is_some()
    }

    /// Put all of `parts` behind it, when it is in a box and there is room for them, and say
    /// whether they are there.
    pub(crate) fn extend(
        self,
        heap: &mut Heap,
        parts: impl Iterator<Item = Value> + Clone,
    ) -> Result<bool, Fault> {
        let mut len = 0u64;
        for v in parts.clone() {
            match self.len_behind(heap, v) {
                Some(more) => len = len.saturating_add(more),
                None => return Ok(false),
            }
        }
        if self.make_room(heap, len).is_none() {
            return Ok(false);
        }
        for v in parts {
            self.put(heap, v).ok_or(Fault::DeadCell)?;
        }
        Ok(true)
    }

    /// How many bits `more` has, when that is a binary which can go behind this one. Only this one
    /// itself cannot, and that is asked before its box is made longer.
    #[inline(always)]
    fn len_behind(&self, heap: &Heap, more: Value) -> Option<u64> {
        let Bits { owner, len, .. } = bits(heap, more)?;
        (owner.as_cell() != Some(self.0)).then_some(len)
    }

    /// Make room for `len` bits behind it, when it is in a box.
    fn make_room(&self, heap: &mut Heap, len: u64) -> Option<()> {
        let end = heap.binary_data(self.0).first()?.saturating_add(len);
        let n = to_usize(end.div_ceil(64)).saturating_add(1);
        heap.make_room(self.0, n).then_some(())
    }

    #[inline(always)]
    fn put(&self, heap: &mut Heap, more: Value) -> Option<()> {
        let Bits { owner, at, len } = bits(heap, more)?;
        let (data, to) = heap.pair(owner, self.0)?;
        let (now, words) = to.split_first_mut()?;
        let end = now.checked_add(len)?;
        // The word that it ends in now has zeros behind it already.
        let new = to_usize(now.div_ceil(64))..to_usize(end.div_ceil(64));
        words.get_mut(new)?.fill(0);
        // This cannot fail any more. The room is there, and `data` has the bits it says.
        let mut out = Out { words, len: *now };
        out.put(Opened { data, at, len })?;
        *now = end;
        Some(())
    }
}

/// [`Sole::push_word`] of an owner whose words are `owner`, its length first.
#[inline(always)]
fn put_word(owner: &mut [u64], word: u64, len: u64) -> Option<()> {
    let (now, words) = owner.split_first_mut()?;
    put_behind(words, *now, word, len)?;
    *now = now.wrapping_add(len);
    Some(())
}

/// Put the `len` bits of `word`, one at least and with zeros behind them, at bit `at` of
/// `words`, where an owner ends. It is `None`, and nothing has changed, when there is no room.
#[inline(always)]
fn put_behind(words: &mut [u64], at: u64, word: u64, len: u64) -> Option<()> {
    let end = at.wrapping_add(len);
    let (used, word) = (at % 64, word.swap_bytes());
    match words.get_mut(to_usize(at / 64)..to_usize(end.div_ceil(64)))? {
        // The word that the bits end in has zeros behind them. One that they do not reach yet
        // may have anything.
        [last] if used > 0 => *last |= (word >> used).swap_bytes(),
        [first] => *first = word.swap_bytes(),
        [last, next] => {
            *last |= (word >> used).swap_bytes();
            *next = (word << (64u64.wrapping_sub(used) & 63)).swap_bytes();
        }
        _ => return None,
    }
    Some(())
}

/// All of `parts`, one after another, as a new owner.
#[inline]
pub(crate) fn join(heap: &mut Heap, parts: &[Bits]) -> Result<Cell, Fault> {
    let mut len = 0u64;
    for p in parts {
        len = len.checked_add(p.len).ok_or(Fault::Full)?;
    }
    joined(heap, len, |heap, out| {
        for p in parts {
            out.put(opened(heap, *p))?;
        }
        Some(())
    })
}

/// A new owner of the `len` bits that `write` puts.
#[inline(always)]
fn joined(
    heap: &mut Heap,
    len: u64,
    write: impl FnOnce(&Heap, &mut Out<'_>) -> Option<()>,
) -> Result<Cell, Fault> {
    let n = to_usize(len.div_ceil(64)).saturating_add(1);
    let write = |heap: &Heap, words: &mut [u64]| {
        let mut out = Out { words, len: 0 };
        write(heap, &mut out)?;
        (out.len == len).then_some(())
    };
    if let 1..=64 = len {
        let mut word = [0];
        write(heap, &mut word).ok_or(Fault::DeadCell)?;
        let [word] = word;
        return owner(heap, &[len, word]);
    }
    heap.written(Kind::Binary, len, n, write)
}

/// The binaries of `array`, one after another. Where an owner is all of it, it is that one,
/// and the caller has a reference to it. A slice is copied, so that what is put together
/// holds nothing of what it was cut from.
pub(crate) fn concat(heap: &mut Heap, array: Stored) -> Result<Value, Stop> {
    let (mut len, mut last) = (0u64, None);
    let found = array::runs(heap, array, |run| {
        for v in run.iter().copied().map(Value::from_bits) {
            let b = bits(heap, v).ok_or_else(|| Stop::broken(Broken::NotBinary(v.view())))?;
            if b.len > 0 || last.is_none() {
                last = Some((v, b.len));
                len = len.saturating_add(b.len);
            }
        }
        Ok::<(), Stop>(())
    })?;
    if found < array.len(heap) {
        return Err(Stop::broken(Broken::NoArrayElement { index: found }));
    }
    if let Some((v, n)) = last
        && n == len
        && !v.as_cell().is_some_and(|c| heap.is(c, Kind::BinarySlice))
    {
        return Ok(heap.own(v)?);
    }
    let cell = joined(heap, len, |heap, out| {
        let found = array::runs(heap, array, |run| {
            for v in run.iter().copied().map(Value::from_bits) {
                out.put(open(heap, v).ok_or(())?).ok_or(())?;
            }
            Ok::<(), ()>(())
        });
        found.ok().map(drop)
    });
    Ok(Value::cell(cell.map_err(fault)?))
}

/// The bits of a binary that is being made, as an owner has them, and how many of them are
/// there. Behind those are zeros.
struct Out<'w> {
    words: &'w mut [u64],
    len: u64,
}

impl Out<'_> {
    /// Put `part` on the end. It is `None` when there is no room.
    #[inline]
    fn put(&mut self, part: Opened<'_>) -> Option<()> {
        match part.len {
            0 => return Some(()),
            1..=64 => self.put_word(self.len, part.word(0), part.len)?,
            // To copy bytes is a call, and only worth it for a few words.
            65.. if part.at.is_multiple_of(8) && self.len.is_multiple_of(8) => {
                self.put_bytes(part)?;
            }
            65.. => {
                let mut at = self.len;
                for word in part.words() {
                    let left = self.len.saturating_add(part.len).saturating_sub(at);
                    self.put_word(at, word, left.min(64))?;
                    at = at.saturating_add(64);
                }
            }
        }
        self.len = self.len.saturating_add(part.len);
        Some(())
    }

    /// Put the first `len` bits of `word`, which has zeros behind them, at bit `at`.
    #[inline(always)]
    fn put_word(&mut self, at: u64, word: u64, len: u64) -> Option<()> {
        let (i, s) = (to_usize(at / 64), at % 64);
        // Bits run from a byte's highest down, so they are in order in a word whose first
        // byte is highest.
        let word = word.swap_bytes();
        *self.words.get_mut(i)? |= (word >> s).swap_bytes();
        if s.saturating_add(len) > 64 {
            *self.words.get_mut(i.wrapping_add(1))? |= (word << 64u64.abs_diff(s)).swap_bytes();
        }
        Some(())
    }

    /// Put `part`, which starts on a byte, on the end, which is one too.
    #[inline(never)]
    fn put_bytes(&mut self, part: Opened<'_>) -> Option<()> {
        let n = to_usize(part.len.div_ceil(8));
        let from: &[u8] = bytemuck::must_cast_slice(part.data.get(1..)?);
        let from = from.get(to_usize(part.at / 8)..)?.get(..n)?;
        let to: &mut [u8] = bytemuck::must_cast_slice_mut(self.words);
        let to = to.get_mut(to_usize(self.len / 8)..)?.get_mut(..n)?;
        to.copy_from_slice(from);
        // The bits behind the last of a byte that is not whole are the owner's.
        if let (rem @ 1.., Some(last)) = (part.len % 8, to.last_mut()) {
            *last &= !(0xFF >> rem);
        }
        Some(())
    }
}

/// What [`of_int`] makes a binary of, as bytes, for an Int of any size.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "Int arithmetic grows instead of overflowing, and the modulus is at least 1"
)]
pub(crate) fn from_int(n: &BigInt, width: u64) -> Vec<u8> {
    let bytes = to_usize(width.div_ceil(8));
    if bytes == 0 {
        return Vec::new();
    }
    let modulus = BigInt::from(1) << width;
    // `%` keeps the dividend's sign, so add the modulus back to land in
    // `0 .. 2^width`.
    let low = ((n % &modulus) + &modulus) % &modulus;
    // The zero bits after the value that fill its last byte.
    let pad = 8u64.abs_diff(width % 8) % 8;
    let (_, be) = (low << pad).to_bytes_be();
    let mut out = vec![0u8; bytes];
    let start = bytes.saturating_sub(be.len());
    for (o, b) in out.iter_mut().skip(start).zip(be) {
        *o = b;
    }
    out
}

/// The `width` bits of `v` from bit `at`, when it is a binary that has them and they are a
/// small Int.
#[inline(always)]
pub(crate) fn small_uint(heap: &Heap, v: Value, at: Value, width: Value) -> Option<Value> {
    let at = u64::try_from(at.small_int()?).ok()?;
    let width = u64::try_from(width.small_int()?).ok()?;
    let b = open(heap, v)?;
    // Neither is near the end of what a word counts.
    if width > 50 || width == 0 || at.wrapping_add(width) > b.len {
        return None;
    }
    let n = b.bits_at(at) >> 64u64.abs_diff(width);
    i64::try_from(n).ok().and_then(Value::int)
}

/// The low `width` bits of `n` as a word of an owner, of which there is one at least and no more than 64.
#[inline(always)]
pub(crate) fn int_word(n: i64, width: u64) -> u64 {
    (n.cast_unsigned() << (64u64.abs_diff(width) & 63)).swap_bytes()
}

/// A new owner of the low `width` bits of `n`, most significant first. A negative `n` is
/// written as its two's complement, extended as far as `width` asks, so
/// `<<-1:size(12)>>` is twelve ones.
pub(crate) fn of_int(heap: &mut Heap, n: i64, width: u64) -> Result<Cell, Fault> {
    let low = n.cast_unsigned();
    match width {
        0 => owner(heap, &[0]),
        1..=64 => owner(heap, &[width, int_word(n, width)]),
        65..=MAX_BITS => joined(heap, width, |_, out| {
            let before = width.abs_diff(64);
            if n < 0 {
                (0..before).step_by(64).try_for_each(|at| {
                    let left = before.abs_diff(at);
                    out.put_word(at, first_bits(left), left.min(64))
                })?;
            }
            out.put_word(before, low.swap_bytes(), 64)?;
            out.len = width;
            Some(())
        }),
        _ => Err(Fault::Full),
    }
}

/// An unsigned Int that was read from a binary.
pub(crate) enum Uint {
    Word(u64),
    Big(BigInt),
}

/// The `width` bits of `b` from bit `at`, which are inside it, most significant bit first.
#[inline]
pub(crate) fn read_uint(b: Opened<'_>, at: u64, width: u64) -> Uint {
    match width {
        0 => Uint::Word(0),
        1..=64 => Uint::Word(b.bits_at(at) >> 64u64.abs_diff(width)),
        65.. => Uint::Big(read_wide(b.part(at, width))),
    }
}

/// [`read_uint`] of all of `b`.
#[inline(never)]
fn read_wide(b: Opened<'_>) -> BigInt {
    let n = BigInt::from_bytes_be(Sign::Plus, &b.bytes());
    // The zero bits that fill the last byte are no part of it.
    let pad = 8u64.abs_diff(b.len % 8) % 8;
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "an Int is exact when it is shifted down"
    )]
    let n = n >> pad;
    n
}

/// The UTF-8 code point at bit `at` of `b`, and how many bits it took, or
/// `None` when no valid one starts there.
pub(crate) fn read_utf8(b: Opened<'_>, at: u64) -> Option<(u32, u64)> {
    let [bytes @ .., _, _, _, _] = b.bits_at(at).to_be_bytes();
    let [b0, ..] = bytes;
    let n: u64 = if b0 < 0x80 {
        1
    } else if b0 >> 5 == 0b110 {
        2
    } else if b0 >> 4 == 0b1110 {
        3
    } else if b0 >> 3 == 0b11110 {
        4
    } else {
        return None;
    };
    let bits = n.checked_mul(8)?;
    if at.checked_add(bits)? > b.len {
        return None;
    }
    let c = std::str::from_utf8(bytes.get(..to_usize(n))?).ok()?;
    Some((u32::from(c.chars().next()?), bits))
}

/// How a binary shows, like `<<1, 2, 3>>`. A last byte that is not whole
/// shows as `5:size(3)`.
pub(crate) fn text(heap: &Heap, b: Bits) -> String {
    let all = opened(heap, b).bytes();
    let rem = b.len % 8;
    let whole = to_usize(b.len / 8);
    let mut parts: Vec<String> = all.iter().take(whole).map(u8::to_string).collect();
    if let (1.., Some(last)) = (rem, all.get(whole)) {
        let last = last >> 8u64.abs_diff(rem);
        parts.push(format!("{last}:size({rem})"));
    }
    format!("<<{}>>", parts.join(", "))
}

/// A new string of the bytes of `v`, which is a binary of whole bytes that are UTF-8, or
/// `None` when it is not.
pub(crate) fn to_string(heap: &mut Heap, v: Value) -> Result<Option<Cell>, Stop> {
    let b = open(heap, v).ok_or_else(|| Stop::broken(Broken::NotBinary(v.view())))?;
    if !b.len.is_multiple_of(8) || std::str::from_utf8(&b.bytes()).is_err() {
        return Ok(None);
    }
    let len = to_usize(b.len / 8);
    let made = match len {
        0 => heap.string_of(0, []),
        1..=8 => heap.string_of(len, [b.word(0)]),
        9..=16 => heap.string_of(len, [b.word(0), b.word(1)]),
        17.. => heap.written_string(len, |heap, words| Out { words, len: 0 }.put(open(heap, v)?)),
    };
    made.map(Some).map_err(fault)
}

/// A new owner of the bytes of the string `v`.
pub(crate) fn of_string(heap: &mut Heap, v: Value) -> Result<Cell, Stop> {
    let text = text::of(heap, v).ok_or_else(|| Stop::broken(Broken::NotString(v.view())))?;
    let len = bit_len(text.len()).ok_or(Stop::HeapFull)?;
    let made = match *text.words() {
        [] => owner(heap, &[0]),
        [a] => owner(heap, &[len, a]),
        [a, b] => owner(heap, &[len, a, b]),
        [_, _, _, ..] => {
            let n = text.words().len().saturating_add(1);
            heap.written(Kind::Binary, len, n, |heap, words| {
                let from = text::of(heap, v)?.words();
                words.get_mut(..from.len())?.copy_from_slice(from);
                Some(())
            })
        }
    };
    made.map_err(fault)
}

/// A new owner of the whole bytes of `v`, its letters of ASCII in lower case.
pub(crate) fn to_ascii_lower(heap: &mut Heap, v: Value) -> Result<Cell, Stop> {
    let b = open(heap, v).ok_or_else(|| Stop::broken(Broken::NotBinary(v.view())))?;
    let made = joined(heap, b.whole().len, |heap, out| {
        out.put(open(heap, v)?.whole())?;
        bytemuck::must_cast_slice_mut::<u64, u8>(out.words).make_ascii_lowercase();
        Some(())
    });
    made.map_err(fault)
}

#[cfg(test)]
mod tests;
