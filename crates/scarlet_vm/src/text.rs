//! A string, as everything that reads one sees it.
//!
//! A string is a cell in the process's heap or a literal of the loaded program
//! ([`crate::frozen`]). Both have its length in bytes in their first word, then
//! its bytes, eight to a word with the first lowest, and zeros after them in the
//! last word. [`of`] gives either, and [`of_literal`] gives a literal to what has
//! one in hand and no value.
//!
//! A cell may have more words than its string has bytes for (`rounded` and `grown` in
//! `heap.rs`). Those are spare and may hold anything, so a reader goes by the length
//! and never by the cell's size. [`Text`] has only the words that the bytes are in.
//!
//! The heap makes every string: [`Heap::string`] from bytes that are somewhere else,
//! and [`piece`] from those of another string.

use std::ops::Range;
use std::str::Utf8Error;

use smallvec::SmallVec;
use unicode_segmentation::UnicodeSegmentation;

use crate::digits::Digits;
use crate::frame::Given;
use crate::frozen::{Frozen, Lit, LitKind};
use crate::heap::{Cell, Fault, Heap, Kind};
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

/// Whether the string `cell` has the words its bytes are in, with zeros behind them in the
/// last.
pub(crate) fn audit(heap: &Heap, cell: Cell) -> bool {
    of_cell(heap, cell).is_some_and(|text| {
        let last = text.words.last().copied().unwrap_or(0);
        let used = text.len % 8;
        used == 0 || last >> (used << 3) == 0
    })
}

/// Where pieces of a string are in it, in bytes.
pub(crate) type Cuts = SmallVec<[Range<usize>; 16]>;

/// Put `piece` behind `cuts`. When the system has no room for it the heap is full.
#[inline]
fn cut(cuts: &mut Cuts, piece: Range<usize>) -> Result<(), Fault> {
    if cuts.len() == cuts.capacity() {
        cuts.try_reserve(1).map_err(|_| Fault::Full)?;
    }
    cuts.push(piece);
    Ok(())
}

/// The bytes `at` of the string `v`, as a string that the caller has a reference to.
/// All of them are `v`.
#[inline]
pub(crate) fn piece(heap: &mut Heap, v: Value, at: Range<usize>) -> Result<Value, Fault> {
    // The caller cut `at` from `v`. If `v` has no such bytes now, its cell was freed since.
    let text = of(heap, v).ok_or(Fault::DeadCell)?;
    if at.end > text.len {
        return Err(Fault::DeadCell);
    }
    let len = at.len();
    let made = match len {
        _ if len == text.len => return Ok(heap.own(v)?),
        0 => heap.string_of(0, []),
        1..=8 => heap.string_of(len, [text.word(at.start, len)]),
        9..=16 => {
            let rest = text.word(at.start.wrapping_add(8), len.wrapping_sub(8));
            heap.string_of(len, [text.word(at.start, 8), rest])
        }
        17.. => long_piece(heap, v, at),
    };
    made.map(Value::cell)
}

/// [`piece`] of more than two words.
#[inline(never)]
fn long_piece(heap: &mut Heap, v: Value, at: Range<usize>) -> Result<Cell, Fault> {
    let cell = heap.write_string(at.len(), |_| Some(()))?;
    match copy_piece(heap, v, at, cell) {
        Some(()) => Ok(cell),
        None => Err(heap.unwritten(cell)),
    }
}

/// Put the bytes `at` of the string `v` at the start of the string `cell`.
#[inline]
fn copy_piece(heap: &mut Heap, v: Value, at: Range<usize>, cell: Cell) -> Option<()> {
    let (from, to) = heap.pair(v, cell)?;
    let from = Text::at(from)?.bytes().get(at)?;
    copy(from, bytemuck::must_cast_slice_mut(to.get_mut(1..)?))
}

/// Put the string `v` in the string `cell`, from byte `at` on, and give the byte behind it.
/// It is `None` when there is no room, or either is no string.
#[inline]
pub(crate) fn put(heap: &mut Heap, v: Value, cell: Cell, at: usize) -> Option<usize> {
    let (from, to) = heap.pair(v, cell)?;
    Text::at(from)?.write(to, at)
}

/// [`put`] of a number.
#[inline]
pub(crate) fn put_digits(heap: &mut Heap, n: &Digits, cell: Cell, at: usize) -> Option<usize> {
    let text = Text {
        len: n.bytes().len(),
        words: n.words(),
    };
    text.write(heap.data_mut(cell), at)
}

/// [`put`] of some bytes.
pub(crate) fn put_bytes(heap: &mut Heap, text: &[u8], cell: Cell, at: usize) -> Option<usize> {
    let room: &mut [u8] = bytemuck::must_cast_slice_mut(heap.data_mut(cell).get_mut(1..)?);
    copy(text, room.get_mut(at..)?)?;
    Some(at.wrapping_add(text.len()))
}

/// The length of the string `v` and its one word, when it is a literal or has one word.
#[inline(always)]
fn short(heap: &Heap, v: Value) -> Option<[u64; 2]> {
    match v.as_literal_string() {
        Some(lit) => heap.frozen().start(lit).copied(),
        None => heap.chunk(v.as_cell()?, Kind::String).copied(),
    }
}

/// The strings `given` and `more` as one, when `more` has no more than eight bytes. They go behind
/// `given` where that is, when nothing else holds it and there is room. Otherwise it has no more than
/// eight either, and the two go in the space of a freed cell. It is `None`, and nothing has changed,
/// when it is not like that.
// It makes no calls.
#[inline(always)]
pub(crate) fn join_near(heap: &mut Heap, given: &Given, more: Value) -> Option<Value> {
    let first = given.value();
    let [len, word] = short(heap, more)?;
    if len.wrapping_sub(1) >= 8 {
        return (len == 0 && is(heap, first)).then_some(first);
    }
    let cell = first.as_cell();
    if let Some(cell) = cell {
        if let Some([now, text]) = heap.chunk_alone_mut(cell, Kind::String) {
            // One with no bytes may have anything in the word.
            if now.wrapping_sub(1) < 8u64.wrapping_sub(len) {
                *text |= word << (*now << 3 & 63);
                *now = now.wrapping_add(len);
                heap.count_grown();
                return Some(first);
            }
        } else if heap.append_word(cell, word, to_usize(len)) {
            return Some(first);
        }
    }
    let [now, text] = short(heap, first)?;
    if now == 0 && cell.is_none() {
        let held = more.as_cell().is_none_or(|more| heap.count_up(more));
        return held.then_some(more);
    }
    if now.wrapping_sub(1) >= 8 || cell.is_some_and(|cell| !heap.can_release_near(cell)) {
        return None;
    }
    let end = now.wrapping_add(len);
    let used = now << 3;
    let made = match end {
        ..=8 => heap.string_in_freed([end, text | word << (used & 63)]),
        _ if now == 8 => heap.string_in_freed([end, text, word]),
        _ => {
            let rest = word >> (64u64.wrapping_sub(used) & 63);
            heap.string_in_freed([end, text | word << (used & 63), rest])
        }
    }?;
    if let Some(cell) = cell {
        heap.release_near(cell);
    }
    Some(Value::cell(made))
}

/// A string that an instruction was given the last reference to, so nothing else can see
/// what is done to it. Only [`sole`] makes one, and what is put behind a string that is made
/// goes through one, or through [`join_near`], which asks the same of what it is given.
pub(crate) struct Sole(Cell);

/// `given`, when it is a string that nothing else holds.
#[inline(always)]
pub(crate) fn sole(heap: &Heap, given: &Given) -> Option<Sole> {
    let cell = given.value().as_cell()?;
    heap.is_alone(cell, Kind::String).then_some(Sole(cell))
}

/// [`sole`], when it is in a box.
#[inline(always)]
pub(crate) fn sole_in_box(heap: &Heap, given: &Given) -> Option<Sole> {
    let cell = given.value().as_cell()?;
    heap.is_alone_in_box(cell, Kind::String)
        .then_some(Sole(cell))
}

impl Sole {
    /// Whether `more` may go behind it where it is, when that is a string: it has room, or it is in a
    /// box.
    #[inline(always)]
    pub(crate) fn may_grow(&self, heap: &Heap, more: Value) -> bool {
        // One in a box has none here.
        let Some((now, words)) = heap.short(self.0).split_first() else {
            return true;
        };
        of(heap, more).is_some_and(|more| {
            let end = to_usize(*now).saturating_add(more.len);
            end.div_ceil(8) <= words.len()
        })
    }

    /// Put the string `more` behind it, when there is room for it or its box can be made longer,
    /// and say whether it is there. When it is not, nothing that can be read has changed.
    #[inline]
    pub(crate) fn append(&self, heap: &mut Heap, more: Value) -> bool {
        if !is(heap, more) {
            return false;
        }
        let put = match self.put(heap, more) {
            Some(len) => Some(len),
            None => self.put_in_more(heap, more),
        };
        if put.is_some_and(|len| len > 0) {
            heap.count_grown();
        }
        put.is_some()
    }

    /// [`Self::put`], where there is no room yet.
    #[cold]
    #[inline(never)]
    fn put_in_more(&self, heap: &mut Heap, more: Value) -> Option<usize> {
        if more.as_cell() == Some(self.0) {
            return None;
        }
        let len = of(heap, more)?.len;
        let end = self.len(heap)?.saturating_add(len);
        self.make_room(heap, end)
            .then(|| self.put(heap, more))
            .flatten()
    }

    /// [`Self::append`] where there is room, which counts nothing and gives how many bytes are
    /// put.
    #[inline(always)]
    fn put(&self, heap: &mut Heap, more: Value) -> Option<usize> {
        let (from, to) = heap.pair(more, self.0)?;
        let text = Text::at(from)?;
        let (now, words) = to.split_first_mut()?;
        let at = to_usize(*now);
        let end = at.saturating_add(text.len);
        // The word that it ends in now has zeros behind it already.
        let new = words.get_mut(at.div_ceil(8)..end.div_ceil(8))?;
        if let Some(last) = new.last_mut() {
            *last = 0;
        }
        text.write(to, at)?;
        *to.first_mut()? = end as u64;
        Some(text.len)
    }

    /// Make it `len` bytes long, when its words are in a box and that has room or can be made
    /// longer, and say whether it is. `fill` is given its cell and the byte behind it, puts the
    /// rest there and gives the byte behind that.
    pub(crate) fn extend(
        self,
        heap: &mut Heap,
        len: usize,
        fill: impl FnOnce(&mut Heap, Cell, usize) -> Option<usize>,
    ) -> Result<bool, Fault> {
        let at = self.len(heap).ok_or(Fault::DeadCell)?;
        if !self.make_room(heap, len) {
            return Ok(false);
        }
        let words = heap.data_mut(self.0).get_mut(1..).unwrap_or_default();
        // The word that it ends in now has zeros behind it already.
        let new = words.get_mut(at.div_ceil(8)..len.div_ceil(8));
        if let Some(last) = new.and_then(<[u64]>::last_mut) {
            *last = 0;
        }
        match (fill(heap, self.0, at), heap.data_mut(self.0).first_mut()) {
            (Some(end), Some(now)) if end == len => *now = end as u64,
            (Some(_) | None, _) => return Err(Fault::DeadCell),
        }
        if len > at {
            heap.count_grown();
        }
        Ok(true)
    }

    /// How many bytes it has.
    pub(crate) fn len(&self, heap: &Heap) -> Option<usize> {
        heap.data(self.0).first().map(|len| to_usize(*len))
    }

    /// Make room for it to have `len` bytes, when it is in a box, and say whether it has.
    fn make_room(&self, heap: &mut Heap, len: usize) -> bool {
        heap.make_room(self.0, len.div_ceil(8).saturating_add(1))
    }
}

/// Put the `len` bytes of `word`, one at least and with zeros behind them, at byte `at` of
/// `words`, where a string ends. It is `None`, and nothing has changed, when there is no room.
#[inline(always)]
pub(crate) fn put_word(words: &mut [u64], at: usize, word: u64, len: usize) -> Option<()> {
    let end = at.wrapping_add(len);
    let used = (at % 8) << 3;
    match words.get_mut(at / 8..end.div_ceil(8))? {
        // The word that the string ends in has zeros behind it. One that it does not reach yet
        // may have anything.
        [last] if used > 0 => *last |= word << used,
        [first] => *first = word,
        [last, next] => {
            *last |= word << used;
            *next = word >> (64usize.wrapping_sub(used) & 63);
        }
        _ => return None,
    }
    Some(())
}

/// The bytes of a string that is being made, and how many of them are there. Behind those are
/// zeros. Every method gives `None` when there is no room.
pub(crate) struct Out<'w> {
    bytes: &'w mut [u8],
    len: usize,
}

impl<'w> Out<'w> {
    /// None of the string whose bytes will be in `words`, which are zeros.
    #[inline(always)]
    pub(crate) fn new(words: &'w mut [u64]) -> Out<'w> {
        let bytes = bytemuck::must_cast_slice_mut(words);
        Out { bytes, len: 0 }
    }

    /// Put `text` on the end.
    #[inline(always)]
    pub(crate) fn put(&mut self, text: Text<'_>) -> Option<()> {
        match *text.words {
            [] => Some(()),
            [word] => self.put_word(word, text.len),
            [a, b] => {
                self.put_word(a, 8)?;
                self.put_word(b, text.len.wrapping_sub(8))
            }
            [_, _, _, ..] => self.put_bytes(text.bytes()),
        }
    }

    /// Put the bytes `at` of `text` on the end.
    #[inline(always)]
    pub(crate) fn put_piece(&mut self, text: Text<'_>, at: Range<usize>) -> Option<()> {
        match at.len() {
            0 => Some(()),
            len @ 1..=8 => self.put_word(text.word(at.start, len), len),
            len @ 9..=16 => {
                self.put_word(text.word(at.start, 8), 8)?;
                let rest = len.wrapping_sub(8);
                self.put_word(text.word(at.start.wrapping_add(8), rest), rest)
            }
            _ => self.put_bytes(text.bytes().get(at)?),
        }
    }

    /// Put `len` bytes on the end, which are no more than 8 and have zeros behind them in
    /// `word`.
    #[inline(always)]
    fn put_word(&mut self, word: u64, len: usize) -> Option<()> {
        let room = self.bytes.get_mut(self.len..)?;
        match room.first_chunk_mut() {
            // To copy exactly the bytes is a call, and costs more than a whole word. The
            // zeros are written over by what comes next.
            Some(to) => *to = word.to_le_bytes(),
            None => copy(word.to_le_bytes().get(..len)?, room)?,
        }
        self.len = self.len.wrapping_add(len);
        Some(())
    }

    /// That all `len` bytes of it are there, or `None`.
    #[inline(always)]
    pub(crate) fn whole(&self, len: usize) -> Option<()> {
        (self.len == len).then_some(())
    }

    #[inline(never)]
    fn put_bytes(&mut self, bytes: &[u8]) -> Option<()> {
        copy(bytes, self.bytes.get_mut(self.len..)?)?;
        self.len = self.len.wrapping_add(bytes.len());
        Some(())
    }
}

/// Put `from` at the start of `to`. It is `None` when there is no room.
#[inline]
pub(crate) fn copy(from: &[u8], to: &mut [u8]) -> Option<()> {
    to.get_mut(..from.len())?.copy_from_slice(from);
    Some(())
}

/// Whether `b` is a byte of white space. White space of several bytes has none that is.
fn is_space(b: u8) -> bool {
    matches!(b, b'\t'..=b'\r' | b' ')
}

/// Whether `b` is a byte of a character and not its first.
fn is_later(b: u8) -> bool {
    b & 0xC0 == 0x80
}

/// The extended grapheme clusters of `text`.
pub(crate) fn graphemes(text: &str, cuts: &mut Cuts) -> Result<(), Fault> {
    for (at, piece) in text.grapheme_indices(true) {
        cut(cuts, at..at.saturating_add(piece.len()))?;
    }
    Ok(())
}

/// The most places where a needle is tried one by one.
const MOST_TRIES: usize = 96;

/// A search that tries a needle at each place where it could start. `memmem` first works
/// out a search for a needle of more than 32 bytes, at about 75 instructions a byte. When
/// there are fewer places than the needle has bytes, and only a few, trying them all costs
/// less, even when the needle nearly matches at each.
#[derive(Clone, Copy)]
struct Tries<'t> {
    text: &'t [u8],
    needle: &'t [u8],
    first: u8,
    /// The bytes of `text` that `needle` could start on.
    starts: &'t [u8],
}

impl<'t> Tries<'t> {
    /// The search for `needle` in `text`, when it is the cheaper one.
    #[inline]
    fn of(text: &'t [u8], needle: &'t [u8]) -> Option<Tries<'t>> {
        let last = text.len().checked_sub(needle.len())?;
        if last >= needle.len().min(MOST_TRIES) {
            return None;
        }
        Some(Tries {
            text,
            needle,
            first: *needle.first()?,
            starts: text.get(..=last)?,
        })
    }

    /// The places to try, which have the needle's first byte.
    #[inline]
    fn places(self) -> impl Iterator<Item = usize> {
        memchr::memchr_iter(self.first, self.starts)
    }

    /// Whether the needle is at place `at`.
    #[inline]
    fn is_at(self, at: usize) -> bool {
        let rest = self.text.get(at..);
        rest.is_some_and(|rest| rest.starts_with(self.needle))
    }
}

/// The most bytes of a text that [`Near`] searches, for one byte and for more.
const NEAR_ONE: usize = 32;
const NEAR: usize = 64;

/// Every place where a needle of one to eight bytes is in a short text, front to back. It looks at a
/// whole word of the text at once, where a search that is made for long ones goes byte by byte or
/// has to be worked out first. `ONE` is whether the needle has one byte.
struct Near<'t, const ONE: bool> {
    text: Text<'t>,
    needle: u64,
    len: usize,
    /// The word of the text that is looked at, and the bytes of it that the needle may start on and
    /// that are still to be tried. Each is a bit, the highest of its byte.
    word: usize,
    tries: u64,
}

impl<'t, const ONE: bool> Near<'t, ONE> {
    /// The search for `needle` in `text`, when it is one of these.
    #[inline(always)]
    fn of(text: Text<'t>, needle: Text<'_>) -> Option<Near<'t, ONE>> {
        let ([word], true) = (needle.words, (needle.len == 1) == ONE) else {
            return None;
        };
        if text.len > if ONE { NEAR_ONE } else { NEAR } {
            return None;
        }
        let mut near = Near {
            text,
            needle: *word,
            len: needle.len,
            word: 0,
            tries: 0,
        };
        near.tries = text.words.first().map_or(0, |w| near.starts(*w));
        Some(near)
    }

    /// The bytes of `word`, which is the one that is looked at, that the needle may start on: they
    /// are its first, and its last is as far behind them as it has to be.
    #[inline(always)]
    fn starts(&self, word: u64) -> u64 {
        let first = same(word, self.needle);
        if ONE || first == 0 {
            return first;
        }
        let behind = self.len.wrapping_sub(1);
        let last = self.needle >> ((behind << 3) & 63);
        let at = self.word.wrapping_mul(8).wrapping_add(behind);
        first & same(self.text.word(at, 8), last)
    }

    /// Go on at byte `at`, which is behind what was found last.
    #[inline(always)]
    fn go_to(&mut self, at: usize) {
        let word = at >> 3;
        if word != self.word {
            self.word = word;
            self.tries = self.text.words.get(word).map_or(0, |w| self.starts(*w));
        }
        self.tries &= u64::MAX << ((at & 7) << 3);
    }
}

/// The bytes of `word` that are the first of `of`, as the highest bit of each.
#[inline(always)]
fn same(word: u64, of: u64) -> u64 {
    const LOW: u64 = 0x7f7f_7f7f_7f7f_7f7f;
    let x = word ^ (of & 0xff).wrapping_mul(0x0101_0101_0101_0101);
    // A byte of `x` that is zero is the only one that this leaves without its highest bit.
    !((x & LOW).wrapping_add(LOW) | x | LOW)
}

impl<const ONE: bool> Iterator for Near<'_, ONE> {
    type Item = usize;

    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        loop {
            while self.tries == 0 {
                self.word = self.word.wrapping_add(1);
                self.tries = self.starts(*self.text.words.get(self.word)?);
            }
            let byte = (self.tries.trailing_zeros() >> 3) as usize;
            self.tries &= self.tries.wrapping_sub(1);
            let at = self.word.wrapping_mul(8).wrapping_add(byte);
            // What is behind the text is no part of it, and nothing behind this place is.
            if at.wrapping_add(self.len) > self.text.len {
                return None;
            }
            if ONE || self.text.word(at, self.len) == self.needle {
                return Some(at);
            }
        }
    }
}

/// Where `needle`, which has two bytes or more, first is in `text`, which is no shorter.
#[inline(never)]
fn search(text: &[u8], needle: &[u8]) -> Option<usize> {
    match Tries::of(text, needle) {
        Some(tries) => tries.places().find(|at| tries.is_at(*at)),
        None => memchr::memmem::find(text, needle),
    }
}

/// Where `needle`, which has bytes, first is in `text`.
pub(crate) fn find(text: &[u8], needle: &[u8]) -> Option<usize> {
    match needle {
        [b] => memchr::memchr(*b, text),
        _ if needle.len() > text.len() => None,
        _ => search(text, needle),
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

    /// Put it in the string whose words are `to`, from byte `at` on. Nothing is behind
    /// those bytes yet.
    #[inline]
    fn write(self, to: &mut [u64], at: usize) -> Option<usize> {
        let room: &mut [u8] = bytemuck::must_cast_slice_mut(to.get_mut(1..)?);
        let room = room.get_mut(at..)?;
        match (self.words, room.first_chunk_mut()) {
            // To copy exactly the bytes is a call, and costs more than a whole word. The
            // zeros are written over by what comes next, or are those behind the last byte.
            ([word], Some(to)) => *to = word.to_le_bytes(),
            _ => copy(self.bytes(), room)?,
        }
        Some(at.wrapping_add(self.len))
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

    /// Its bytes, where they lie.
    #[inline]
    pub(crate) fn bytes(self) -> &'h [u8] {
        let bytes: &[u8] = bytemuck::must_cast_slice(self.words);
        // Its words have them all, or `at` would have found no string.
        bytes.get(..self.len).unwrap_or(bytes)
    }

    /// How many Unicode scalar values it has.
    pub(crate) fn scalars(self) -> usize {
        // Every byte that is not the first of its character is `10xxxxxx`, and the
        // zeros behind the last are not.
        let later = |w: &u64| ((w & !(w << 1) & 0x8080_8080_8080_8080).count_ones()) as usize;
        let later: usize = self.words.iter().map(later).sum();
        self.len.saturating_sub(later)
    }

    /// Whether `needle` is somewhere in it. One with no bytes is.
    pub(crate) fn contains(self, needle: Text<'_>) -> bool {
        if let Some(mut near) = Near::<true>::of(self, needle) {
            return near.next().is_some();
        }
        if let Some(mut near) = Near::<false>::of(self, needle) {
            return near.next().is_some();
        }
        match needle.bytes() {
            [] => true,
            [b] => memchr::memchr(*b, self.bytes()).is_some(),
            needle if needle.len() >= self.len => needle == self.bytes(),
            needle => search(self.bytes(), needle).is_some(),
        }
    }

    /// Give `found` each piece that is before an `on`, front to back, so that each ends where
    /// an `on` is. One with no bytes is between every two scalar values. Gives where the last
    /// piece starts, which is behind every `on`.
    #[inline(always)]
    pub(crate) fn pieces<E>(
        self,
        on: Text<'_>,
        mut found: impl FnMut(Range<usize>) -> Result<(), E>,
    ) -> Result<usize, E> {
        let mut start = 0;
        if on.len > self.len {
            return Ok(start);
        }
        if let Some(near) = Near::<true>::of(self, on) {
            for at in near {
                found(start..at)?;
                start = at.wrapping_add(1);
            }
            return Ok(start);
        }
        if let Some(mut near) = Near::<false>::of(self, on) {
            while let Some(at) = near.next() {
                found(start..at)?;
                start = at.wrapping_add(on.len);
                near.go_to(start);
            }
            return Ok(start);
        }
        match on.bytes() {
            [] => {
                for (at, b) in self.bytes().iter().enumerate().skip(1) {
                    if !is_later(*b) {
                        found(start..at)?;
                        start = at;
                    }
                }
            }
            [b] => {
                for at in memchr::memchr_iter(*b, self.bytes()) {
                    found(start..at)?;
                    start = at.saturating_add(1);
                }
            }
            on if on.len() == self.len => {
                if on == self.bytes() {
                    found(0..0)?;
                    start = self.len;
                }
            }
            // A search of less than this asks for nothing to be worked out first.
            on if self.len < 64 => {
                let find = |from: usize| {
                    let rest = self.bytes().get(from..)?;
                    Some(memchr::memmem::find(rest, on)?.saturating_add(from))
                };
                while let Some(at) = find(start) {
                    found(start..at)?;
                    start = at.saturating_add(on.len());
                }
            }
            on => match Tries::of(self.bytes(), on) {
                Some(tries) => {
                    for at in tries.places() {
                        // A place inside the one found before it does not count.
                        if at >= start && tries.is_at(at) {
                            found(start..at)?;
                            start = at.saturating_add(on.len());
                        }
                    }
                }
                None => {
                    for at in memchr::memmem::find_iter(self.bytes(), on) {
                        found(start..at)?;
                        start = at.saturating_add(on.len());
                    }
                }
            },
        }
        Ok(start)
    }

    /// Its pieces between one `on` and the next. When `on` has no bytes they are its
    /// scalar values.
    pub(crate) fn split(self, on: Text<'_>, cuts: &mut Cuts) -> Result<(), Fault> {
        let last = self.pieces(on, |piece| cut(cuts, piece))?;
        if self.len == 0 && on.len == 0 {
            return Ok(());
        }
        cut(cuts, last..self.len)
    }

    /// Where it is without the white space at its ends.
    pub(crate) fn trimmed(self) -> Result<Range<usize>, Utf8Error> {
        let bytes = self.bytes();
        let start = bytes.iter().position(|b| !is_space(*b));
        let start = start.unwrap_or(bytes.len());
        let last = bytes.iter().rposition(|b| !is_space(*b));
        let end = last.map_or(start, |last| last.saturating_add(1));
        let inside = bytes.get(start..end).unwrap_or_default();
        match inside {
            [first, .., last] if !(first.is_ascii() && last.is_ascii()) => {}
            [one] if !one.is_ascii() => {}
            _ => return Ok(start..end),
        }
        // White space may be one of several bytes there.
        let inside = std::str::from_utf8(inside)?;
        let rest = inside.trim_start();
        let start = end.saturating_sub(rest.len());
        Ok(start..start.saturating_add(rest.trim_end().len()))
    }

    /// The `len` bytes from byte `at` on, which are no more than 8, as a word with
    /// zeros behind them.
    #[inline]
    fn word(self, at: usize, len: usize) -> u64 {
        let (i, s) = (at / 8, (at % 8) << 3);
        let word = |i: usize| self.words.get(i).copied().unwrap_or(0);
        let hi = word(i.wrapping_add(1));
        let word = word(i) >> s | (hi << 1) << (63 ^ s);
        if len < 8 {
            word & !(u64::MAX << (len << 3))
        } else {
            word
        }
    }

    /// Put its bytes at the end of `out`.
    #[inline(never)]
    pub(crate) fn read(self, out: &mut Vec<u8>) {
        if self.words.len() > 2 {
            return out.extend_from_slice(self.bytes());
        }
        out.reserve(self.words.len().saturating_mul(8));
        let end = out.len().saturating_add(self.len);
        // Copying exactly the bytes is a call, and that costs more than writing one or two
        // whole words and cutting off the zeros.
        for word in self.words {
            out.extend_from_slice(&word.to_le_bytes());
        }
        out.truncate(end);
    }

    pub(crate) fn to_vec(self) -> Vec<u8> {
        self.bytes().to_vec()
    }
}

#[cfg(test)]
mod tests;
