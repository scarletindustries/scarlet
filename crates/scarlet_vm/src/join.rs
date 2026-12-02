//! The parts of an interpolation, or of a chain of `+`, joined into one new string.
//!
//! A part is a string, or a value that shows as one word: a number, a Bool, `Nil` or a
//! constructor with no fields. What such a one shows goes straight into the new string.
//!
//! A join that is short is put together on the stack, in one walk over its parts, and its
//! cell is made once its length is known. One that has no room there goes on with more
//! ([`longer`]), or walks its other parts twice, for their lengths and to copy each into the
//! cell ([`long`]). Only the one cell is made, and only once everything that may stop the
//! run has been done but making it.

use smallvec::SmallVec;

use crate::Stop;
use crate::digits::{Base, Digits};
use crate::float;
use crate::heap::{Cell, FEW_WORDS, Fault, Heap, Kind};
use crate::int;
use crate::show::{self, Types};
use crate::stop::{Missing, fault};
use crate::text::{self, Sole};
use crate::value::{Value, View};

/// How many words there are on the stack for a join that has no room in a few.
const MANY: usize = 64;

/// What a part that is no string shows as.
enum Shown<'c> {
    Digits(Digits),
    Float(float::Text),
    Long(String),
    Name(&'c [u8]),
}

impl<'c> Shown<'c> {
    /// What `v` shows as, when it is a part of a join and no string.
    #[inline(always)]
    fn of(heap: &Heap, types: &'c Types, v: Value) -> Result<Shown<'c>, Stop> {
        match v.view() {
            View::Int(n) => Ok(Shown::Digits(Digits::of(n.into()))),
            View::Float(f) => Ok(Shown::Float(float::text(f))),
            View::Cell(cell) if heap.is(cell, Kind::BigInt) => Ok(match int::digits(heap, v) {
                Some(digits) => Shown::Digits(digits),
                None => Shown::Long(int::long_text(heap, v, Base::Dec)?),
            }),
            View::Nil
            | View::Bool(_)
            | View::EmptyArray
            | View::Func(_)
            | View::Cell(_)
            | View::Nullary(_)
            | View::Frozen(_) => match show::name(types, v)? {
                Some(name) => Ok(Shown::Name(name)),
                None => Err(Stop::missing(Missing::Join(v.view()))),
            },
        }
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Shown::Digits(digits) => digits.bytes(),
            Shown::Float(text) => text,
            Shown::Long(text) => text.as_bytes(),
            Shown::Name(name) => name,
        }
    }
}

/// A join as far as it has come.
struct Join<const N: usize> {
    /// Its bytes, eight to a word, with zeros behind them.
    words: [u64; N],
    len: usize,
    /// The last string that came when there were no bytes yet, and how many it has.
    first: Option<(Value, usize)>,
}

impl<const N: usize> Join<N> {
    /// Put `parts` on the end. Those that there is no room for are given back.
    #[inline(always)]
    fn gather<P: Iterator<Item = Value> + Clone>(
        &mut self,
        heap: &Heap,
        types: &Types,
        mut parts: P,
    ) -> Result<Option<P>, Stop> {
        loop {
            let here = parts.clone();
            let Some(v) = parts.next() else {
                return Ok(None);
            };
            let put = match text::of(heap, v) {
                Some(text) => {
                    if self.len == 0 {
                        self.first = Some((v, text.len()));
                    }
                    self.put(text.words(), text.len())
                }
                None => put_shown(heap, types, self, v)?,
            };
            if put.is_none() {
                return Ok(Some(here));
            }
        }
    }

    /// Put `len` bytes on the end, which `words` has with zeros behind them. It is `None`
    /// when there is no room.
    #[inline(always)]
    fn put(&mut self, words: &[u64], len: usize) -> Option<()> {
        if words.len() > 2 {
            return self.put_bytes(bytemuck::must_cast_slice(words).get(..len)?);
        }
        let room: &mut [u8] = bytemuck::must_cast_slice_mut(&mut self.words);
        let mut room = room.get_mut(self.len..)?;
        // To copy exactly the bytes is a call, and costs more than a whole word or two.
        for word in words {
            let (to, rest) = room.split_first_chunk_mut()?;
            *to = word.to_le_bytes();
            room = rest;
        }
        self.len = self.len.wrapping_add(len);
        Some(())
    }

    #[inline(never)]
    fn put_bytes(&mut self, bytes: &[u8]) -> Option<()> {
        let end = self.len.wrapping_add(bytes.len());
        let room: &mut [u8] = bytemuck::must_cast_slice_mut(&mut self.words);
        room.get_mut(self.len..end)?.copy_from_slice(bytes);
        self.len = end;
        Some(())
    }

    /// [`Self::put`] of a part that is no string.
    #[inline(always)]
    fn put_text(&mut self, part: &Shown<'_>) -> Option<()> {
        match part {
            Shown::Digits(digits) => self.put(digits.words(), digits.bytes().len()),
            Shown::Float(_) | Shown::Long(_) | Shown::Name(_) => self.put_bytes(part.bytes()),
        }
    }

    /// The join's one string that has any bytes, when there is such a one.
    #[inline(always)]
    fn whole(&self, len: usize) -> Option<Value> {
        let (v, n) = self.first?;
        (n == len).then_some(v)
    }

    /// The string it is, all of which is here.
    #[inline(always)]
    fn value(&self, heap: &mut Heap) -> Result<Value, Stop> {
        match self.whole(self.len) {
            Some(v) => Ok(heap.own(v)?),
            None => {
                let cell = heap.string_of_few(self.len, &self.words);
                Ok(Value::cell(cell.map_err(fault)?))
            }
        }
    }
}

/// A string of `parts` joined in order, which the caller has a reference to. Where one part
/// is all of it, it is that part.
#[inline(always)]
pub(crate) fn join(
    heap: &mut Heap,
    types: &Types,
    parts: impl Iterator<Item = Value> + Clone,
) -> Result<Value, Stop> {
    let mut join = Join {
        words: [0; FEW_WORDS],
        len: 0,
        first: None,
    };
    match join.gather(heap, types, parts)? {
        None => join.value(heap),
        Some(rest) => longer(heap, types, &mut join, rest),
    }
}

/// [`join`] of what has no room in a few words, which is `so_far` with `parts` behind it.
#[inline(never)]
fn longer(
    heap: &mut Heap,
    types: &Types,
    so_far: &mut Join<FEW_WORDS>,
    parts: impl Iterator<Item = Value> + Clone,
) -> Result<Value, Stop> {
    // A long part is copied once, into the cell.
    let next = parts.clone().next().and_then(|v| text::of(heap, v));
    if next.is_some_and(|text| text.words().len() > FEW_WORDS) {
        return long(heap, types, so_far, parts);
    }
    let mut join = Join {
        words: [0; MANY],
        len: so_far.len,
        first: so_far.first,
    };
    if let Some(words) = join.words.first_chunk_mut() {
        *words = so_far.words;
    }
    match join.gather(heap, types, parts)? {
        None => join.value(heap),
        Some(rest) => long(heap, types, &mut join, rest),
    }
}

/// Put what `v` shows as on the end of `join`. It is `None` when there is no room.
#[inline(never)]
fn put_shown<const N: usize>(
    heap: &Heap,
    types: &Types,
    join: &mut Join<N>,
    v: Value,
) -> Result<Option<()>, Stop> {
    // One that is long would have to be worked out again.
    if let View::Cell(cell) = v.view()
        && heap.is(cell, Kind::BigInt)
        && int::digits(heap, v).is_none()
    {
        return Ok(None);
    }
    Ok(join.put_text(&Shown::of(heap, types, v)?))
}

/// What those parts of a long join that are no strings show as, in order.
type Texts<'c> = SmallVec<[Shown<'c>; 8]>;

/// The string that `join` is with `parts` behind it, which have no room with it on the
/// stack. They are gone over once for their lengths and once to copy them into a cell.
#[inline(never)]
fn long<const N: usize>(
    heap: &mut Heap,
    types: &Types,
    join: &mut Join<N>,
    parts: impl Iterator<Item = Value> + Clone,
) -> Result<Value, Stop> {
    let mut texts = Texts::new();
    let mut len = join.len;
    for v in parts.clone() {
        let more = match text::of(heap, v) {
            Some(text) => {
                if len == 0 {
                    join.first = Some((v, text.len()));
                }
                text.len()
            }
            None => {
                let text = Shown::of(heap, types, v)?;
                let len = text.bytes().len();
                texts.try_reserve(1).map_err(|_| Stop::HeapFull)?;
                texts.push(text);
                len
            }
        };
        len = len.saturating_add(more);
    }
    if let Some(v) = join.whole(len) {
        return Ok(heap.own(v)?);
    }
    let start: &[u8] = bytemuck::must_cast_slice(&join.words);
    let start = start.get(..join.len).unwrap_or_default();
    let cell = heap.write_string(len, |bytes| text::copy(start, bytes));
    let cell = cell.map_err(fault)?;
    if fill(heap, cell, join.len, parts, &texts) == Some(len) {
        Ok(Value::cell(cell))
    } else {
        Err(fault(heap.unwritten(cell)))
    }
}

/// Put `parts` behind `sole`, when that is in a box and there is room for them, and say whether
/// they are there. They are gone over twice, as [`long`] does.
#[inline(never)]
pub(crate) fn put_behind(
    heap: &mut Heap,
    types: &Types,
    sole: Sole,
    parts: impl Iterator<Item = Value> + Clone,
) -> Result<bool, Stop> {
    let mut texts = Texts::new();
    let mut len = sole.len(heap).ok_or(Fault::DeadCell).map_err(fault)?;
    for v in parts.clone() {
        let more = match text::of(heap, v) {
            Some(text) => text.len(),
            None => {
                let text = Shown::of(heap, types, v)?;
                let len = text.bytes().len();
                texts.try_reserve(1).map_err(|_| Stop::HeapFull)?;
                texts.push(text);
                len
            }
        };
        len = len.saturating_add(more);
    }
    let put = sole.extend(heap, len, |heap, cell, at| {
        fill(heap, cell, at, parts, &texts)
    });
    put.map_err(fault)
}

/// Put `parts` in the string `cell`, from byte `at` on, where those that are no strings are
/// `texts`. It gives the byte behind them.
#[inline(always)]
fn fill(
    heap: &mut Heap,
    cell: Cell,
    mut at: usize,
    parts: impl Iterator<Item = Value>,
    texts: &[Shown<'_>],
) -> Option<usize> {
    let mut texts = texts.iter();
    for v in parts {
        at = match text::is(heap, v) {
            true => text::put(heap, v, cell, at)?,
            false => match texts.next()? {
                Shown::Digits(digits) => text::put_digits(heap, digits, cell, at)?,
                text @ (Shown::Float(_) | Shown::Long(_) | Shown::Name(_)) => {
                    text::put_bytes(heap, text.bytes(), cell, at)?
                }
            },
        };
    }
    Some(at)
}

#[cfg(test)]
mod tests;
