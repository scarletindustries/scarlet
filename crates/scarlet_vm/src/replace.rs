//! `string::replace`.
//!
//! The text is gone over once for where the pattern is in it, which says how long the new
//! string will be, and once to copy it. The places are kept from the one to the other where
//! they are few, or where the pattern is long, so that a list of them is short beside the
//! text. Otherwise the text is searched again.

use crate::Stop;
use crate::heap::{FEW_WORDS, Fault, Heap};
use crate::stop::{Broken, fault};
use crate::text::{self, Out, Text};
use crate::value::Value;

/// How many places are kept of a pattern of any length.
const FEW: usize = 16;

/// The most bytes of a pattern of which only a few places are kept. A place is eight bytes,
/// so a list of them all is less than a quarter of the text for a longer one, which is also
/// the kind that costs the most to search for again.
const SHORT: usize = 32;

/// Where a pattern is in a text.
struct Places {
    /// The first of them.
    first: [usize; FEW],
    /// Those behind the first, unless the pattern is short.
    more: Vec<usize>,
    found: usize,
}

impl Places {
    const NONE: Places = Places {
        first: [0; FEW],
        more: Vec::new(),
        found: 0,
    };

    /// Find where `pattern` is in `text`.
    #[inline(always)]
    fn find(&mut self, pattern: Text<'_>, text: Text<'_>) -> Result<(), Fault> {
        text.pieces(pattern, |piece| {
            match self.first.get_mut(self.found) {
                Some(place) => *place = piece.end,
                None if pattern.len() > SHORT => keep(&mut self.more, piece.end)?,
                None => {}
            }
            self.found = self.found.wrapping_add(1);
            Ok::<(), Fault>(())
        })?;
        Ok(())
    }

    /// Where they are, when all of them are kept.
    #[inline(always)]
    fn all(&self) -> Option<[&[usize]; 2]> {
        let behind = self.found.saturating_sub(FEW);
        let first = self.first.get(..self.found.min(FEW))?;
        (self.more.len() == behind).then_some([first, &self.more])
    }
}

#[inline(never)]
fn keep(places: &mut Vec<usize>, at: usize) -> Result<(), Fault> {
    places.try_reserve(1).map_err(|_| Fault::Full)?;
    places.push(at);
    Ok(())
}

/// The string `s` with `new` in place of each `pattern`, which the caller has a reference
/// to. Where nothing is replaced it is `s`, and where all of it is it is `new`.
pub(crate) fn replace(
    heap: &mut Heap,
    s: Value,
    pattern: Value,
    new: Value,
) -> Result<Value, Stop> {
    let of = |v: Value| text::of(heap, v).ok_or(Stop::broken(Broken::NotString(v.view())));
    let (text, on, with) = (of(s)?, of(pattern)?, of(new)?);
    let mut places = Places::NONE;
    places.find(on, text).map_err(fault)?;
    if places.found == 0 || on == with {
        return Ok(heap.own(s)?);
    }
    // It was found, so it is the text.
    if on.len() == text.len() {
        return Ok(heap.own(new)?);
    }
    let kept = text
        .len()
        .saturating_sub(places.found.saturating_mul(on.len()));
    let len = kept.saturating_add(places.found.saturating_mul(with.len()));
    let cell = match len.div_ceil(8) {
        0..=FEW_WORDS => {
            let mut few = [0; FEW_WORDS];
            fill(text, on, with, &places, (&mut few, len)).ok_or_else(|| fault(Fault::DeadCell))?;
            heap.string_of_few(len, &few)
        }
        _ => heap.written_string(len, |heap, words| {
            let [text, on, with] = [s, pattern, new].map(|v| text::of(heap, v));
            fill(text?, on?, with?, &places, (words, len))
        }),
    };
    Ok(Value::cell(cell.map_err(fault)?))
}

#[inline(never)]
fn fill(
    text: Text<'_>,
    on: Text<'_>,
    with: Text<'_>,
    places: &Places,
    (words, len): (&mut [u64], usize),
) -> Option<()> {
    let mut out = Out::new(words);
    let mut put = |piece| {
        out.put_piece(text, piece)?;
        out.put(with)
    };
    let last = match places.all() {
        Some(places) => {
            let mut start = 0;
            for some in places {
                for at in some {
                    put(start..*at)?;
                    start = at.saturating_add(on.len());
                }
            }
            start
        }
        None => text.pieces(on, |piece| put(piece).ok_or(())).ok()?,
    };
    out.put_piece(text, last..text.len())?;
    out.whole(len)
}

#[cfg(test)]
mod tests;
