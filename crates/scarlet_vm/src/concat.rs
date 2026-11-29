//! The strings of an array, put together as one: `string::join` and `string::concat`.
//!
//! The array is gone over once for their lengths, and what is short is put together on the
//! stack on the way. What is not is gone over once more, to copy it into its cell. Only the
//! one cell is made.

use crate::Stop;
use crate::array::{self, Stored};
use crate::heap::{FEW_WORDS, Heap};
use crate::stop::{Broken, fault};
use crate::text::{self, Out, Text};
use crate::value::Value;

/// What is put together.
#[derive(Clone, Copy)]
struct Parts {
    array: Stored,
    /// The string between every two, when there is one.
    between: Option<Value>,
}

/// What the parts come to.
struct Sum {
    len: usize,
    /// One of them, which has bytes when any has, and how many it has.
    some: Option<(Value, usize)>,
    /// Their bytes, when there are few, and zeros behind them.
    few: [u64; FEW_WORDS],
}

/// The strings of `array` in order, with `between` between every two, as a string that the
/// caller has a reference to. Where one of them is all of it, it is that one.
#[inline(never)]
pub(crate) fn concat(
    heap: &mut Heap,
    array: Stored,
    between: Option<Value>,
) -> Result<Value, Stop> {
    let parts = Parts { array, between };
    let sum = parts.sum(heap)?;
    if let Some((v, len)) = sum.some
        && len == sum.len
    {
        return Ok(heap.own(v)?);
    }
    let cell = match sum.len.div_ceil(8) {
        0..=FEW_WORDS => heap.string_of_few(sum.len, &sum.few),
        _ => heap.written_string(sum.len, |heap, words| parts.fill(heap, words, sum.len)),
    };
    Ok(Value::cell(cell.map_err(fault)?))
}

impl Parts {
    #[inline(always)]
    fn sum(self, heap: &Heap) -> Result<Sum, Stop> {
        let between = self.between.map(|v| string(heap, v)).transpose()?;
        let mut few = [0; FEW_WORDS];
        let mut out = Out::new(&mut few);
        let (mut len, mut some) = (0usize, None);
        // Whether those that came first have had room in `few`.
        let mut fits = true;
        let mut first = true;
        let found = array::runs(heap, self.array, |run| {
            for v in run.iter().copied().map(Value::from_bits) {
                let text = string(heap, v)?;
                if text.len() > 0 || some.is_none() {
                    some = Some((v, text.len()));
                    len = len.saturating_add(text.len());
                }
                if fits {
                    fits = put(&mut out, text, between.filter(|_| !first)).is_some();
                    first = false;
                }
            }
            Ok::<(), Stop>(())
        })?;
        if found < self.array.len(heap) {
            return Err(Stop::broken(Broken::NoArrayElement { index: found }));
        }
        if let (Some(v), Some(between), more @ 1..) =
            (self.between, between, found.saturating_sub(1))
            && between.len() > 0
        {
            some = Some((v, between.len()));
            len = len.saturating_add(more.saturating_mul(between.len()));
        }
        Ok(Sum { len, some, few })
    }

    #[inline(never)]
    fn fill(self, heap: &Heap, words: &mut [u64], len: usize) -> Option<()> {
        let between = match self.between {
            Some(v) => Some(text::of(heap, v)?),
            None => None,
        };
        let mut out = Out::new(words);
        let mut first = true;
        let found = array::runs(heap, self.array, |run| {
            for v in run.iter().copied().map(Value::from_bits) {
                let text = text::of(heap, v).ok_or(())?;
                put(&mut out, text, between.filter(|_| !first)).ok_or(())?;
                first = false;
            }
            Ok::<(), ()>(())
        });
        found.ok()?;
        out.whole(len)
    }
}

/// Put `text` on the end of `out`, behind `between`.
#[inline(always)]
fn put(out: &mut Out<'_>, text: Text<'_>, between: Option<Text<'_>>) -> Option<()> {
    if let Some(between) = between {
        out.put(between)?;
    }
    out.put(text)
}

/// The string `v`.
#[inline(always)]
fn string(heap: &Heap, v: Value) -> Result<Text<'_>, Stop> {
    text::of(heap, v).ok_or_else(|| Stop::broken(Broken::NotString(v.view())))
}

#[cfg(test)]
mod tests;
