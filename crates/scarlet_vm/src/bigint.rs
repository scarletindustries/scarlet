//! Int arithmetic, small and big.
//!
//! An Int is always exact (`docs/semantics.md`). One that fits in 51 bits
//! lives in the value word, and any other is a heap cell. Every result goes
//! back into that form, so a result that fits is always small. That gives
//! each number one representation, and a small Int never equals a big one.
//!
//! Two small operands take the fast path in `int.rs`. An answer that needs
//! more room is worked out in `i128` when both operands fit one word, and by
//! `num-bigint` when not.

use num_bigint::{BigInt, Sign};
use num_traits::{ToPrimitive, Zero};

use crate::heap::{Fault, Heap};
use crate::ops::Arith;
use crate::value::Value;

/// The most bits one Int can have, because a cell is at most 2^28 words of
/// 64 bits. An Int wider than that makes the heap full instead.
pub(crate) const MAX_BITS: u64 = (1 << 28) * 64;

/// An Int operand, read out of its value.
pub(crate) enum Int {
    Small(i64),
    Big(BigInt),
}

/// An Int of one word: how far it is from zero, and whether it is below.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) struct OneWord {
    pub(crate) magnitude: u64,
    pub(crate) negative: bool,
}

impl From<i64> for OneWord {
    #[inline]
    fn from(n: i64) -> OneWord {
        OneWord {
            magnitude: n.unsigned_abs(),
            negative: n < 0,
        }
    }
}

impl From<u64> for OneWord {
    #[inline]
    fn from(magnitude: u64) -> OneWord {
        OneWord {
            magnitude,
            negative: false,
        }
    }
}

impl From<OneWord> for i128 {
    #[inline]
    fn from(n: OneWord) -> i128 {
        let magnitude = i128::from(n.magnitude);
        if n.negative {
            magnitude.wrapping_neg()
        } else {
            magnitude
        }
    }
}

impl OneWord {
    /// The Float nearest it.
    pub(crate) fn to_float(self) -> f64 {
        let magnitude = self.magnitude as f64;
        if self.negative { -magnitude } else { magnitude }
    }
}

impl Int {
    pub(crate) fn big(self) -> BigInt {
        match self {
            Int::Small(n) => BigInt::from(n),
            Int::Big(n) => n,
        }
    }
}

/// `a op b` through `num-bigint`, following `docs/semantics.md`: `/`
/// truncates toward zero and `x / 0` is 0; `%` takes the dividend's sign and
/// `x % 0` is `x`.
pub(crate) fn op(heap: &mut Heap, op: Arith, a: Int, b: Int) -> Result<Value, Fault> {
    let (a, b) = (a.big(), b.big());
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "an Int grows instead of overflowing"
    )]
    let n = match op {
        Arith::Add => a + b,
        Arith::Sub => a - b,
        Arith::Mul => a * b,
        // `num-bigint` panics on a zero divisor, so the zero rules come
        // first. `checked_div` is `None` only for that divisor.
        Arith::Div => a.checked_div(&b).unwrap_or_else(BigInt::zero),
        Arith::Rem if b.is_zero() => a,
        Arith::Rem => a % b,
    };
    value(heap, n)
}

/// `-a` through `num-bigint`.
pub(crate) fn neg(heap: &mut Heap, a: Int) -> Result<Value, Fault> {
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "an Int grows instead of overflowing"
    )]
    let n = -a.big();
    value(heap, n)
}

/// `v` as an `i128`, when it is a small Int or a big one of one word. Those
/// are most of the big Ints a program makes, such as a sum just past 51
/// bits, and `i128` arithmetic on them needs no `num-bigint`.
#[inline(always)]
pub(crate) fn wide(heap: &Heap, v: Value) -> Option<i128> {
    match v.small_int() {
        Some(n) => Some(i128::from(n)),
        None => big_word(heap, v).map(i128::from),
    }
}

/// The big Int `v`, when it is one of one word.
#[inline(always)]
pub(crate) fn big_word(heap: &Heap, v: Value) -> Option<OneWord> {
    v.as_cell()
        .filter(|c| heap.is(*c, crate::heap::Kind::BigInt))
        .and_then(|c| heap.big_int_word(c))
}

/// `a op b` on two operands [`wide`] read, or `None` when the answer does
/// not fit an `i128`. The rules are [`op`]'s.
pub(crate) fn wide_op(
    heap: &mut Heap,
    op: Arith,
    a: i128,
    b: i128,
) -> Option<Result<Value, Fault>> {
    let n = match op {
        Arith::Add => a.checked_add(b)?,
        Arith::Sub => a.checked_sub(b)?,
        Arith::Mul => a.checked_mul(b)?,
        Arith::Div if b == 0 => 0,
        Arith::Div => a.checked_div(b)?,
        Arith::Rem if b == 0 => a,
        Arith::Rem => a.checked_rem(b)?,
    };
    Some(of_wide(heap, n))
}

/// `n` in its one form.
#[inline]
pub(crate) fn of_wide(heap: &mut Heap, n: i128) -> Result<Value, Fault> {
    if let Some(v) = i64::try_from(n).ok().and_then(Value::int) {
        return Ok(v);
    }
    heap.big_int_i128(n).map(Value::cell)
}

/// `n` in its one form: small when it fits, a heap cell when it does not.
/// A machine integer as an Int. One that fits in a small Int never touches
/// `num-bigint`, so it costs no allocation.
// The small case is a test and a tag, and goes inside the caller. Called out
// of line, its result comes back through memory, which costs more than the
// work does.
#[inline(always)]
pub(crate) fn int<N>(heap: &mut Heap, n: N) -> Result<Value, Fault>
where
    N: TryInto<i64> + Into<BigInt> + Copy,
{
    if let Some(v) = n.try_into().ok().and_then(Value::int) {
        return Ok(v);
    }
    big(heap, n.into())
}

/// The low 64 bits of `n`'s two's complement.
pub(crate) fn low_word(n: &BigInt) -> i64 {
    let low = n.iter_u64_digits().next().unwrap_or(0).cast_signed();
    if n.sign() == Sign::Minus {
        low.wrapping_neg()
    } else {
        low
    }
}

#[inline(never)]
fn big(heap: &mut Heap, n: BigInt) -> Result<Value, Fault> {
    Ok(Value::cell(heap.big_int(&n)?))
}

pub(crate) fn value(heap: &mut Heap, n: BigInt) -> Result<Value, Fault> {
    if let Some(v) = n.to_i64().and_then(Value::int) {
        return Ok(v);
    }
    Ok(Value::cell(heap.big_int(&n)?))
}

#[cfg(test)]
mod tests;
