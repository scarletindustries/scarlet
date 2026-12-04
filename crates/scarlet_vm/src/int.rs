//! What the Int instructions do: each operator on two small Ints, and the
//! same operators on Ints of any size.
//!
//! An instruction asks [`fast`], which has an answer when both operands are small
//! Ints and it is one too. When there is none it asks [`op`], out of line. [`op`]
//! alone says what every operator gives, and `fast` gives the same or nothing.

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::ToPrimitive;

use crate::bigint::{self, Int, OneWord};
use crate::binary;
use crate::digits::{self, Base, Digits};
use crate::heap::{Cell, Fault, Heap, Kind};
use crate::ops::{Arith, Compare};
use crate::stop::{BadProgram, Broken, Stop, fault};
use crate::text;
use crate::value::{SmallInt, Value, View};

/// `x op y`, or `None` when one of the three is no small Int. An instruction names
/// its operator, so inlined there this is that operator alone.
#[inline(always)]
pub(crate) fn fast(op: Arith, x: Value, y: Value) -> Option<Value> {
    match op {
        Arith::Add => x.plus(y),
        Arith::Sub => x.minus(y),
        Arith::Mul | Arith::Div | Arith::Rem => {
            let (a, b) = x.both_small(y)?;
            on_small(op, a, b)
        }
    }
}

/// [`fast`], with a constant.
#[inline(always)]
pub(crate) fn fast_k(op: Arith, x: Value, k: SmallInt) -> Option<Value> {
    on_small(op, x.as_small()?, k)
}

/// `a op b`, when it is a small Int. No instruction adds or subtracts this way, because
/// [`Value::plus`] and its like work on the words.
#[inline(always)]
fn on_small(op: Arith, a: SmallInt, b: SmallInt) -> Option<Value> {
    let (a, b) = (a.get(), b.get());
    Value::int(match op {
        Arith::Add => a.wrapping_add(b),
        Arith::Sub => a.wrapping_sub(b),
        // With one factor raised so that a small Int is as wide as the word, the CPU's overflow
        // flag is the range check.
        Arith::Mul => {
            let raised = a.wrapping_shl(RAISE).checked_mul(b)?;
            raised >> RAISE
        }
        // `checked_div` is `None` only for a divisor of 0 here, because no
        // small Int is as low as an `i64` goes.
        Arith::Div => a.checked_div(b).unwrap_or(0),
        Arith::Rem => a.checked_rem(b).unwrap_or(a),
    })
}

/// How many bits a small Int leaves free in an `i64`.
const RAISE: u32 = 13;

/// `-x`, or `None` when `x` is no small Int or the lowest.
#[inline(always)]
pub(crate) fn fast_neg(x: Value) -> Option<Value> {
    x.taken_from(SmallInt::ZERO)
}

/// The Int `v` holds.
pub(crate) fn read(heap: &Heap, v: Value) -> Result<Int, BadProgram> {
    match v.view() {
        View::Int(n) => Ok(Int::Small(n)),
        View::Cell(cell) if heap.is(cell, Kind::BigInt) => Ok(Int::Big(heap.read_big_int(cell))),
        v @ (View::Float(_)
        | View::Nil
        | View::Bool(_)
        | View::EmptyArray
        | View::Func(_)
        | View::Cell(_)
        | View::Nullary(_)
        | View::Frozen(_)) => Err(Broken::IntOperation(v).into()),
    }
}

/// `x op y` on Ints of any size: in `i128` when both fit one word, and
/// through `num-bigint` when not. The answer is never one of the operands'
/// own cells.
#[inline(always)]
pub(crate) fn op(heap: &mut Heap, op: Arith, x: Value, y: Value) -> Result<Value, Stop> {
    if let (Some(a), Some(b)) = (bigint::wide(heap, x), bigint::wide(heap, y))
        && let Some(v) = bigint::wide_op(heap, op, a, b)
    {
        return v.map_err(fault);
    }
    let (a, b) = (read(heap, x)?, read(heap, y)?);
    bigint::op(heap, op, a, b).map_err(fault)
}

/// `-x` on an Int of any size. The answer is never `x`'s own cell.
pub(crate) fn neg(heap: &mut Heap, x: Value) -> Result<Value, Stop> {
    if let Some(n) = bigint::wide(heap, x)
        && let Some(v) = bigint::wide_op(heap, Arith::Sub, 0, n)
    {
        return v.map_err(fault);
    }
    let n = read(heap, x)?;
    bigint::neg(heap, n).map_err(fault)
}

/// Whether `x op y` holds, on Ints of any size.
#[inline(always)]
pub(crate) fn compare(heap: &Heap, op: Compare, x: Value, y: Value) -> Result<bool, BadProgram> {
    match (bigint::wide(heap, x), bigint::wide(heap, y)) {
        (Some(a), Some(b)) => Ok(op.holds(a.cmp(&b))),
        (Some(_) | None, _) => compare_long(heap, op, x, y),
    }
}

/// [`compare`] of an Int of several words.
#[cold]
#[inline(never)]
fn compare_long(heap: &Heap, op: Compare, x: Value, y: Value) -> Result<bool, BadProgram> {
    let order = read(heap, x)?.big().cmp(&read(heap, y)?.big());
    Ok(op.holds(order))
}

/// The Float nearest an Int of any size. One too large stops at the largest
/// Float.
pub(crate) fn to_float(heap: &Heap, x: Value) -> Result<Value, BadProgram> {
    Ok(Value::float(match x.small_int() {
        Some(n) => n as f64,
        None => match bigint::big_word(heap, x) {
            Some(n) => n.to_float(),
            None => read(heap, x)?.big().to_f64().unwrap_or(0.0),
        },
    }))
}

/// The Int `x`, when it is one of one word.
#[inline]
fn one_word(heap: &Heap, x: Value) -> Option<OneWord> {
    match x.small_int() {
        Some(n) => Some(n.into()),
        None => big_word(heap, x),
    }
}

#[inline(never)]
fn big_word(heap: &Heap, x: Value) -> Option<OneWord> {
    bigint::big_word(heap, x)
}

/// The digits of `x`, when it is an Int of one word.
#[inline]
pub(crate) fn digits(heap: &Heap, x: Value) -> Option<Digits> {
    one_word(heap, x).map(Digits::of)
}

/// A new string of the Int `x` in decimal.
pub(crate) fn string(heap: &mut Heap, x: Value) -> Result<Cell, Stop> {
    let made = match digits(heap, x) {
        Some(digits) => digits.string(heap),
        None => heap.string(long_text(heap, x, Base::Dec)?.as_bytes()),
    };
    made.map_err(fault)
}

/// Put the Int `x` in decimal at the end of `out`.
pub(crate) fn write(heap: &Heap, x: Value, out: &mut Vec<u8>) -> Result<(), Stop> {
    match digits(heap, x) {
        Some(digits) => out.extend_from_slice(digits.bytes()),
        None => out.extend_from_slice(long_text(heap, x, Base::Dec)?.as_bytes()),
    }
    Ok(())
}

/// A new binary of the Int `x` in `base`.
pub(crate) fn binary(heap: &mut Heap, x: Value, base: Base) -> Result<Cell, Stop> {
    let made = match one_word(heap, x) {
        Some(n) => {
            let digits = match base {
                Base::Dec => Digits::of(n),
                Base::Hex => Digits::hex(n),
            };
            binary::from_bytes(heap, digits.bytes())
        }
        None => binary::from_bytes(heap, long_text(heap, x, base)?.as_bytes()),
    };
    made.map_err(fault)
}

/// The Int `x` of any size in `base`.
#[inline(never)]
pub(crate) fn long_text(heap: &Heap, x: Value, base: Base) -> Result<String, Stop> {
    Ok(read(heap, x)?.big().to_str_radix(base.radix()))
}

/// A number that was read from digits.
pub(crate) enum Number {
    Wide(i128),
    Big(BigInt),
}

impl Number {
    /// What `digits` are in `base`, or minus that when it is `negative`. It is
    /// `None` when there are none or one is no digit. An Int has no bounds, so no number
    /// of digits is too many.
    #[inline(always)]
    fn of(digits: &[u8], base: Base, negative: bool) -> Option<Number> {
        let n = match base {
            Base::Dec if digits.len() <= digits::MOST => digits::read(digits)?,
            Base::Hex if digits.len() <= digits::MOST_HEX => digits::read_hex(digits)?,
            Base::Dec | Base::Hex => return Number::long(digits, base, negative),
        };
        Some(Number::Wide(if negative { n.wrapping_neg() } else { n }))
    }

    /// [`Number::of`] for more digits than an `i128` may have room for.
    #[inline(never)]
    fn long(digits: &[u8], base: Base, negative: bool) -> Option<Number> {
        // `num-bigint` takes a sign and underscores as well.
        let valid = match base {
            Base::Dec => digits::are(digits),
            Base::Hex => digits.iter().all(u8::is_ascii_hexdigit),
        };
        if !valid {
            return None;
        }
        let sign = if negative { Sign::Minus } else { Sign::Plus };
        let n = BigUint::parse_bytes(digits, base.radix())?;
        Some(Number::Big(BigInt::from_biguint(sign, n)))
    }

    #[inline(always)]
    pub(crate) fn value(self, heap: &mut Heap) -> Result<Value, Fault> {
        match self {
            Number::Wide(n) => bigint::of_wide(heap, n),
            Number::Big(n) => bigint::value(heap, n),
        }
    }
}

/// The Int the string `v` is, or `None` when it is none. One has an optional sign, then
/// one or more ASCII digits, and nothing else.
pub(crate) fn parse(heap: &mut Heap, v: Value) -> Result<Option<Value>, Stop> {
    let text = text::of(heap, v).ok_or_else(|| Stop::broken(Broken::NotString(v.view())))?;
    let bytes = text.bytes();
    let (digits, negative) = match bytes {
        [b'-', digits @ ..] => (digits, true),
        [b'+', digits @ ..] => (digits, false),
        digits => (digits, false),
    };
    match Number::of(digits, Base::Dec, negative) {
        Some(n) => n.value(heap).map(Some).map_err(fault),
        None if bytes.is_ascii() || std::str::from_utf8(bytes).is_ok() => Ok(None),
        None => Err(Stop::broken(Broken::NotUtf8)),
    }
}

/// The Int that `digits` are in `base`, or `None` when they are none. No sign is one.
#[inline]
pub(crate) fn of_digits(digits: &[u8], base: Base) -> Option<Number> {
    Number::of(digits, base, false)
}

#[cfg(test)]
mod tests;
