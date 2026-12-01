//! Float arithmetic, following `docs/semantics.md`'s rule that no Float is
//! NaN or infinite. `x / 0.0` is `0.0` and `x % 0.0` is `x`, as for Int, so
//! `a == b * (a / b) + a % b` still holds. An answer too large stops at the
//! largest Float with its sign, and one with no answer is `0.0`.
//! [`Value::float`] does those last two.
//!
//! A Float instruction does its operator on the two words as they are and
//! tests only the answer. A word that is no Float is a NaN, so it gives a
//! NaN, and so does an answer that is none, and one too large is an
//! infinity. [`Value::finite`] refuses all three, and the instruction then
//! reads the two words again, out of line, and does what [`op`] says or stops.
//! An operator may work this way only if a NaN operand always gives it a NaN.
//! `min`, `max` and `pow` do not, so they are built-ins that check what they
//! are given. A comparison has no answer to test, so it asks `partial_cmp`,
//! which gives `None` when an operand is a NaN.

use std::fmt::{self, Write};

use num_bigint::BigInt;
use num_traits::FromPrimitive;
use smallvec::SmallVec;

use crate::bigint;
use crate::digits::Digits;
use crate::heap::{Fault, Heap};
use crate::ops::{Arith, Order};
use crate::stop::{BadProgram, Broken};
use crate::value::{Value, View};

/// `a op b` for two Floats, by the rules above.
pub(crate) fn op(op: Arith, a: f64, b: f64) -> Value {
    match op {
        Arith::Add => Value::float(a + b),
        Arith::Sub => Value::float(a - b),
        Arith::Mul => Value::float(a * b),
        Arith::Div if b == 0.0 => Value::float(0.0),
        Arith::Div => Value::float(a / b),
        Arith::Rem if b == 0.0 => Value::float(a),
        Arith::Rem => Value::float(a % b),
    }
}

/// Whether `a op b` holds for two Floats. Two Floats always stand in some
/// order, because neither is a NaN.
pub(crate) fn compare(op: Order, a: f64, b: f64) -> bool {
    a.partial_cmp(&b).is_some_and(|order| op.holds(order))
}

/// `x op y` on two words that should be Floats, or `None` when one is not or
/// the answer is none or too large. An instruction names its operator, so
/// inlined there this is that operator alone.
#[inline(always)]
pub(crate) fn fast(op: Arith, x: Value, y: Value) -> Option<Value> {
    let (x, y) = (x.unchecked_float(), y.unchecked_float());
    Value::finite(match op {
        Arith::Add => x + y,
        Arith::Sub => x - y,
        Arith::Mul => x * y,
        // By zero this is an infinity or a NaN, and the remainder a NaN.
        Arith::Div => x / y,
        Arith::Rem => x % y,
    })
}

/// `-x`, or `None` when `x` is no Float. Minus a small Int's word would be a
/// word with a cell's tag, so a negate needs its test more than any other
/// operator.
#[inline(always)]
pub(crate) fn fast_neg(x: Value) -> Option<Value> {
    Value::finite(-x.unchecked_float())
}

/// Whether `x op y` holds of two words that should be Floats, or `None` when
/// one is not.
#[inline(always)]
pub(crate) fn fast_compare(op: Order, x: Value, y: Value) -> Option<bool> {
    let order = x.unchecked_float().partial_cmp(&y.unchecked_float())?;
    Some(op.holds(order))
}

/// The Float `v` is.
pub(crate) fn read(v: Value) -> Result<f64, BadProgram> {
    match v.view() {
        View::Float(f) => Ok(f),
        v @ (View::Int(_)
        | View::Nil
        | View::Bool(_)
        | View::EmptyArray
        | View::Func(_)
        | View::Cell(_)
        | View::Nullary(_)
        | View::Frozen(_)) => Err(Broken::FloatOperation(v).into()),
    }
}

/// Whether `x op y` holds, for a comparison with an operand that is no Float.
#[cold]
#[inline(never)]
pub(crate) fn slow_compare(op: Order, x: Value, y: Value) -> Result<bool, BadProgram> {
    Ok(compare(op, read(x)?, read(y)?))
}

/// The powers of ten that a Float is exactly.
const POWERS: [f64; 23] = [
    1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16,
    1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
];

/// The Int that `whole`, which has nothing behind its point, is. It is exact, as a Float is
/// finite.
#[inline(always)]
pub(crate) fn to_int(heap: &mut Heap, whole: f64) -> Result<Value, Fault> {
    #[expect(
        clippy::cast_possible_truncation,
        reason = "one that an `i64` has no room for comes out as its nearest end, and that is no small Int"
    )]
    match Value::int(whole as i64) {
        Some(v) => Ok(v),
        None => to_big_int(heap, whole),
    }
}

/// [`to_int`] of one too large for a small Int.
#[inline(never)]
fn to_big_int(heap: &mut Heap, whole: f64) -> Result<Value, Fault> {
    if !(i128::MIN as f64..i128::MAX as f64).contains(&whole) {
        return bigint::value(heap, BigInt::from_f64(whole).unwrap_or_default());
    }
    #[expect(
        clippy::cast_possible_truncation,
        reason = "a whole number in the range of an `i128` is one exactly"
    )]
    let whole = whole as i128;
    bigint::of_wide(heap, whole)
}

/// `units * 10^-scale`, rounded once, when one Float operation gives it. Both its operands
/// are then exact: every small Int is a Float, and so are the powers of ten up to 10^22.
pub(crate) fn of_decimal(units: i64, scale: i64) -> Option<f64> {
    let power = POWERS.get(usize::try_from(scale.unsigned_abs()).ok()?)?;
    let units = units as f64;
    Some(if scale < 0 {
        units * power
    } else {
        units / power
    })
}

/// The text of a number, which is seldom too long to be held here.
pub(crate) type Text = SmallVec<[u8; 32]>;

struct Out(Text);

impl fmt::Write for Out {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.0.extend_from_slice(s.as_bytes());
        Ok(())
    }
}

/// The most digits that a decimal always keeps on its way to a Float and back.
const KEPT: f64 = 1e15;

/// `f` as the fewest digits that read back as it, when there are 15 at the most and one
/// Float operation finds them: the number they are, and how many of them are behind the
/// point.
///
/// If `n / 10^k` rounds to `f`, then `n` and `k` are a decimal that reads back as it. No
/// other decimal of 15 digits or fewer does, so there is none with fewer digits than the
/// first `k` gives.
fn short(f: f64) -> Option<(u64, usize)> {
    let f = f.abs();
    // Below this every `n` is zero.
    if f != 0.0 && f < 1e-15 {
        return None;
    }
    for (k, power) in POWERS.iter().enumerate().take(16) {
        let n = (f * power).round();
        if n >= KEPT {
            return None;
        }
        if n / power == f {
            #[expect(
                clippy::cast_possible_truncation,
                clippy::cast_sign_loss,
                reason = "`n` is a whole number from 0 to 10^15"
            )]
            return Some((n as u64, k));
        }
    }
    None
}

/// [`short`]'s text for a Float, with at least one digit on each side of the point.
fn short_text(n: u64, k: usize, negative: bool) -> Text {
    let digits = Digits::of(n.into());
    let digits = digits.bytes();
    let mut text = Text::new();
    if negative {
        text.push(b'-');
    }
    match digits.len().checked_sub(k) {
        None | Some(0) => {
            text.extend_from_slice(b"0.");
            text.extend(std::iter::repeat_n(b'0', k.saturating_sub(digits.len())));
            text.extend_from_slice(digits);
        }
        Some(whole) => {
            let (whole, rest) = digits.split_at_checked(whole).unwrap_or((digits, &[]));
            text.extend_from_slice(whole);
            text.push(b'.');
            text.extend_from_slice(if rest.is_empty() { b"0" } else { rest });
        }
    }
    text
}

/// What the standard library writes.
fn written(args: fmt::Arguments<'_>) -> Text {
    let mut out = Out(Text::new());
    // Nothing that `Out` does fails.
    let _ = out.write_fmt(args);
    out.0
}

/// A Float as `println` shows it: always with a decimal point, so `1.0` does
/// not read as the Int `1`.
pub(crate) fn text(f: f64) -> Text {
    if let Some((n, k)) = short(f) {
        return short_text(n, k, f.is_sign_negative());
    }
    let mut text = written(format_args!("{f}"));
    if !text.contains(&b'.') {
        text.extend_from_slice(b".0");
    }
    text
}

/// A Float as `json.encode` writes it, which is with an exponent when it is very large or
/// very small.
pub(crate) fn debug(f: f64) -> Text {
    if (f == 0.0 || f.abs() >= 1e-4)
        && let Some((n, k)) = short(f)
    {
        return short_text(n, k, f.is_sign_negative());
    }
    written(format_args!("{f:?}"))
}

#[cfg(test)]
mod tests;
