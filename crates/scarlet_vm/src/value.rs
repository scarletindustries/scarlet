//! The value word. Every Scarlet value is one 64-bit word.
//!
//! A Float is stored as itself. Every other kind of value is a quiet NaN, a
//! word with bits 51 to 62 all set, which no stored Float is. The top 16
//! bits of such a word say what it holds:
//!
//! | top 16 bits     | holds                                               |
//! |-----------------|-----------------------------------------------------|
//! | `0xFFF8` and up | a small Int: the word of 0, which is `0xFFFC` and 0 |
//! |                 | bits, and the number added                          |
//! | `0x7FF8`        | an immediate: `Nil` (0), `False` (1), `True` (2) or |
//! |                 | the empty array (3)                                 |
//! | `0x7FF9`        | a function with no captures, by its `FuncIdx`       |
//! | `0x7FFC`        | a cell in the process's heap                        |
//! | `0x7FFD`        | a constructor with no fields: variant and type      |
//! | `0x7FFE`        | a string or a binary literal of the loaded program  |
//!
//! This table is the only place a tag is given out, so a new kind of word is
//! added here first. A cell's word holds the index of the cell's header in the
//! heap's arena, in bits 0 to 30, and its variant in bits 32 to 47. That is
//! which of its type's variants a constructor's cell is, and 0 for any other
//! cell. A constructor with no fields holds its variant there too, and its type
//! in bits 0 to 31. So the top half of a word says which variant of its type a
//! value is ([`Tag`]). A literal's word holds where it is in the program's
//! literals and which kind it is ([`Lit`]).
//!
//! The small Ints are the 2^51 highest words, in the order of their numbers, so two words are both
//! small Ints when their `&` is one. No other word of a value is within 2^51 below them, and no
//! small Int is more than 2^50 from 0. So when an operand of an addition is no small Int, the sum
//! has no small Int's word, unless it went round from the lowest word to the highest. The
//! instruction tests only the sum, and that it did not ([`Value::plus`], [`Value::up`],
//! [`Value::down`]).
//!
//! Scarlet has no NaN and no infinity (`docs/semantics.md`), and the layout
//! needs that. The NaN an ARM chip gives for `0.0 / 0.0` is
//! `0x7FF8_0000_0000_0000`, the word for `Nil`, and the one an x86 chip
//! gives is `0xFFF8_0000_0000_0000`, the word for the lowest small Int. A NaN that got
//! in would be a value of another type. `Value::finite` and
//! [`Value::float`] are the only ways to make a value from an `f64`, and
//! neither lets one through.

use std::fmt;

use scarlet_ir::TypeId;
use scarlet_ir::core_ir::{FuncIdx, VariantRef};

use crate::frozen::Lit;
use crate::heap::Cell;
use crate::word::{high_u32, low_u16, low_u32};

/// Set in every word that is not a Float, and in no Float that is stored.
const QUIET_NAN: u64 = 0x7FF8_0000_0000_0000;
const TAG: u64 = 0xFFFF_0000_0000_0000;
const PAYLOAD: u64 = 0x0000_FFFF_FFFF_FFFF;

/// Every word from here up is a small Int.
const TAG_INT: u64 = 0xFFF8_0000_0000_0000;
/// The word of the Int 0. That of any other small Int is as far from it as the number is from 0.
const INT_ZERO: u64 = 0xFFFC_0000_0000_0000;
const TAG_IMMEDIATE: u64 = 0x7FF8_0000_0000_0000;
const TAG_FUNC: u64 = 0x7FF9_0000_0000_0000;
const TAG_CELL: u64 = 0x7FFC_0000_0000_0000;
const TAG_NULLARY: u64 = 0x7FFD_0000_0000_0000;
const TAG_FROZEN: u64 = 0x7FFE_0000_0000_0000;

/// The bits that tell the tags apart in a word that is a quiet NaN. The sign
/// is set in a small Int and in nothing else.
const SIGN: u64 = 1 << 63;
const TAG_BIT_50: u64 = 1 << 50;
const TAG_BIT_49: u64 = 1 << 49;
const TAG_BIT_48: u64 = 1 << 48;

/// The range a small Int covers. An Int outside it is a big int, kept in a
/// heap cell (`bigint.rs`).
pub(crate) const SMALL_INT_MIN: i64 = -(1 << 50);
pub(crate) const SMALL_INT_MAX: i64 = (1 << 50) - 1;

/// One value.
///
/// It is `Copy` on purpose, because it is a word. The VM keeps a cell's
/// reference count itself, in the process's own heap, rather than through
/// Rust's `Clone` and `Drop`. So copying a `Value` does not add a reference.
///
/// It has no `PartialEq`, because comparing the bits is not Scarlet's `==`
/// (`0.0 == -0.0`, and structural equality looks inside values).
#[derive(Clone, Copy)]
pub(crate) struct Value(u64);

/// A number that is a small Int.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct SmallInt(i64);

impl SmallInt {
    pub(crate) const ZERO: SmallInt = SmallInt(0);

    /// `n`, or `None` when it is out of a small Int's range.
    pub(crate) fn new(n: i64) -> Option<SmallInt> {
        (SMALL_INT_MIN..=SMALL_INT_MAX)
            .contains(&n)
            .then_some(SmallInt(n))
    }

    #[inline]
    pub(crate) fn get(self) -> i64 {
        self.0
    }

    #[inline]
    pub(crate) fn value(self) -> Value {
        Value(INT_ZERO.wrapping_add_signed(self.0))
    }

    /// Its word, for a comparison.
    pub(crate) fn word(self) -> IntWord {
        IntWord(self.value().0)
    }
}

/// The word of a small Int, which is what a comparison works on.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct IntWord(u64);

impl IntWord {
    pub(crate) fn get(self) -> i64 {
        Value::number(self.0)
    }

    #[inline]
    pub(crate) fn value(self) -> Value {
        Value(self.0)
    }
}

/// An Int of 64 bits that a `match` names. It is held as a small Int is, so one that is none has a
/// word that no small Int has.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct IntCase(u64);

impl IntCase {
    pub(crate) fn new(n: i64) -> IntCase {
        IntCase(INT_ZERO.wrapping_add_signed(n))
    }

    pub(crate) fn get(self) -> i64 {
        Value::number(self.0)
    }

    /// Whether it is the small Int `w`.
    #[inline(always)]
    pub(crate) fn is(self, w: IntWord) -> bool {
        self.0 == w.0
    }

    /// Whether it is a small Int.
    pub(crate) fn is_small(self) -> bool {
        SmallInt::new(self.get()).is_some()
    }
}

/// What an addition or a subtraction of a constant adds or takes away. It is a small Int and never
/// below 0, so only one end of the words has to be looked at ([`Value::up`], [`Value::down`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Amount(u64);

impl Amount {
    pub(crate) fn new(n: SmallInt) -> Option<Amount> {
        u64::try_from(n.0).ok().map(Amount)
    }

    pub(crate) fn get(self) -> i64 {
        self.0.cast_signed()
    }

    #[inline]
    pub(crate) fn value(self) -> Value {
        Value(INT_ZERO | self.0)
    }
}

/// A Float that the program spells, which is neither a NaN nor infinite.
#[derive(Clone, Copy)]
pub(crate) struct Float(f64);

impl Float {
    /// `x`, as [`Value::float`] makes a Float of it.
    pub(crate) fn new(x: f64) -> Float {
        Float(Value::float(x).unchecked_float())
    }

    #[inline]
    pub(crate) fn get(self) -> f64 {
        self.0
    }

    #[inline]
    pub(crate) fn value(self) -> Value {
        Value(self.0.to_bits())
    }
}

/// The top half of a constructor's word: whether it has fields, and which of
/// its type's variants it is. Two values of one type are the same variant when
/// these are the same.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Tag(u32);

impl Tag {
    /// The tag of variant `variant`, which has fields.
    pub(crate) fn of_cell(variant: u16) -> Tag {
        Tag(high_u32(TAG_CELL) | u32::from(variant))
    }

    /// Which variant this is the tag of, and whether it has fields.
    pub(crate) fn parts(self) -> (u16, bool) {
        let variant = self.variant();
        (variant, self == Tag::of_cell(variant))
    }

    /// Which of its type's variants a value with this tag is, whether it has fields
    /// or not.
    #[inline(always)]
    pub(crate) fn variant(self) -> u16 {
        low_u16(u64::from(self.0))
    }

    /// Whether a value with this tag is a cell.
    pub(crate) fn is_cell(self) -> bool {
        self.parts().1
    }
}

/// What a [`Value`] holds.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum View {
    Float(f64),
    Int(i64),
    Nil,
    Bool(bool),
    EmptyArray,
    Func(FuncIdx),
    Cell(Cell),
    /// A constructor with no fields, like `None`.
    Nullary(VariantRef),
    /// A string or a binary that the program spells.
    Frozen(Lit),
}

impl Value {
    pub(crate) const NIL: Value = Value(TAG_IMMEDIATE);
    /// What fills room for values before they are there. It is the Float 0.0,
    /// and all of its bits are 0.
    pub(crate) const UNSET: Value = Value(0);
    /// What nothing may read. It looks like a cell that no heap has.
    pub(crate) const POISON: Value = Value(TAG_CELL);
    const FALSE: Value = Value(TAG_IMMEDIATE | 1);
    const TRUE: Value = Value(TAG_IMMEDIATE | 2);
    /// The array with no elements. No cell is one ([`crate::array`]).
    pub(crate) const EMPTY_ARRAY: Value = Value(TAG_IMMEDIATE | 3);

    /// `n` as a small Int, or `None` when it needs a big int.
    pub(crate) fn int(n: i64) -> Option<Value> {
        SmallInt::new(n).map(SmallInt::value)
    }

    pub(crate) const ZERO: Value = Value(INT_ZERO);
    pub(crate) const MINUS_ONE: Value = Value(INT_ZERO - 1);

    /// The small Int `b`.
    #[inline(always)]
    pub(crate) fn byte(b: u8) -> Value {
        Value(INT_ZERO | u64::from(b))
    }

    /// `x` as a Float, or `None` when it is NaN or infinite, which no Float
    /// is (`docs/semantics.md`). So no Float's word is a tagged one.
    #[inline]
    #[expect(
        clippy::eq_op,
        reason = "a number minus itself is 0, and a NaN or an infinity minus itself is a NaN"
    )]
    pub(crate) fn finite(x: f64) -> Option<Value> {
        // `is_finite` looks at the number's bits, and has to fetch them from where it was worked
        // out.
        (x - x == 0.0).then_some(Value(x.to_bits()))
    }

    /// `x` as a Float, for an answer that has to be one. An answer too large
    /// stops at the largest Float, keeping its sign, and one with no answer
    /// at all is `0.0`.
    #[inline]
    pub(crate) fn float(x: f64) -> Value {
        match Value::finite(x) {
            Some(v) => v,
            None => Value::clamped(x),
        }
    }

    /// The Float that stands for a NaN or an infinity. It is out of line so
    /// that [`Self::float`] is one test and a store when `x` is finite.
    #[cold]
    #[inline(never)]
    fn clamped(x: f64) -> Value {
        if x.is_nan() {
            Value(0.0_f64.to_bits())
        } else {
            Value(f64::MAX.copysign(x).to_bits())
        }
    }

    pub(crate) fn bool(b: bool) -> Value {
        if b { Value::TRUE } else { Value::FALSE }
    }

    /// Whether this is a Bool. The words of the two are next to each other.
    #[inline(always)]
    pub(crate) fn is_bool(self) -> bool {
        self.0.wrapping_sub(Value::FALSE.0) <= 1
    }

    /// Which Bool this is, when it is one. The word of `False` is odd.
    #[inline(always)]
    pub(crate) fn truth(self) -> bool {
        self.0 & 1 == 0
    }

    /// The other Bool, when this is one.
    #[inline(always)]
    pub(crate) fn not(self) -> Option<Value> {
        let both = Value::FALSE.0 ^ Value::TRUE.0;
        self.is_bool().then_some(Value(self.0 ^ both))
    }

    /// A function that captures nothing. It needs no heap cell, because its
    /// index says everything about it.
    pub(crate) fn func(f: FuncIdx) -> Value {
        Value(TAG_FUNC | u64::from(f.0))
    }

    /// A heap cell. The value holds the one reference the caller gives it.
    pub(crate) fn cell(c: Cell) -> Value {
        Value(TAG_CELL | c.bits())
    }

    /// The same of a constructor's, by its tag and where it is.
    #[inline(always)]
    pub(crate) fn cell_at(tag: Tag, index: u32) -> Value {
        Value(u64::from(tag.0) << 32 | u64::from(index))
    }

    /// A constructor with no fields, like `None`. It needs no heap cell,
    /// because which constructor it is says everything about it.
    pub(crate) fn nullary(v: VariantRef) -> Value {
        Value(TAG_NULLARY | u64::from(v.variant_idx) << 32 | u64::from(v.type_id.0.cast_unsigned()))
    }

    /// A literal of the loaded program. It is no cell, so holding one is no
    /// reference to count.
    pub(crate) fn frozen(lit: Lit) -> Value {
        Value(TAG_FROZEN | lit.bits())
    }

    /// The word itself, for storing in a heap cell.
    pub(crate) fn bits(self) -> u64 {
        self.0
    }

    /// A word [`Self::bits`] gave.
    pub(crate) fn from_bits(bits: u64) -> Value {
        Value(bits)
    }

    /// The word's top half, which says which variant a constructor is.
    #[inline]
    pub(crate) fn tag(self) -> Tag {
        Tag(high_u32(self.0))
    }

    /// The small Int this word holds, if it holds one.
    #[inline]
    pub(crate) fn small_int(self) -> Option<i64> {
        (self.0 >= TAG_INT).then_some(Value::number(self.0))
    }

    /// Both words' numbers, when both are small Ints. A word is one when its 13 top
    /// bits are all set, so one test of the two words' `&` asks it of both.
    #[inline(always)]
    pub(crate) fn both_small(self, other: Value) -> Option<(SmallInt, SmallInt)> {
        (self.0 & other.0 >= TAG_INT).then_some((
            SmallInt(Value::number(self.0)),
            SmallInt(Value::number(other.0)),
        ))
    }

    /// How far up this word is from the Int 0. It is the number of a small Int that is not below 0.
    /// For a lower one and for anything else it is 2^50 or more, so it is no place in anything.
    #[inline(always)]
    pub(crate) fn past_zero(self) -> u64 {
        self.0.wrapping_sub(INT_ZERO)
    }

    /// This small Int with `by` added. It is for a count, which is far from the highest.
    #[inline]
    pub(crate) fn moved(self, by: i64) -> Value {
        Value(self.0.wrapping_add_signed(by))
    }

    /// [`Self::small_int`], for an operator.
    #[inline(always)]
    pub(crate) fn as_small(self) -> Option<SmallInt> {
        self.small_int().map(SmallInt)
    }

    /// This word, when it is a small Int's.
    #[inline(always)]
    pub(crate) fn int_word(self) -> Option<IntWord> {
        (self.0 >= TAG_INT).then_some(IntWord(self.0))
    }

    /// Both words, when both are small Ints'.
    #[inline(always)]
    pub(crate) fn both_words(self, other: Value) -> Option<(IntWord, IntWord)> {
        (self.0 & other.0 >= TAG_INT).then_some((IntWord(self.0), IntWord(other.0)))
    }

    // Each of these gives the word that its operator makes, when that and what it works on are
    // small Ints. `value/tests.rs` goes over all the edges.

    /// `self + other`.
    #[inline(always)]
    pub(crate) fn plus(self, other: Value) -> Option<Value> {
        // The sum of two small Ints goes round, and has the word of 0 in it twice.
        let (sum, round) = self.0.overflowing_add(other.0);
        let sum = sum.wrapping_sub(INT_ZERO);
        (round && sum >= TAG_INT).then_some(Value(sum))
    }

    /// `self - other`.
    #[inline(always)]
    pub(crate) fn minus(self, other: Value) -> Option<Value> {
        let less = self.0.wrapping_sub(other.0).wrapping_add(INT_ZERO);
        (self.0 & other.0 >= TAG_INT && less >= TAG_INT).then_some(Value(less))
    }

    /// `k - self`.
    #[inline(always)]
    pub(crate) fn taken_from(self, k: SmallInt) -> Option<Value> {
        // That is the word of 0 and `k`, less what `self` is above the word of 0, and twice the
        // word of 0 is `TAG_INT`.
        let less = TAG_INT.wrapping_add_signed(k.0).wrapping_sub(self.0);
        (self.0 >= TAG_INT && less >= TAG_INT).then_some(Value(less))
    }

    /// `self + by`. From the highest word that is no small Int it is too far to one.
    #[inline(always)]
    pub(crate) fn up(self, by: Amount) -> Option<Value> {
        let sum = self.0.wrapping_add(by.0);
        (sum >= TAG_INT).then_some(Value(sum))
    }

    /// `self - by`.
    #[inline(always)]
    pub(crate) fn down(self, by: Amount) -> Option<Value> {
        // The Float 0.0 is the word 0, and one less is the highest word.
        let less = self.0.checked_sub(by.0)?;
        (less >= TAG_INT).then_some(Value(less))
    }

    /// The word as an `f64`, whatever it holds. Every word that is not a
    /// Float is a NaN, so this is for an operation that a NaN cannot get
    /// through (`float.rs`).
    #[inline]
    pub(crate) fn unchecked_float(self) -> f64 {
        f64::from_bits(self.0)
    }

    /// The number that a small Int's word is for.
    #[inline]
    fn number(bits: u64) -> i64 {
        bits.wrapping_sub(INT_ZERO).cast_signed()
    }

    /// The cell this value points at, if it is one.
    pub(crate) fn as_cell(self) -> Option<Cell> {
        (self.0 & TAG == TAG_CELL).then(|| Cell::from_bits(self.0 & PAYLOAD))
    }

    /// Whether any of `words` is a cell.
    // It asks them all and then tests once, so that the compiler asks several at a time.
    #[inline(always)]
    pub(crate) fn any_cell<const N: usize>(words: &[u64; N]) -> bool {
        let mut least = u32::MAX;
        for w in words {
            least = least.min(high_u32(*w) ^ high_u32(TAG_CELL));
        }
        least <= u32::from(u16::MAX)
    }

    /// The literal this value is, if it is one.
    pub(crate) fn as_frozen(self) -> Option<Lit> {
        (self.0 & TAG == TAG_FROZEN).then(|| Lit::from_bits(self.0 & PAYLOAD))
    }

    /// The same, if that is a string.
    #[inline(always)]
    pub(crate) fn as_literal_string(self) -> Option<Lit> {
        // This takes the tag off a literal. What is no literal, and a binary, still has a high bit.
        Lit::string(self.0 ^ TAG_FROZEN)
    }

    /// The function this value is, if it is one that captures nothing.
    pub(crate) fn as_func(self) -> Option<FuncIdx> {
        (self.0 & TAG == TAG_FUNC).then(|| FuncIdx(low_u32(self.0)))
    }

    /// What the word holds. Past the Float test this reads one bit at a
    /// time, which costs a test each and lets a caller that wants one kind
    /// skip the rest: the sign is an Int, bit 49 a literal, bit 50 a cell or a
    /// constructor with no fields, and bit 48 tells each pair apart.
    pub(crate) fn view(self) -> View {
        let bits = self.0;
        if bits & QUIET_NAN != QUIET_NAN {
            return View::Float(f64::from_bits(bits));
        }
        if bits & SIGN != 0 {
            return View::Int(Value::number(bits));
        }
        let payload = bits & PAYLOAD;
        // No constructor makes another tag with bit 49 set, or an immediate
        // other than these four.
        if bits & TAG_BIT_49 != 0 {
            return match self.as_frozen() {
                Some(lit) => View::Frozen(lit),
                None => View::Nil,
            };
        }
        match (bits & TAG_BIT_50 != 0, bits & TAG_BIT_48 != 0) {
            (true, false) => View::Cell(Cell::from_bits(payload)),
            (true, true) => View::Nullary(VariantRef {
                type_id: TypeId(low_u32(payload).cast_signed()),
                variant_idx: low_u16(payload >> 32),
            }),
            (false, true) => View::Func(FuncIdx(low_u32(payload))),
            (false, false) => match payload {
                1 => View::Bool(false),
                2 => View::Bool(true),
                3 => View::EmptyArray,
                _ => View::Nil,
            },
        }
    }
}

impl fmt::Debug for SmallInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.get().fmt(f)
    }
}

impl fmt::Debug for IntWord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Value::number(self.0).fmt(f)
    }
}

impl fmt::Debug for IntCase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.get().fmt(f)
    }
}

impl fmt::Debug for Amount {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for Float {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.value().fmt(f)
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.view().fmt(f)
    }
}

#[cfg(test)]
mod tests;
