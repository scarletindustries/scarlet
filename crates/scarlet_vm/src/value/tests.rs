use super::*;

impl Amount {
    /// `n`, which is one.
    pub(crate) fn of(n: i64) -> Amount {
        Amount::new(SmallInt::new(n).expect("small")).expect("not below 0")
    }
}

impl IntWord {
    /// The word of `n`, which is small.
    pub(crate) fn of(n: i64) -> IntWord {
        SmallInt::new(n).expect("small").word()
    }
}

fn nullary(t: i32, v: u16) -> VariantRef {
    VariantRef {
        type_id: TypeId(t),
        variant_idx: v,
    }
}

/// A value of every kind that is not a Float, at the ends of what each
/// constructor takes.
fn tagged() -> Vec<Value> {
    let ints = [0, 1, -1, 42, -42, SMALL_INT_MIN, SMALL_INT_MAX];
    let funcs = [0, 7, u32::MAX];
    // An index, with a variant above it.
    let cells = [0, 1, 1 << 30, u64::from(u32::MAX), 7 << 32 | 9, PAYLOAD];
    let nullaries = [
        (0, 0),
        (263, 1),
        (i32::MAX, u16::MAX),
        (-1, 7),
        (i32::MIN, 0),
    ];
    let mut all = vec![
        Value::NIL,
        Value::bool(false),
        Value::bool(true),
        Value::EMPTY_ARRAY,
    ];
    all.extend(ints.iter().filter_map(|&n| Value::int(n)));
    all.extend(funcs.iter().map(|&f| Value::func(FuncIdx(f))));
    all.extend(cells.iter().map(|&c| Value::cell(Cell::from_bits(c))));
    all.extend(
        nullaries
            .iter()
            .map(|&(t, v)| Value::nullary(nullary(t, v))),
    );
    // A string and a binary at each end of where one can be.
    let literals = [0, u64::from(u32::MAX), 1 << 32, 1 << 32 | 9];
    all.extend(literals.map(|l| Value::frozen(Lit::from_bits(l))));
    assert_eq!(all.len(), 29);
    all
}

#[test]
fn small_ints_round_trip_at_both_ends() {
    for n in [0, 1, -1, 42, -42, SMALL_INT_MIN, SMALL_INT_MAX] {
        let v = Value::int(n).expect("in range");
        assert_eq!(v.view(), View::Int(n));
        assert_eq!(v.small_int(), Some(n));
        assert!(v.as_cell().is_none());
    }
    assert_eq!(SMALL_INT_MIN, -1_125_899_906_842_624);
    assert_eq!(SMALL_INT_MAX, 1_125_899_906_842_623);
}

#[test]
fn an_int_past_either_end_needs_a_big_int() {
    assert!(Value::int(SMALL_INT_MAX + 1).is_none());
    assert!(Value::int(SMALL_INT_MIN - 1).is_none());
    assert!(Value::int(i64::MAX).is_none());
    assert!(Value::int(i64::MIN).is_none());
}

#[test]
fn immediates_and_functions_are_themselves() {
    assert_eq!(Value::NIL.view(), View::Nil);
    assert_eq!(Value::bool(true).view(), View::Bool(true));
    assert_eq!(Value::bool(false).view(), View::Bool(false));
    assert_eq!(Value::EMPTY_ARRAY.view(), View::EmptyArray);
    assert_eq!(Value::func(FuncIdx(7)).view(), View::Func(FuncIdx(7)));
    assert_eq!(
        Value::func(FuncIdx(u32::MAX)).view(),
        View::Func(FuncIdx(u32::MAX))
    );
}

#[test]
fn a_cell_is_itself() {
    for bits in [0, 1, 1 << 30, u64::from(u32::MAX)] {
        let cell = Cell::from_bits(bits);
        let v = Value::cell(cell);
        assert_eq!(v.view(), View::Cell(cell));
        assert_eq!(v.as_cell(), Some(cell));
        assert!(v.small_int().is_none());
    }
}

#[test]
fn a_float_is_never_nan_or_infinite() {
    assert_eq!(Value::float(f64::NAN).view(), View::Float(0.0));
    assert_eq!(Value::float(-f64::NAN).view(), View::Float(0.0));
    assert_eq!(Value::float(f64::INFINITY).view(), View::Float(f64::MAX));
    assert_eq!(
        Value::float(f64::NEG_INFINITY).view(),
        View::Float(f64::MIN)
    );
    assert_eq!(Value::float(-2.5).view(), View::Float(-2.5));
    // `-0.0` stays itself, sign and all.
    assert_eq!(Value::float(-0.0).bits(), (-0.0_f64).to_bits());
}

/// `finite` refuses exactly what is not a Float, and changes nothing
/// else. The NaNs are the two a chip makes, a signalling one, and one
/// carrying each tagged word's bits.
#[test]
fn finite_lets_in_every_float_and_nothing_else() {
    let floats = [
        0.0,
        -0.0,
        1.5,
        -1.5,
        f64::MAX,
        f64::MIN,
        f64::MIN_POSITIVE,
        -f64::MIN_POSITIVE,
        f64::from_bits(1),
        -f64::from_bits(1),
        f64::EPSILON,
    ];
    for x in floats {
        let v = Value::finite(x).expect("finite");
        assert_eq!(v.bits(), x.to_bits(), "{x:e}");
        assert_eq!(v.view(), View::Float(x), "{x:e}");
        assert_eq!(Value::float(x).bits(), x.to_bits(), "{x:e}");
    }
    let refused = [
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        f64::from_bits(0x7FF8_0000_0000_0000),
        f64::from_bits(0xFFF8_0000_0000_0000),
        f64::from_bits(0x7FF0_0000_0000_0001),
        f64::from_bits(0xFFF0_0000_0000_0001),
    ];
    for x in refused {
        assert!(Value::finite(x).is_none(), "{:#x}", x.to_bits());
    }
    for v in tagged() {
        assert!(Value::finite(f64::from_bits(v.bits())).is_none(), "{v:?}");
    }
    // Every sign and exponent there is.
    for top in 0..=u64::from(u16::MAX) {
        for low in [0, 1, PAYLOAD] {
            let x = f64::from_bits(top << 48 | low);
            let got = Value::finite(x).map(Value::bits);
            assert_eq!(got, x.is_finite().then_some(x.to_bits()), "{x:e}");
        }
    }
    // What this machine's own divide gives for an answer that is none.
    let zero = std::hint::black_box(0.0_f64);
    assert!(Value::finite(zero / zero).is_none());
    assert!(Value::finite(1.0 / zero).is_none());
    assert!(Value::finite(f64::MAX * std::hint::black_box(2.0)).is_none());
}

/// The top half of a word tells the variants of one type apart, with fields
/// or without, and nothing in the bottom half has a part in it.
#[test]
fn a_tag_is_a_variant_with_fields_or_without() {
    let mut seen = std::collections::BTreeSet::new();
    for variant in 0..=u16::MAX {
        let with = Tag::of_cell(variant);
        assert_eq!(with.parts(), (variant, true));
        for index in [0, 1, 1 << 30, u64::from(u32::MAX)] {
            let cell = Cell::from_bits(u64::from(variant) << 32 | index);
            assert_eq!(Value::cell(cell).tag(), with);
        }
        let without = Value::nullary(nullary(0, variant)).tag();
        assert_eq!(without.parts(), (variant, false));
        for t in [1, 263, -1, i32::MIN, i32::MAX] {
            assert_eq!(Value::nullary(nullary(t, variant)).tag(), without);
        }
        assert!(seen.insert(with.0) && seen.insert(without.0));
    }
    // No other kind of value has the tag of a constructor of any variant.
    let others = [
        Value::NIL,
        Value::bool(true),
        Value::EMPTY_ARRAY,
        Value::func(FuncIdx(7)),
        Value::int(-1).expect("small"),
        Value::int(0).expect("small"),
        Value::float(1.5),
        Value::float(-f64::MAX),
        Value::frozen(Lit::from_bits(0)),
        Value::frozen(Lit::from_bits(1 << 32)),
    ];
    for v in others {
        assert!(!seen.contains(&v.tag().0), "{v:?}");
    }
}

#[test]
fn only_a_function_with_no_captures_is_one() {
    for v in tagged() {
        let want = match v.view() {
            View::Func(f) => Some(f),
            View::Float(_)
            | View::Int(_)
            | View::Nil
            | View::Bool(_)
            | View::EmptyArray
            | View::Cell(_)
            | View::Nullary(_)
            | View::Frozen(_) => None,
        };
        assert_eq!(v.as_func(), want, "{v:?}");
    }
}

#[test]
fn a_nullary_constructor_keeps_its_type_and_variant() {
    for (t, v) in [
        (0, 0),
        (263, 1),
        (i32::MAX, u16::MAX),
        (-1, 7),
        (i32::MIN, 0),
    ] {
        let variant = nullary(t, v);
        assert_eq!(Value::nullary(variant).view(), View::Nullary(variant));
    }
}

/// The layout rests on this. A Float operation handed a tagged word gets
/// a NaN, so its answer is a NaN, and `finite` refuses it.
#[test]
fn every_tagged_word_is_a_nan() {
    for v in tagged() {
        assert!(f64::from_bits(v.bits()).is_nan(), "{v:?}");
        assert!(!matches!(v.view(), View::Float(_)), "{v:?}");
    }
    // Over the whole word, not only what the constructors make: every
    // top 16 bits there are, above a few payloads.
    let payloads = [0, 1, 2, 3, 1 << 31, 1 << 32, 1 << 47, PAYLOAD];
    for top in 0..=u64::from(u16::MAX) {
        for low in payloads {
            let bits = top << 48 | low;
            let x = f64::from_bits(bits);
            match Value::from_bits(bits).view() {
                View::Float(f) => assert_eq!(f.to_bits(), bits),
                tagged @ (View::Int(_)
                | View::Nil
                | View::Bool(_)
                | View::EmptyArray
                | View::Func(_)
                | View::Cell(_)
                | View::Nullary(_)
                | View::Frozen(_)) => assert!(x.is_nan(), "{bits:#x} is {tagged:?}"),
            }
            if x.is_finite() {
                assert_eq!(Value::from_bits(bits).view(), View::Float(x));
            }
            // The short tests agree with `view` on every word.
            let v = Value::from_bits(bits);
            assert_eq!(
                v.as_cell().map(View::Cell),
                Some(v.view()).filter(|v| matches!(v, View::Cell(_))),
                "{bits:#x}"
            );
            assert_eq!(
                v.as_frozen().map(View::Frozen),
                Some(v.view()).filter(|v| matches!(v, View::Frozen(_))),
                "{bits:#x}"
            );
            assert_eq!(
                v.small_int().map(View::Int),
                Some(v.view()).filter(|v| matches!(v, View::Int(_))),
                "{bits:#x}"
            );
        }
    }
}

/// What the table at the top of this file says a word holds, read off
/// its top 16 bits the long way. A tag the table gives to nothing, and an
/// immediate past the empty array, reads as `Nil`.
fn by_the_table(bits: u64) -> View {
    let payload = bits & PAYLOAD;
    let low_32 = u32::try_from(payload & 0xFFFF_FFFF).expect("32 bits");
    match bits >> 48 {
        0xFFF8..=0xFFFF => {
            let above = i64::try_from(bits - (0xFFF8 << 48)).expect("51 bits");
            View::Int(SMALL_INT_MIN + above)
        }
        0x7FF8 => match payload {
            1 => View::Bool(false),
            2 => View::Bool(true),
            3 => View::EmptyArray,
            _ => View::Nil,
        },
        0x7FF9 => View::Func(FuncIdx(low_32)),
        0x7FFC => View::Cell(Cell::from_bits(payload)),
        0x7FFD => View::Nullary(nullary(
            low_32.cast_signed(),
            u16::try_from(payload >> 32).expect("16 bits"),
        )),
        0x7FFE => View::Frozen(Lit::from_bits(payload)),
        0x7FFA | 0x7FFB | 0x7FFF => View::Nil,
        _ => View::Float(f64::from_bits(bits)),
    }
}

/// `view` reads the tags a bit at a time, and this checks it against the
/// table for every top 16 bits there are, the tags and immediates that
/// no constructor makes among them. A new kind of word changes its row
/// in `by_the_table`, and this fails until `view` reads it.
#[test]
fn view_reads_every_word_as_the_table_says() {
    // A Float goes by its bits, because a word outside the tags may be a
    // NaN, which is not equal to itself.
    let float_bits = |v: View| match v {
        View::Float(f) => Some(f.to_bits()),
        View::Int(_)
        | View::Nil
        | View::Bool(_)
        | View::EmptyArray
        | View::Func(_)
        | View::Cell(_)
        | View::Nullary(_)
        | View::Frozen(_) => None,
    };
    let payloads = [0, 1, 2, 3, 4, 1 << 31, 1 << 32, 1 << 47, PAYLOAD];
    for top in 0..=u64::from(u16::MAX) {
        for low in payloads {
            let bits = top << 48 | low;
            let got = Value::from_bits(bits).view();
            let want = by_the_table(bits);
            assert_eq!(float_bits(got), float_bits(want), "{bits:#x}");
            if float_bits(want).is_none() {
                assert_eq!(got, want, "{bits:#x}");
            }
        }
    }
}

/// No two kinds share a word: each constructor's word reads back as what
/// went in, so the tags do not overlap each other or the small Ints.
#[test]
fn each_kind_has_its_own_words() {
    let all = tagged();
    for (i, a) in all.iter().enumerate() {
        for b in all.iter().skip(i.saturating_add(1)) {
            assert_ne!(a.bits(), b.bits(), "{a:?} and {b:?}");
            assert_ne!(a.view(), b.view());
        }
    }
}

/// The two words the file's header names: a NaN from either chip would
/// read as a value of another type.
#[test]
fn a_stray_nan_would_be_nil_or_an_int() {
    let arm = Value::from_bits(0x7FF8_0000_0000_0000);
    let x86 = Value::from_bits(0xFFF8_0000_0000_0000);
    assert_eq!(arm.view(), View::Nil);
    assert_eq!(x86.view(), View::Int(SMALL_INT_MIN));
    assert_eq!(arm.bits(), Value::NIL.bits());
    let lowest = Value::int(SMALL_INT_MIN);
    assert_eq!(Some(x86.bits()), lowest.map(Value::bits));
}

/// Words of every kind there is, with those at the ends of each, and Floats next to 0 on both
/// sides, the largest, and those whose words are near the small Ints'.
fn words() -> Vec<Value> {
    let floats = [0.0, 1.5, f64::MAX, f64::MIN_POSITIVE, f64::from_bits(1)];
    let near_zero = (0..52).map(|bit| f64::from_bits(1 << bit));
    let floats = floats.into_iter().chain(near_zero);
    let floats = floats.flat_map(|x| [x, -x, x.next_up(), -x.next_up()]);
    let mut all: Vec<Value> = floats.map(Value::float).collect();
    all.extend(tagged());
    all.extend([Value::UNSET, Value::POISON]);
    all.extend(ints().into_iter().filter_map(Value::int));
    all
}

/// Small Ints around each power of two, which are at every edge there is.
fn ints() -> Vec<i64> {
    let powers = (0..=50).map(|bit| 1 << bit);
    let mut all: Vec<i64> = powers
        .flat_map(|n: i64| [n - 1, n, n + 1])
        .flat_map(|n| [n, -n])
        .collect();
    all.retain(|n| (SMALL_INT_MIN..=SMALL_INT_MAX).contains(n));
    all
}

/// The answer an operator has for two words that should be small Ints, worked out the long way.
fn answer(a: Value, b: Value, op: fn(i64, i64) -> i64) -> Option<u64> {
    let (View::Int(a), View::Int(b)) = (a.view(), b.view()) else {
        return None;
    };
    Value::int(op(a, b)).map(Value::bits)
}

fn bits(v: Option<Value>) -> Option<u64> {
    v.map(Value::bits)
}

/// The tests of an addition and a subtraction look at what they have made. They refuse every word
/// that is no small Int, on either side, and every answer that is none.
#[test]
fn a_sum_is_right_or_refused_whatever_the_words_are() {
    let words = words();
    for a in &words {
        for b in &words {
            let what = || format!("{a:?} {b:?}");
            assert_eq!(bits(a.plus(*b)), answer(*a, *b, |a, b| a + b), "{}", what());
            assert_eq!(
                bits(a.minus(*b)),
                answer(*a, *b, |a, b| a - b),
                "{}",
                what()
            );
        }
        for n in ints() {
            let k = SmallInt::new(n).expect("small");
            let from = answer(*a, k.value(), |a, n| n - a);
            assert_eq!(bits(a.taken_from(k)), from, "{n} - {a:?}");
            let Some(by) = Amount::new(k) else {
                assert!(n < 0, "{n}");
                continue;
            };
            assert_eq!(by.value().small_int(), Some(n));
            let (up, down) = (bits(a.up(by)), bits(a.down(by)));
            assert_eq!(up, answer(*a, k.value(), |a, n| a + n), "{a:?} + {n}");
            assert_eq!(down, answer(*a, k.value(), |a, n| a - n), "{a:?} - {n}");
        }
    }
}

/// The same of two million pairs of words that a value may be, from a generator that gives the same
/// ones each time.
#[test]
fn a_sum_is_right_or_refused_for_words_at_random() {
    let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    // Half of them are small Ints, and a fourth have a number of few bits.
    let mut word = || {
        let (way, bits) = (next(), next());
        let few = bits >> (way >> 8 & 63);
        match way & 7 {
            0..=3 => Value(TAG_INT | bits),
            4 => Value(INT_ZERO | few >> 14),
            5 => Value::float(f64::from_bits(few)),
            _ => Value::float(f64::from_bits(bits)),
        }
    };
    for _ in 0..2_000_000 {
        let (a, b) = (word(), word());
        let what = || format!("{a:?} {b:?}");
        assert_eq!(bits(a.plus(b)), answer(a, b, |a, b| a + b), "{}", what());
        assert_eq!(bits(a.minus(b)), answer(a, b, |a, b| a - b), "{}", what());
        if let Some(k) = b.as_small() {
            assert_eq!(
                bits(a.taken_from(k)),
                answer(b, a, |b, a| b - a),
                "{}",
                what()
            );
            if let Some(by) = Amount::new(k) {
                assert_eq!(bits(a.up(by)), answer(a, b, |a, b| a + b), "{}", what());
                assert_eq!(bits(a.down(by)), answer(a, b, |a, b| a - b), "{}", what());
            }
        }
    }
}

/// Two words are both small Ints exactly when their `&` is one, which is the test an Int
/// instruction makes on its two operands at once. The words stand in the order of the numbers.
#[test]
fn two_small_ints_are_told_by_one_and() {
    let words = words();
    for a in &words {
        assert_eq!(a.as_small().map(SmallInt::get), a.small_int(), "{a:?}");
        assert_eq!(a.int_word().map(IntWord::get), a.small_int(), "{a:?}");
        for b in &words {
            let both = a.small_int().zip(b.small_int());
            let got = a.both_small(*b).map(|(x, y)| (x.get(), y.get()));
            assert_eq!(got, both, "{a:?} {b:?}");
            let got = a.both_words(*b);
            assert_eq!(got.map(|(x, y)| (x.get(), y.get())), both, "{a:?} {b:?}");
            let order = both.map(|(x, y)| x.cmp(&y));
            assert_eq!(got.map(|(x, y)| x.cmp(&y)), order, "{a:?} {b:?}");
        }
    }
}

/// A small Int is one number in each form that an instruction has it in.
#[test]
fn a_small_int_is_the_same_number_in_every_form() {
    for n in ints() {
        let k = SmallInt::new(n).expect("small");
        let word = Value::int(n).map(Value::bits);
        assert_eq!((k.get(), Some(k.value().bits())), (n, word));
        assert_eq!((k.word().get(), Some(k.word().value().bits())), (n, word));
        if let Some(by) = Amount::new(k) {
            assert_eq!((by.get(), Some(by.value().bits())), (n, word));
        }
    }
    assert!(SmallInt::new(SMALL_INT_MAX + 1).is_none());
    assert!(SmallInt::new(SMALL_INT_MIN - 1).is_none());
    for b in 0..=u8::MAX {
        assert_eq!(Value::byte(b).small_int(), Some(i64::from(b)));
    }
    assert_eq!(Value::ZERO.small_int(), Some(0));
    assert_eq!(Value::MINUS_ONE.small_int(), Some(-1));
}

#[test]
fn a_moved_count_is_the_sum() {
    for n in [0, 1, 7, 1 << 32] {
        for by in [-1, 0, 1, 40] {
            let count = Value::int(n).expect("small");
            assert_eq!(count.moved(by).small_int(), Some(n + by));
        }
    }
}

/// What a `match` names is a small Int's word only when it is one, though it is held as one. A
/// number past them all may have the word of another value.
#[test]
fn a_case_is_no_small_int_but_its_own() {
    let far = [i64::MIN, i64::MAX, SMALL_INT_MIN - 1, SMALL_INT_MAX + 1];
    // Those that have the words of other values.
    let others = words().into_iter().map(|v| Value::number(v.bits()));
    for n in far.into_iter().chain(others).chain(ints()) {
        let case = IntCase::new(n);
        assert_eq!(case.get(), n);
        assert_eq!(case.is_small(), Value::int(n).is_some(), "{n}");
        for w in words().into_iter().filter_map(Value::int_word) {
            assert_eq!(case.is(w), w.get() == n, "{n} {w:?}");
        }
    }
}

/// A Bool is told by its word alone, and so is which of the two it is.
#[test]
fn a_bool_is_one_of_two_words() {
    for v in words() {
        let other = match v.view() {
            View::Bool(b) => {
                assert_eq!(v.truth(), b);
                Some(Value::bool(!b).bits())
            }
            View::Float(_)
            | View::Int(_)
            | View::Nil
            | View::EmptyArray
            | View::Func(_)
            | View::Cell(_)
            | View::Nullary(_)
            | View::Frozen(_) => None,
        };
        assert_eq!(v.is_bool(), other.is_some(), "{v:?}");
        assert_eq!(bits(v.not()), other, "{v:?}");
    }
}

/// A word's place is its number when that is a small Int from 0 up, and past everything else.
#[test]
fn what_is_no_index_is_past_the_end() {
    for v in words() {
        match v.small_int() {
            Some(n) if n >= 0 => assert_eq!(v.past_zero(), n.cast_unsigned()),
            Some(_) | None => assert!(v.past_zero() >= 1 << 50, "{v:?}"),
        }
    }
}

/// A word is found to be a cell wherever it is among others, and nothing else is.
#[test]
fn a_cell_is_found_among_words() {
    fn of<const N: usize>(others: &[u64], cells: &[u64]) {
        for other in others {
            assert!(!Value::any_cell(&[*other; N]), "{other:x}");
            for (i, cell) in (0..N).zip(cells.iter().cycle()) {
                let mut words = [*other; N];
                words[i] = *cell;
                assert!(Value::any_cell(&words), "{other:x} {i}");
            }
        }
    }
    let cells = [
        TAG_CELL,
        TAG_CELL | 1,
        TAG_CELL | PAYLOAD,
        TAG_CELL | 1 << 47,
    ];
    let tags = [
        TAG_INT,
        INT_ZERO,
        TAG_IMMEDIATE,
        TAG_FUNC,
        TAG_NULLARY,
        TAG_FROZEN,
        0,
        TAG_CELL - 1,
        TAG_CELL + (1 << 48),
        TAG_CELL | SIGN,
        u64::MAX,
        1.5f64.to_bits(),
        (-f64::MAX).to_bits(),
    ];
    let others: Vec<u64> = tags
        .into_iter()
        .flat_map(|t| [t, t | 1, t | 1 << 40])
        .collect();
    let others: Vec<u64> = others.into_iter().filter(|w| w & TAG != TAG_CELL).collect();
    of::<4>(&others, &cells);
    of::<8>(&others, &cells);
    of::<16>(&others, &cells);
    of::<32>(&others, &cells);
}
