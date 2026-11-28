use super::*;
use crate::value::View;

fn float(v: Value) -> f64 {
    match v.view() {
        View::Float(f) => f,
        other => panic!("not a Float: {other:?}"),
    }
}

#[test]
fn no_answer_is_zero_and_too_large_stops_at_the_largest() {
    assert_eq!(float(op(Arith::Div, 1.5, 0.0)), 0.0);
    assert_eq!(float(op(Arith::Div, 0.0, 0.0)), 0.0);
    assert_eq!(float(op(Arith::Rem, 7.5, 0.0)), 7.5);
    assert_eq!(float(op(Arith::Rem, -7.5, 2.0)), -1.5);
    assert_eq!(float(op(Arith::Mul, f64::MAX, 2.0)), f64::MAX);
    assert_eq!(float(op(Arith::Mul, f64::MAX, -2.0)), f64::MIN);
    assert_eq!(float(op(Arith::Sub, f64::MIN, f64::MAX)), f64::MIN);
    // Order is kept, so an overflowed product is still bigger than 1.0.
    let big = float(op(Arith::Mul, 1e300, 1e300));
    assert!(big > 1.0);
}

/// Floats at every edge: both zeros, the smallest and the largest, ones that
/// overflow or vanish together, and ones with no exact form.
fn edges() -> Vec<f64> {
    let each = [
        0.0,
        f64::from_bits(1),
        f64::MIN_POSITIVE,
        f64::EPSILON,
        1.0 / 3.0,
        0.1,
        1.0,
        1.5,
        2.0,
        7.5,
        1e-300,
        1e300,
        9_007_199_254_740_993.0,
        f64::MAX,
    ];
    each.into_iter().flat_map(|x| [x, -x]).collect()
}

const ARITH: [Arith; 5] = [Arith::Add, Arith::Sub, Arith::Mul, Arith::Div, Arith::Rem];
const ORDER: [Order; 4] = [Order::Lt, Order::Le, Order::Gt, Order::Ge];

/// The fast path gives what the rules give, bit for bit, or nothing. It gives
/// nothing exactly when the plain answer is a NaN or an infinity.
#[test]
fn the_fast_path_answers_as_the_rules_do_or_not_at_all() {
    for x in edges() {
        for y in edges() {
            let (a, b) = (Value::float(x), Value::float(y));
            for op in ARITH {
                let plain = match op {
                    Arith::Add => x + y,
                    Arith::Sub => x - y,
                    Arith::Mul => x * y,
                    Arith::Div => x / y,
                    Arith::Rem => x % y,
                };
                match fast(op, a, b) {
                    Some(v) => {
                        assert_eq!(v.bits(), super::op(op, x, y).bits(), "{x:e} {op:?} {y:e}");
                        assert!(plain.is_finite(), "{x:e} {op:?} {y:e}");
                    }
                    None => assert!(!plain.is_finite(), "{x:e} {op:?} {y:e}"),
                }
            }
            for op in ORDER {
                let holds = match op {
                    Order::Lt => x < y,
                    Order::Le => x <= y,
                    Order::Gt => x > y,
                    Order::Ge => x >= y,
                };
                assert_eq!(fast_compare(op, a, b), Some(holds), "{x:e} {op:?} {y:e}");
                assert_eq!(compare(op, x, y), holds, "{x:e} {op:?} {y:e}");
            }
        }
        let negated = fast_neg(Value::float(x)).expect("minus a Float is one");
        assert_eq!(negated.bits(), (-x).to_bits(), "{x:e}");
    }
}

/// A word that is no Float gets through no operator, on either side.
#[test]
fn the_fast_path_answers_nothing_for_a_word_that_is_no_float() {
    let variant = scarlet_ir::core_ir::VariantRef {
        type_id: scarlet_ir::TypeId(263),
        variant_idx: 1,
    };
    let tagged = [
        Value::NIL,
        Value::bool(false),
        Value::bool(true),
        Value::int(0).expect("small"),
        Value::int(-1).expect("small"),
        Value::int((1 << 50) - 1).expect("small"),
        Value::int(-(1 << 50)).expect("small"),
        Value::func(scarlet_ir::core_ir::FuncIdx(3)),
        Value::nullary(variant),
        Value::cell(crate::heap::Cell::from_bits(1)),
    ];
    for t in tagged {
        assert!(fast_neg(t).is_none(), "{t:?}");
        let floats = edges().into_iter().map(Value::float);
        for v in floats.chain(tagged) {
            for op in ARITH {
                assert!(fast(op, t, v).is_none(), "{t:?} {op:?} {v:?}");
                assert!(fast(op, v, t).is_none(), "{v:?} {op:?} {t:?}");
            }
            for op in ORDER {
                assert!(fast_compare(op, t, v).is_none(), "{t:?} {op:?} {v:?}");
                assert!(fast_compare(op, v, t).is_none(), "{v:?} {op:?} {t:?}");
            }
        }
    }
}

/// The loader swaps a constant to the side the instruction holds, which is
/// right because an operator that commutes gives the same bits either way
/// round.
#[test]
fn an_operator_that_commutes_gives_the_same_float_either_way_round() {
    for x in edges() {
        for y in edges() {
            for op in ARITH.into_iter().filter(|op| op.commutes()) {
                let (one, other) = (super::op(op, x, y), super::op(op, y, x));
                assert_eq!(one.bits(), other.bits(), "{x:e} {op:?} {y:e}");
            }
        }
    }
}

#[test]
fn a_float_always_shows_a_point() {
    let shown = |f| String::from_utf8(text(f).to_vec()).expect("text");
    assert_eq!(shown(1.0), "1.0");
    assert_eq!(shown(-0.0), "-0.0");
    assert_eq!(shown(1.5), "1.5");
    assert_eq!(shown(0.1 + 0.2), "0.30000000000000004");
    assert_eq!(shown(1e21), "1000000000000000000000.0");
}

/// Every float whose text could be found another way than its neighbour's: each power of two and
/// of ten and what is next to it, decimals of every length and with a point everywhere,
/// and those halfway between the two shortest decimals that read back as them.
fn shown_floats() -> Vec<f64> {
    let mut all = edges();
    all.extend((-1074..1024).map(|e| 2f64.powi(e)));
    all.extend((-324..309).map(|e| format!("1e{e}").parse::<f64>().expect("a Float")));
    for digits in [
        "5",
        "25",
        "123",
        "999999999999999",
        "123456789012345",
        "9007199254740993",
    ] {
        for cut in 1..=digits.len() {
            for e in -40..40 {
                all.push(format!("{}e{e}", &digits[..cut]).parse().expect("a Float"));
            }
        }
    }
    let halfway = (0..200).map(|k| 2f64.powi(49) + 0.125 * f64::from(k));
    all.extend(halfway);
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    for k in 0..20_000 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        all.push(f64::from_bits(state));
        all.push((state % 1_000_000) as f64 / POWERS[k % 10]);
        all.push((state >> 12 | 1) as f64 / f64::from(1 << (k % 12)));
    }
    let near = |f: f64| [f, f.next_up(), f.next_down()];
    let all = all.into_iter().flat_map(near).filter(|f| f.is_finite());
    all.flat_map(|f| [f, -f]).collect()
}

/// The text of a Float is the standard library's, to the last byte.
#[test]
fn a_float_shows_as_the_standard_library_has_it() {
    let mut quick = 0u32;
    for f in shown_floats() {
        let mut want = f.to_string();
        if !want.contains('.') {
            want.push_str(".0");
        }
        assert_eq!(text(f).as_slice(), want.as_bytes(), "{f:e}");
        assert_eq!(debug(f).as_slice(), format!("{f:?}").as_bytes(), "{f:e}");
        quick += u32::from(short(f).is_some());
    }
    assert!(quick > 10_000, "{quick}");
}

/// A decimal of at most 15 digits with at most 15 of them behind its point is found
/// without the standard library, as its fewest digits.
#[test]
fn a_short_decimal_is_found() {
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let mut numbers = vec![
        1,
        2,
        9,
        10,
        25,
        1000,
        123_456_789_012_345,
        999_999_999_999_999,
    ];
    for k in 0..2000 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        numbers.push(state % 10u64.pow(1 + k % 15));
    }
    for n in numbers {
        for (places, power) in POWERS.iter().enumerate().take(16) {
            let (mut n, mut k) = (n, places);
            let f = n as f64 / power;
            while k > 0 && n % 10 == 0 {
                (n, k) = (n / 10, k - 1);
            }
            assert_eq!(short(f), Some((n, k)), "{f:e}");
            assert_eq!(short(-f), Some((n, k)), "{f:e}");
        }
    }
    // Too large, too small, or too many digits.
    for f in [
        1e15,
        1e15f64.next_up(),
        f64::MAX,
        1e-16,
        1e-15f64.next_down(),
        5e-324,
        1.0 / 3.0,
    ] {
        assert_eq!(short(f), None, "{f:e}");
        assert_eq!(short(-f), None, "{f:e}");
    }
}

/// A whole Float is the Int it is exactly, at each edge of what an integer of some size
/// has room for.
#[test]
fn a_whole_float_becomes_exactly_its_int() {
    let mut heap = Heap::default();
    for f in shown_floats().into_iter().map(f64::trunc) {
        let want = BigInt::from_f64(f).expect("finite");
        let got = to_int(&mut heap, f).expect("room");
        let model = bigint::value(&mut heap, want.clone()).expect("room");
        match (got.as_cell(), model.as_cell()) {
            (Some(got), Some(model)) => {
                assert_eq!(heap.big_int_words(got), heap.big_int_words(model), "{f:e}");
                for cell in [got, model] {
                    heap.release(cell).expect("live");
                }
            }
            (None, None) => assert_eq!(got.bits(), model.bits(), "{f:e}"),
            _ => panic!("{f:e} is {want}"),
        }
    }
    assert_eq!(heap.live(), 0);
}

/// A decimal that one Float operation gives is the one that rounding once gives.
#[test]
fn a_short_decimal_is_rounded_once() {
    let units = [0, 1, 7, 12_345, 999_999_999_999_999, (1 << 50) - 1];
    for units in units.into_iter().flat_map(|n: i64| [n, -n]) {
        for scale in -30..30i64 {
            let want: f64 = format!("{units}e{}", -scale).parse().expect("a Float");
            match of_decimal(units, scale) {
                Some(got) => assert_eq!(got.to_bits(), want.to_bits(), "{units} {scale}"),
                None => assert!(scale.abs() > 22, "{units} {scale}"),
            }
        }
        for scale in [i64::MIN, i64::MAX, 1 << 32] {
            assert_eq!(of_decimal(units, scale), None);
        }
    }
}
