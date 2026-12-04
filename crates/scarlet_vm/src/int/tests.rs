use super::*;
use crate::ops::Order;
use num_bigint::BigInt;

const MIN: i64 = -(1 << 50);
const MAX: i64 = (1 << 50) - 1;
const ARITH: [Arith; 5] = [Arith::Add, Arith::Sub, Arith::Mul, Arith::Div, Arith::Rem];
const COMPARE: [Compare; 6] = [
    Compare::Eq,
    Compare::Ne,
    Compare::LT,
    Compare::LE,
    Compare::GT,
    Compare::GE,
];

fn small(n: i64) -> SmallInt {
    SmallInt::new(n).expect("in range")
}

fn word(n: i64) -> Value {
    small(n).value()
}

/// Small Ints at every edge of an operator: 0, both ends of the range, and
/// factors whose product is at an end or one past it.
fn smalls() -> Vec<i64> {
    let each = [
        0,
        1,
        2,
        3,
        7,
        1 << 13,
        69_069,
        1 << 25,
        (1 << 25) + 1,
        1 << 26,
        1 << 49,
        MAX - 1,
        MAX,
    ];
    let both = each.into_iter().flat_map(|n: i64| [n, -n]);
    both.chain([MIN, MIN + 1]).collect()
}

/// The fast path gives the exact answer when it is a small Int, and nothing
/// when it is not.
#[test]
fn the_fast_path_answers_exactly_the_small_answers() {
    for x in smalls() {
        for y in smalls() {
            let (a, b) = (i128::from(x), i128::from(y));
            for op in ARITH {
                let exact = match op {
                    Arith::Add => a + b,
                    Arith::Sub => a - b,
                    Arith::Mul => a * b,
                    Arith::Div if b == 0 => 0,
                    Arith::Div => a / b,
                    Arith::Rem if b == 0 => a,
                    Arith::Rem => a % b,
                };
                let want = i64::try_from(exact).ok().and_then(Value::int);
                let got = fast(op, word(x), word(y));
                let held = fast_k(op, word(x), small(y));
                assert_eq!(held.map(Value::bits), got.map(Value::bits));
                assert_eq!(
                    got.map(Value::bits),
                    want.map(Value::bits),
                    "{x} {op:?} {y}"
                );
            }
            for op in COMPARE {
                let holds = match op {
                    Compare::Eq => x == y,
                    Compare::Ne => x != y,
                    Compare::Order(Order::Lt) => x < y,
                    Compare::Order(Order::Le) => x <= y,
                    Compare::Order(Order::Gt) => x > y,
                    Compare::Order(Order::Ge) => x >= y,
                };
                assert_eq!(
                    op.holds(small(x).word().cmp(&small(y).word())),
                    holds,
                    "{x} {op:?} {y}"
                );
                assert_eq!(
                    op.swapped().holds(small(y).word().cmp(&small(x).word())),
                    holds
                );
            }
        }
        let want = Value::int(-x);
        assert_eq!(
            fast_neg(word(x)).map(Value::bits),
            want.map(Value::bits),
            "{x}"
        );
    }
}

/// The small Int range is not the same on both sides of 0: it holds `-2^50`
/// and stops one short of `2^50`. So the lowest one over -1, or negated, has
/// an answer that fits an `i64` and is no small Int.
#[test]
fn what_leaves_the_small_range_at_either_end() {
    let (lowest, highest) = (word(MIN), word(MAX));
    let (one, minus_one) = (word(1), word(-1));
    assert!(fast(Arith::Div, lowest, minus_one).is_none());
    assert!(fast_neg(lowest).is_none());
    assert!(fast(Arith::Mul, lowest, minus_one).is_none());
    assert!(fast(Arith::Add, highest, one).is_none());
    assert!(fast(Arith::Sub, lowest, one).is_none());
    assert!(fast(Arith::Sub, word(0), lowest).is_none());
    assert!(fast(Arith::Mul, word(1 << 25), word(1 << 25)).is_none());
    let number = |v: Option<Value>| v.and_then(Value::small_int);
    assert_eq!(
        number(fast(Arith::Mul, word(1 << 25), word(-(1 << 25)))),
        Some(MIN)
    );
    assert_eq!(number(fast(Arith::Div, highest, minus_one)), Some(-MAX));
    assert_eq!(number(fast(Arith::Rem, lowest, minus_one)), Some(0));
    assert_eq!(number(fast(Arith::Rem, lowest, word(0))), Some(MIN));
    assert_eq!(number(fast(Arith::Div, lowest, word(0))), Some(0));
    assert_eq!(number(fast_neg(highest)), Some(-MAX));
}

/// Ints of every size, small, one word, two words and more.
fn sizes() -> Vec<BigInt> {
    let mut all: Vec<BigInt> = smalls().into_iter().map(BigInt::from).collect();
    let past = [
        BigInt::from(MAX) + 1,
        BigInt::from(MAX) + 2,
        BigInt::from(i64::MAX),
        BigInt::from(u64::MAX),
        BigInt::from(u64::MAX) + 1,
        BigInt::from(i128::MAX),
        BigInt::from(i128::MAX) + 1,
        BigInt::from(3) << 200,
    ];
    all.extend(past.into_iter().flat_map(|n| [n.clone(), -n]));
    all
}

/// The slow path is right for operands of every size, each side big or
/// small, and puts every answer in its one form.
#[test]
fn the_slow_path_agrees_with_num_bigint() {
    let mut heap = Heap::default();
    let all = sizes();
    let number = |heap: &Heap, v: Value| read(heap, v).expect("an Int").big();
    for a in &all {
        for b in &all {
            let (x, y) = (
                bigint::value(&mut heap, a.clone()).expect("room"),
                bigint::value(&mut heap, b.clone()).expect("room"),
            );
            for op in ARITH {
                let exact = match op {
                    Arith::Add => a + b,
                    Arith::Sub => a - b,
                    Arith::Mul => a * b,
                    Arith::Div => a.checked_div(b).unwrap_or_default(),
                    Arith::Rem if b.sign() == num_bigint::Sign::NoSign => a.clone(),
                    Arith::Rem => a % b,
                };
                let got = super::op(&mut heap, op, x, y).expect("room");
                assert_eq!(number(&heap, got), exact, "{a} {op:?} {b}");
                let fits = exact.to_i64().and_then(Value::int).is_some();
                assert_eq!(got.small_int().is_some(), fits, "{a} {op:?} {b}");
                // A big answer is a cell of its own, so giving it up leaves
                // both operands.
                if let Some(cell) = got.as_cell() {
                    assert!(x.as_cell() != Some(cell) && y.as_cell() != Some(cell));
                    assert_eq!(heap.release(cell), Ok(()));
                }
            }
            for op in COMPARE {
                let holds = op.holds(a.cmp(b));
                assert_eq!(compare(&heap, op, x, y), Ok(holds), "{a} {op:?} {b}");
            }
            for cell in [x, y].into_iter().filter_map(Value::as_cell) {
                assert_eq!(heap.release(cell), Ok(()));
            }
            assert_eq!(heap.live(), 0, "{a} {b}");
        }
    }
}

/// So is a negate, whose answer is a cell of its own or none.
#[test]
fn a_negate_agrees_with_num_bigint() {
    let mut heap = Heap::default();
    for n in sizes() {
        let x = bigint::value(&mut heap, n.clone()).expect("room");
        let got = neg(&mut heap, x).expect("room");
        assert_eq!(read(&heap, got).expect("an Int").big(), -&n, "-{n}");
        let fits = (-&n).to_i64().and_then(Value::int).is_some();
        assert_eq!(got.small_int().is_some(), fits, "-{n}");
        for cell in [x, got].into_iter().filter_map(Value::as_cell) {
            assert_eq!(heap.release(cell), Ok(()));
        }
        assert_eq!(heap.live(), 0, "-{n}");
    }
    let nil = neg(&mut heap, Value::NIL).map(Value::bits);
    assert_eq!(nil, Err(Stop::broken(Broken::IntOperation(View::Nil))));
}

#[test]
fn an_int_becomes_the_nearest_float() {
    let mut heap = Heap::default();
    let mut float = |n: BigInt| {
        let v = bigint::value(&mut heap, n).expect("room");
        to_float(&heap, v).map(Value::bits)
    };
    let bits = |x: f64| Ok(x.to_bits());
    assert_eq!(float(BigInt::from(0)), bits(0.0));
    assert_eq!(float(BigInt::from(MIN)), bits(-1_125_899_906_842_624.0));
    assert_eq!(float(BigInt::from(1_i64 << 60)), bits((2.0_f64).powi(60)));
    // Halfway between two Floats, and one past it.
    let half: BigInt = (BigInt::from(1) << 53) + 1;
    assert_eq!(float(half.clone()), bits(9_007_199_254_740_992.0));
    assert_eq!(float(half + 2), bits(9_007_199_254_740_996.0));
    let huge: BigInt = BigInt::from(1) << 2000;
    assert_eq!(float(huge.clone()), bits(f64::MAX));
    assert_eq!(float(-huge), bits(f64::MIN));
    let nil = to_float(&heap, Value::NIL).map(Value::bits);
    assert_eq!(nil, Err(Broken::IntOperation(View::Nil).into()));
}

/// Ints where a conversion changes its way: both sides of the small Int's ends, of 64 and
/// of 128 bits, of 2^53 and of where a Float rounds, and much longer ones.
fn converted() -> Vec<BigInt> {
    let mut all: Vec<BigInt> = Vec::new();
    for bit in [
        0, 1, 8, 49, 50, 51, 53, 54, 62, 63, 64, 65, 100, 126, 127, 128, 129, 400,
    ] {
        let n = BigInt::from(1) << bit;
        for by in -3..4 {
            all.push(&n + by);
        }
    }
    for e in 0..45 {
        let n = BigInt::from(10).pow(e);
        all.extend([&n - 1, &n + 1, &n * 7, n]);
    }
    // Halfway between two Floats, and next to it.
    for bit in [54, 55, 60, 63] {
        let half = (BigInt::from(1) << bit) + (BigInt::from(1) << (bit - 53));
        for by in -1..2 {
            all.push(&half + by);
            all.push(&half * 3 + by);
        }
    }
    let minus: Vec<BigInt> = all.iter().map(|n| -n).collect();
    all.extend(minus);
    all
}

/// Every Int is written as `num-bigint` writes it, and read back as itself.
#[test]
fn an_int_of_any_size_is_written_and_read_exactly() {
    let mut heap = Heap::default();
    for n in converted() {
        let v = bigint::value(&mut heap, n.clone()).expect("room");
        let want = n.to_string();
        let made = string(&mut heap, v).expect("room");
        let text = text::of_cell(&heap, made).expect("a string");
        assert_eq!(text.bytes(), want.as_bytes());
        let mut out = b"in".to_vec();
        write(&heap, v, &mut out).expect("an Int");
        assert_eq!(out, format!("in{want}").as_bytes());
        for base in [Base::Dec, Base::Hex] {
            let cell = binary(&mut heap, v, base).expect("room");
            let bits = binary::bits(&heap, Value::cell(cell)).expect("a binary");
            let want = n.to_str_radix(base.radix());
            assert_eq!(binary::bytes(&heap, bits), want.as_bytes());
            heap.release(cell).expect("live");
        }
        let nearest: f64 = want.parse().expect("a Float");
        let got = to_float(&heap, v).expect("an Int");
        assert_eq!(got.bits(), Value::float(nearest).bits(), "{n}");

        let zeros = want.replace('-', "-000");
        let plus = format!("+{}", want.replace('-', ""));
        for (text, n) in [
            (want, &n),
            (zeros, &n),
            (plus, &n.magnitude().clone().into()),
        ] {
            let s = heap.string(text.as_bytes()).expect("room");
            let read = parse(&mut heap, Value::cell(s)).expect("room");
            let read = read.expect("a number");
            assert_eq!(
                &super::read(&heap, read).expect("an Int").big(),
                n,
                "{text}"
            );
            // One number has one form.
            let same = bigint::value(&mut heap, n.clone()).expect("room");
            assert_eq!(same.as_cell().is_some(), read.as_cell().is_some(), "{text}");
            for v in [Some(read), Some(same), Some(Value::cell(s))]
                .into_iter()
                .flatten()
            {
                if let Some(cell) = v.as_cell() {
                    heap.release(cell).expect("live");
                }
            }
        }
        for cell in [Some(made), v.as_cell()].into_iter().flatten() {
            heap.release(cell).expect("live");
        }
    }
    assert_eq!(heap.live(), 0);
}

/// What is no Int in decimal is none, whatever its length, and nothing is made for it.
#[test]
fn a_string_that_is_no_int_reads_as_none() {
    let mut heap = Heap::default();
    let long = "1".repeat(50);
    let texts = [
        "",
        "+",
        "-",
        "+-1",
        "--1",
        "-+1",
        " 1",
        "1 ",
        "1_000",
        "_1",
        "1_",
        "0x10",
        "1.0",
        "1e3",
        "\u{661}",
        "\u{ff11}\u{ff12}",
        "1\n",
        "\0",
        "1\0",
        "a",
        "/",
        ":",
        "12345678a",
        "+ 1",
    ];
    let long = ["_", "-", "+", " ", "x", "\u{661}"]
        .map(|c| [format!("{long}{c}"), format!("{c}{c}{long}")]);
    let texts = texts
        .into_iter()
        .map(String::from)
        .chain(long.into_iter().flatten());
    for text in texts {
        let s = heap.string(text.as_bytes()).expect("room");
        let made = heap.made();
        assert!(
            matches!(parse(&mut heap, Value::cell(s)), Ok(None)),
            "{text:?}"
        );
        assert_eq!(heap.made(), made);
        if !text.starts_with(['+', '-']) {
            for base in [Base::Dec, Base::Hex] {
                let read = of_digits(text.as_bytes(), base);
                let digits = !text.is_empty() && text.chars().all(|c| c.is_digit(base.radix()));
                assert_eq!(read.is_some(), digits, "{text:?}");
            }
        }
        heap.release(s).expect("live");
    }
    for sign in ["+7", "-7"] {
        for base in [Base::Dec, Base::Hex] {
            let read = of_digits(sign.as_bytes(), base);
            assert!(read.is_none(), "{sign}");
        }
    }
    for len in [1, 8, 31, 32, 38, 39, 60] {
        let text = "9f".repeat(len).split_off(len);
        let read = of_digits(text.as_bytes(), Base::Hex).expect("a number");
        let read = read.value(&mut heap).expect("room");
        let read = super::read(&heap, read).expect("an Int").big();
        assert_eq!(
            Some(read),
            BigInt::parse_bytes(text.as_bytes(), 16),
            "{text}"
        );
    }
}

/// A conversion that finds no room stops and leaves nothing, and one of a value that is no
/// Int says so.
#[test]
fn a_conversion_with_no_room_or_no_int_stops() {
    for (n, room) in [(BigInt::from(1u64 << 60), 3), (BigInt::from(10).pow(60), 9)] {
        let mut heap = Heap::limited(1 + room + 1);
        let v = bigint::value(&mut heap, n).expect("room");
        assert_eq!(string(&mut heap, v), Err(Stop::HeapFull));
        assert_eq!(binary(&mut heap, v, Base::Dec), Err(Stop::HeapFull));
        assert_eq!(binary(&mut heap, v, Base::Hex), Err(Stop::HeapFull));
        assert_eq!(heap.live(), 1);
    }
    for text in ["1234567890123456789", &"9".repeat(70)] {
        let mut heap = Heap::limited(1 + 2 + text.len().div_ceil(8) + 1);
        let s = heap.string(text.as_bytes()).expect("room");
        let read = parse(&mut heap, Value::cell(s));
        assert!(matches!(read, Err(Stop::HeapFull)), "{text}");
        assert_eq!(heap.live(), 1);
    }
    let mut heap = Heap::default();
    let s = Value::cell(heap.string(b"7").expect("room"));
    for v in [Value::NIL, Value::float(1.0), s] {
        let wrong = Stop::broken(Broken::IntOperation(v.view()));
        assert_eq!(string(&mut heap, v).err().as_ref(), Some(&wrong));
        assert_eq!(binary(&mut heap, v, Base::Hex).err().as_ref(), Some(&wrong));
        assert_eq!(
            write(&heap, v, &mut Vec::new()).err().as_ref(),
            Some(&wrong)
        );
        assert_eq!(
            to_float(&heap, v).err().map(Stop::from).as_ref(),
            Some(&wrong)
        );
    }
}
