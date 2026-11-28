use super::*;

/// Numbers at every edge of the digits: each power of ten and its neighbours, where
/// another word begins, and the ends of the integer types.
fn numbers() -> Vec<u64> {
    let mut all: Vec<u64> = (0..2000).collect();
    for e in 0..20 {
        let power = 10u64.pow(e);
        for n in [power, power.wrapping_mul(9), power.wrapping_mul(5)] {
            all.extend([n, n.wrapping_sub(1), n.wrapping_add(1)]);
        }
    }
    for bit in 0..64 {
        let n = 1u64 << bit;
        all.extend([n, n - 1, n + 1]);
    }
    all.push(u64::MAX);
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    for k in 0..20_000 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        all.push(state >> (k % 64));
    }
    all
}

/// `n` and, when it is not zero, minus it.
fn both(n: u64) -> Vec<OneWord> {
    let minus = OneWord {
        magnitude: n,
        negative: true,
    };
    let minus = (n != 0).then_some(minus);
    [Some(n.into()), minus].into_iter().flatten().collect()
}

/// Whether `digits` are `want`, with zeros behind them, and a string of them is as any
/// other string.
fn check(heap: &mut Heap, digits: Digits, want: &str) {
    assert_eq!(digits.bytes(), want.as_bytes());
    let words: &[u8] = bytemuck::must_cast_slice(&digits.words);
    assert!(words[want.len()..].iter().all(|b| *b == 0), "{want}");
    let made = digits.string(heap).expect("room");
    let other = heap.string(want.as_bytes()).expect("room");
    assert_eq!(heap.data(made), heap.data(other), "{want}");
    for cell in [made, other] {
        heap.release(cell).expect("live");
    }
}

#[test]
fn a_number_is_written_as_the_standard_library_has_it() {
    let mut heap = Heap::default();
    for n in numbers() {
        for n in both(n) {
            let sign = if n.negative { "-" } else { "" };
            let hex = format!("{sign}{:x}", n.magnitude);
            check(&mut heap, Digits::of(n), &i128::from(n).to_string());
            check(&mut heap, Digits::hex(n), &hex);
        }
    }
    assert_eq!(heap.live(), 0);
}

#[test]
fn a_string_of_digits_with_no_room_is_refused() {
    for n in [7, 1_234_567_890, i64::MAX] {
        let mut heap = Heap::limited(2);
        let made = Digits::of((-n).into()).string(&mut heap);
        assert!(matches!(made, Err(Fault::Full)), "{n}");
        assert_eq!(heap.live(), 0);
    }
}

/// Every number of 38 digits or fewer reads as what it is, with any number of zeros in front.
#[test]
fn digits_read_as_the_number_they_are() {
    let most = "98765432109876543210987654321098765432";
    for len in 1..=MOST {
        for text in [&most[..len], &"9".repeat(len), &"0".repeat(len)] {
            assert_eq!(read(text.as_bytes()), text.parse().ok(), "{text}");
        }
    }
    for n in numbers() {
        let text = n.to_string();
        for zeros in [0, 1, 5, 18] {
            let text = "0".repeat(zeros) + &text;
            assert_eq!(read(text.as_bytes()), Some(n.into()), "{text}");
        }
        let hex = format!("{n:x}");
        assert_eq!(read_hex(hex.as_bytes()), Some(n.into()), "{hex}");
        let upper = format!("{n:X}");
        assert_eq!(read_hex(upper.as_bytes()), Some(n.into()), "{upper}");
    }
    let most = "f".repeat(MOST_HEX);
    assert_eq!(read_hex(most.as_bytes()), Some((1 << 124) - 1));
    assert_eq!((read(b""), read_hex(b"")), (None, None));
}

/// Digits with any other byte among them, wherever it is, are no number.
#[test]
fn no_other_byte_is_a_digit() {
    for len in 1..=MOST {
        for at in 0..len {
            for byte in 0..=u8::MAX {
                let mut text = vec![b'4'; len];
                text[at] = byte;
                let number = read(&text);
                assert_eq!(number.is_some(), byte.is_ascii_digit(), "{text:?}");
                assert_eq!(are(&text), byte.is_ascii_digit(), "{text:?}");
                if len <= MOST_HEX {
                    let number = read_hex(&text);
                    assert_eq!(number.is_some(), byte.is_ascii_hexdigit(), "{text:?}");
                }
            }
        }
    }
    // Bytes that carry into the next when 6 is added.
    for text in [b"\xFA/", b"\xFF0", b":0", b"\xFA9"] {
        assert_eq!(read(text), None, "{text:?}");
        let eight = [&text[..], &text[..], b"4444"].concat();
        assert!(!are(&eight), "{text:?}");
    }
}
