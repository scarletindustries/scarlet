use super::*;
use crate::binary;
use crate::frozen::Freezing;

/// `text` twice, as a cell and as a literal, in one heap.
fn both(text: &str) -> (Heap, [Value; 2]) {
    let mut freezing = Freezing::default();
    let lit = freezing.string(text).expect("room");
    let mut heap = Heap::with_literals(freezing.finish());
    let cell = heap.string(text.as_bytes()).expect("room");
    (heap, [Value::cell(cell), Value::frozen(lit)])
}

/// Texts of every length that could be laid out in a way of its own: whole words and
/// not, short and too long for the arena, with characters of one byte and of several.
fn texts() -> Vec<String> {
    let lens = (0..=25).chain([2015, 2016, 2017, 2023, 2024, 2025, 5000]);
    let mut all: Vec<String> = lens
        .map(|n| "abcdefg".chars().cycle().take(n).collect())
        .collect();
    all.extend(["é", "漢字", "😀", "aé漢😀", "\0", "e\u{301}"].map(String::from));
    all.push("漢".repeat(900));
    all
}

/// A string reads the same as a cell and as a literal.
#[test]
fn a_literal_reads_as_a_cell_does() {
    for want in texts() {
        let (heap, values) = both(&want);
        let [cell, lit] = values.map(|v| of(&heap, v).expect("a string"));
        assert_eq!(cell, lit);
        for (v, text) in values.into_iter().zip([cell, lit]) {
            assert!(is(&heap, v));
            assert_eq!(text.len(), want.len());
            assert_eq!(text.to_vec(), want.as_bytes());
            let mut bytes: Vec<u8> = text.words().iter().flat_map(|w| w.to_le_bytes()).collect();
            assert_eq!(bytes.len(), want.len().next_multiple_of(8));
            assert!(bytes[want.len()..].iter().all(|b| *b == 0));
            bytes.truncate(want.len());
            assert_eq!(bytes, want.as_bytes());
        }
    }
}

/// A read puts exactly the string's bytes behind what is there, whether or not there is
/// room for whole words.
#[test]
fn a_read_goes_behind_what_is_there() {
    for want in texts() {
        let (heap, values) = both(&want);
        for v in values {
            let text = of(&heap, v).expect("a string");
            for spare in 0..20 {
                let mut out = Vec::with_capacity(2 + want.len() + spare);
                out.extend(*b"in");
                text.read(&mut out);
                assert_eq!(&out[..2], b"in");
                assert_eq!(&out[2..], want.as_bytes(), "{spare}");
            }
        }
    }
}

/// Two texts are equal when they have the same bytes, and not when one is the other with
/// a zero byte after it, which has the same words.
#[test]
fn only_the_same_bytes_are_equal() {
    let spelt = [
        "",
        "\0",
        "a",
        "a\0",
        "a\0\0",
        "abcdefgh",
        "abcdefgh\0",
        "abcdefgi",
    ];
    let mut freezing = Freezing::default();
    let lits = spelt.map(|t| freezing.string(t).expect("room"));
    let mut heap = Heap::with_literals(freezing.finish());
    let cells = spelt.map(|t| Value::cell(heap.string(t.as_bytes()).expect("room")));
    for (i, cell) in cells.into_iter().enumerate() {
        for (j, lit) in lits.into_iter().enumerate() {
            let (a, b) = (of(&heap, cell), of_literal(heap.frozen(), lit));
            assert!(a.is_some() && b.is_some());
            assert_eq!(a == b, i == j, "{i} {j}");
        }
    }
}

/// Two strings of one length are not equal when one byte differs, whichever it is, cells or
/// literals.
#[test]
fn one_other_byte_is_another_string() {
    for len in (1..=33).chain([2015, 2016, 2017, 2500]) {
        let text = "q".repeat(len);
        for at in (0..len)
            .step_by(if len < 100 { 1 } else { 97 })
            .chain([len - 1])
        {
            let mut other = text.clone();
            other.replace_range(at..=at, "r");
            let mut freezing = Freezing::default();
            let lits = [&text, &other].map(|t| freezing.string(t).expect("room"));
            let mut heap = Heap::with_literals(freezing.finish());
            let cells = [&text, &other, &text].map(|t| heap.string(t.as_bytes()).expect("room"));
            let [a, b, again] = cells.map(Value::cell);
            let [x, y] = lits.map(Value::frozen);
            for (left, right, want) in [
                (a, again, true),
                (a, x, true),
                (y, b, true),
                (a, b, false),
                (a, y, false),
                (x, b, false),
                (x, y, false),
            ] {
                let same = of(&heap, left) == of(&heap, right);
                assert_eq!(same, want, "byte {at} of {len}");
                assert_eq!(
                    crate::eq::equal(&heap, left, right),
                    want,
                    "byte {at} of {len}"
                );
                assert_eq!(
                    crate::eq::equal(&heap, right, left),
                    want,
                    "byte {at} of {len}"
                );
            }
        }
    }
}

/// Nothing but a string is one.
#[test]
fn nothing_else_is_a_string() {
    let mut freezing = Freezing::default();
    let text = freezing.string("text").expect("room");
    let bits = freezing.binary(b"text", 32).expect("room");
    let mut heap = Heap::with_literals(freezing.finish());
    let owner = binary::make(&mut heap, b"text", 32).expect("room");
    let whole = binary::bits(&heap, Value::frozen(bits)).expect("a binary");
    let slice = binary::slice(&mut heap, whole, 8, 16).expect("room");
    let big = heap
        .big_int(&num_bigint::BigInt::from(1).pow(90))
        .expect("room");
    let held = heap.string(b"held").expect("room");
    let pair = heap.tuple(&[Value::cell(held), Value::frozen(text)]);
    let gone = heap.string(b"gone").expect("room");
    heap.release(gone).expect("a live cell");
    let cells = [owner, slice, big, pair.expect("room"), gone].map(Value::cell);
    let plain = [
        Value::NIL,
        Value::EMPTY_ARRAY,
        Value::bool(true),
        Value::float(0.0),
        Value::int(4).expect("small"),
        Value::frozen(bits),
        // Past the last literal there is.
        Value::frozen(Lit::from_bits(99)),
    ];
    for v in cells.into_iter().chain(plain) {
        assert!(of(&heap, v).is_none(), "{v:?}");
        let there = v.as_frozen().is_some_and(|l| l.bits() == 99);
        assert_eq!(is(&heap, v), there, "{v:?}");
    }
    assert!(of_literal(heap.frozen(), bits).is_none());
}
