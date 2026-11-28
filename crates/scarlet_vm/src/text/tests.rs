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

/// Texts to search: short ones, ones whose characters of several bytes lie over the edges of
/// words, and ones on both sides of the line to a long cell.
fn searched() -> Vec<String> {
    let mut all = texts();
    for before in 0..9 {
        let a = "a".repeat(before);
        all.push(format!("{a}é{a}漢{a}😀{a}"));
        all.push(format!("{a}é, {a}漢 , {a}😀"));
        all.push(format!("\u{a0} {a}\u{2003}{a}é\u{85}\t\n"));
        all.push(format!(" \t{a} b\u{b}\u{c}\r\n"));
    }
    all.extend(
        [
            " ",
            "\u{85}",
            "\u{2003}\u{a0}",
            "a",
            "é",
            " é",
            "é ",
            "\u{1f}a\u{1c}",
        ]
        .map(String::from),
    );
    for len in [2015, 2016, 2017] {
        let text: String = "a,b, c,,d e é,".chars().cycle().take(len).collect();
        let mut text = text;
        while text.len() > len {
            text.pop();
        }
        text.push_str(&"z".repeat(len - text.len()));
        all.push(text);
    }
    all
}

/// A heap with `text` and `other`, each as a cell with junk behind it and as a literal.
fn all_four(text: &str, other: &str) -> (Heap, [Value; 2], [Value; 2]) {
    let mut freezing = Freezing::default();
    let lits = [text, other].map(|t| Value::frozen(freezing.string(t).expect("room")));
    let mut heap = Heap::with_literals(freezing.finish());
    heap.spoil_all_sizes();
    let cells = [text, other].map(|t| heap.string(t.as_bytes()).expect("room"));
    heap.spoil(&cells);
    let [a, b] = cells.map(Value::cell);
    (heap, [a, lits[0]], [b, lits[1]])
}

/// How long a string is, in scalar values.
#[test]
fn the_length_is_in_scalar_values() {
    for want in searched() {
        let (heap, both, _) = all_four(&want, "");
        for v in both {
            let text = of(&heap, v).expect("a string");
            assert_eq!(text.scalars(), want.chars().count(), "{want}");
            assert_eq!(text.bytes(), want.as_bytes());
        }
    }
}

/// The white space at both ends is what Rust says it is, of one byte or of several.
#[test]
fn the_white_space_at_the_ends_is_trimmed() {
    let mut all = searched();
    let spaces: Vec<String> = (0..=0x3100u32)
        .filter_map(char::from_u32)
        .filter(|c| c.is_whitespace() || *c <= ' ')
        .map(String::from)
        .collect();
    for space in &spaces {
        for inside in ["", "a", "é", "a b", "é漢"] {
            for ends in [(1, 0), (0, 1), (3, 4), (0, 9), (9, 0)] {
                let (before, after) = (space.repeat(ends.0), space.repeat(ends.1));
                all.push(format!("{before}{inside}{after}"));
                all.push(format!(" {before}{inside}{after} "));
            }
        }
    }
    for text in all {
        let (heap, both, _) = all_four(&text, "");
        for v in both {
            let kept = of(&heap, v).expect("a string").trimmed().expect("UTF-8");
            assert_eq!(&text[kept], text.trim(), "{text:?}");
        }
    }
}

/// What to look for in a text: each run of it up to some length at each place, the same
/// with something else at its end, and what is nowhere in it.
fn needles(text: &str) -> Vec<String> {
    let mut all = vec![
        String::new(),
        "q!".into(),
        "!".into(),
        format!("{text}!"),
        text.into(),
    ];
    let mut ends = text.char_indices().map(|(at, _)| at).collect::<Vec<_>>();
    ends.push(text.len());
    let step = (ends.len() / 40).max(1);
    for from in (0..ends.len()).step_by(step) {
        for chars in [1, 2, 3, 5, 8, 9, 17, 65] {
            if let Some(end) = ends.get(from + chars) {
                let run = &text[ends[from]..*end];
                all.extend([run.to_string(), format!("{run}!")]);
            }
        }
    }
    all.sort();
    all.dedup();
    all
}

/// A needle is found where Rust finds it, at every place, and not where it is not.
#[test]
fn a_needle_is_found_wherever_it_is() {
    for text in searched() {
        for needle in needles(&text) {
            let (heap, texts, needles) = all_four(&text, &needle);
            for s in texts {
                for n in needles {
                    let (s, n) = (
                        of(&heap, s).expect("a string"),
                        of(&heap, n).expect("a string"),
                    );
                    assert_eq!(s.contains(n), text.contains(&needle), "{text:?} {needle:?}");
                }
            }
        }
    }
}

/// Texts that repeat and texts that do not, with needles nearly as long as they are: whole,
/// cut at each end, and with their first, middle or last byte another.
fn long_needles() -> Vec<(String, String)> {
    let mut all = Vec::new();
    let round = |of: &str, len: usize| of.chars().cycle().take(len).collect::<String>();
    for of in ["a", "ab", "aab", "the rest there were, "] {
        for len in [2, 3, 8, 9, 63, 64, 65, 100, 130, 511, 512, 513, 600, 3000] {
            let text = round(of, len);
            for n in [1, 2, 33, len / 2, len / 2 + 1, len / 2 + 2] {
                for from in [0, 1, 7, len.saturating_sub(n)] {
                    let Some(needle) = text.get(from..from + n) else {
                        continue;
                    };
                    all.push((text.clone(), needle.to_string()));
                    for other in [0, n / 2, n - 1] {
                        let mut needle = needle.to_string();
                        needle.replace_range(other..=other, "#");
                        // It may be in the text, once, at the end of it.
                        let mut text = text.clone();
                        all.push((text.clone(), needle.clone()));
                        if n <= len {
                            text.replace_range(len - n.., &needle);
                        }
                        all.push((text, needle));
                    }
                }
            }
            for fewer in [0, 1, 2, 5, 94, 95, 96, 97] {
                if let Some(needle) = text.get(fewer..).filter(|t| !t.is_empty()) {
                    all.push((text.clone(), needle.to_string()));
                    all.push((text.clone(), format!("{}#", &needle[..needle.len() - 1])));
                }
            }
        }
    }
    all.sort();
    all.dedup();
    all
}

/// A needle nearly as long as the text, or just as long, is found where Rust finds it.
#[test]
fn a_needle_nearly_as_long_as_the_text_is_found() {
    let (mut few, mut many) = (0, 0);
    for (text, needle) in long_needles() {
        let (heap, texts, needles) = all_four(&text, &needle);
        for (s, n) in texts.into_iter().zip(needles) {
            let [s, n] = [s, n].map(|v| of(&heap, v).expect("a string"));
            assert_eq!(s.contains(n), text.contains(&needle), "{text:?} {needle:?}");
            let mut cuts = Cuts::new();
            s.split(n, &mut cuts).expect("room");
            let got: Vec<&str> = cuts.into_iter().map(|at| &text[at]).collect();
            let want: Vec<&str> = text.split(&needle).collect();
            assert_eq!(got, want, "{text:?} {needle:?}");
        }
        match Tries::of(text.as_bytes(), needle.as_bytes()) {
            Some(tries) => {
                few += 1;
                let here = |at: &usize| text[*at..].starts_with(&needle);
                let want: Vec<usize> = (0..text.len()).filter(here).collect();
                let got: Vec<usize> = tries.places().filter(|at| tries.is_at(*at)).collect();
                assert_eq!(got, want);
            }
            None => many += 1,
        }
    }
    assert!(few > 500 && many > 500, "{few} {many}");
}

/// A needle is tried at each place only when there are fewer places than it has bytes, and
/// 96 at most, so that no text makes trying dear.
#[test]
fn only_a_few_places_are_tried() {
    for (text, needle, tried) in [
        (64, 64, true),
        (127, 64, true),
        (128, 64, false),
        (3, 2, true),
        (4, 2, false),
        (1000, 905, true),
        (1000, 904, false),
        (63, 64, false),
        (0, 0, false),
        (0, 1, false),
    ] {
        let (a, b) = (vec![b'a'; text], vec![b'a'; needle]);
        assert_eq!(Tries::of(&a, &b).is_some(), tried, "{needle} in {text}");
    }
}

/// The pieces between one needle and the next are those Rust gives.
#[test]
fn a_text_is_split_where_the_needle_is() {
    for text in searched() {
        for needle in needles(&text) {
            let want: Vec<&str> = match needle.as_str() {
                "" => text
                    .char_indices()
                    .map(|(at, c)| &text[at..at + c.len_utf8()])
                    .collect(),
                needle => text.split(needle).collect(),
            };
            let (heap, texts, needles) = all_four(&text, &needle);
            for (s, n) in texts.into_iter().zip(needles) {
                let (s, n) = (
                    of(&heap, s).expect("a string"),
                    of(&heap, n).expect("a string"),
                );
                let mut cuts = Cuts::new();
                s.split(n, &mut cuts).expect("room");
                let got: Vec<&str> = cuts.into_iter().map(|at| &text[at]).collect();
                assert_eq!(got, want, "{text:?} {needle:?}");
            }
        }
    }
}

#[test]
fn the_graphemes_are_all_of_a_text() {
    for text in searched().into_iter().chain(["e\u{301}👩‍👩‍👧 a".into()]) {
        let mut cuts = Cuts::new();
        graphemes(&text, &mut cuts).expect("room");
        let got: Vec<&str> = cuts.into_iter().map(|at| &text[at]).collect();
        let want: Vec<&str> = text.graphemes(true).collect();
        assert_eq!(got, want, "{text:?}");
    }
}

/// A piece of a string is a string of its own, with the bytes it was cut from, wherever
/// either of them is.
#[test]
fn a_piece_has_the_bytes_it_was_cut_from() {
    let long: String = "0123456789abcdefghijklmnopqrstuvwxyz"
        .chars()
        .cycle()
        .take(5000)
        .collect();
    for text in [
        &long[..7],
        &long[..40],
        &long[..70],
        &long[..2016],
        &long[..2017],
        &long,
    ] {
        let n = text.len();
        let all =
            (0..=n.min(34)).flat_map(|from| (from..=n.min(from + 34)).map(move |to| from..to));
        let wide = [
            0..n,
            1..n,
            0..n - 1,
            3..n.max(5) - 2,
            n / 3..n,
            0..n.min(2016),
            0..n.min(2017),
        ];
        for at in all.chain(wide) {
            let (mut heap, both, [other, _]) = all_four(text, "");
            for v in both {
                let made = heap.made();
                let cut = piece(&mut heap, v, at.clone()).expect("room");
                let same = at.len() == n;
                assert_eq!(heap.made() - made, usize::from(!same), "{at:?} of {n}");
                assert_eq!(cut.bits() == v.bits(), same);
                let roots = [both[0], other, cut];
                if let Some(cell) = cut.as_cell() {
                    heap.spoil(&[cell]);
                }
                let got = of(&heap, cut).expect("a string");
                assert_eq!(got.bytes(), &text.as_bytes()[at.clone()], "{at:?} of {n}");
                let whole = of(&heap, v).expect("a string");
                assert_eq!(whole.bytes(), text.as_bytes());
                heap.audit(roots.into_iter()).expect("a whole heap");
                if let Some(cell) = cut.as_cell() {
                    heap.release(cell).expect("a live cell");
                }
            }
        }
    }
}

/// A piece that there is no room for is none, and nothing has changed. One of all the string
/// wants no room.
#[test]
fn a_piece_with_no_room_is_refused() {
    let text = "x".repeat(6000);
    for (from, to) in [
        (0, 0),
        (1, 5),
        (1, 13),
        (1, 40),
        (0, 1000),
        (0, 2016),
        (0, 2017),
        (1, 6000),
    ] {
        let mut heap = Heap::default();
        let cell = heap.string(text.as_bytes()).expect("room");
        let v = Value::cell(cell);
        heap.limit_to(0);
        let live = (heap.live(), heap.made(), heap.words_carved());
        let refused = piece(&mut heap, v, from..to);
        assert_eq!(refused.err(), Some(Fault::Full), "{from}..{to}");
        assert_eq!((heap.live(), heap.made(), heap.words_carved()), live);
        heap.audit([v].into_iter()).expect("a whole heap");
        let whole = piece(&mut heap, v, 0..6000).expect("it is there");
        assert_eq!(whole.bits(), v.bits());
        heap.audit([v, whole].into_iter()).expect("a whole heap");
    }
}

/// A piece that is not all in its string is refused before anything is made, and one whose
/// bytes turn out not to be there gives its cell back. Neither gives what was in freed space.
#[test]
fn a_piece_outside_its_string_is_refused() {
    for len in [0, 5, 30, 2016, 2500] {
        let (mut heap, both, [other, _]) = all_four(&"q".repeat(len), "");
        for v in both {
            let (live, made) = (heap.live(), heap.made());
            for at in [
                0..len + 1,
                1..len + 1,
                len..len + 1,
                len + 1..len + 1,
                len..len + 17,
                len + 1..len + 20,
                len..usize::MAX,
            ] {
                let refused = piece(&mut heap, v, at.clone());
                assert_eq!(refused.err(), Some(Fault::DeadCell), "{at:?} of {len}");
                assert_eq!((heap.live(), heap.made()), (live, made), "{at:?}");
            }
            let refused = long_piece(&mut heap, v, 1..len + 20);
            assert_eq!(refused, Err(Fault::DeadCell), "{len}");
            assert_eq!(heap.live(), live, "{len}");
            let roots = [both[0], other].into_iter();
            heap.audit(roots).expect("a whole heap");
        }
    }
}

/// A copy has room for all its bytes or copies none.
#[test]
fn a_copy_with_no_room_is_refused() {
    let mut to = *b"....";
    assert_eq!(copy(b"ab", &mut to), Some(()));
    assert_eq!(&to, b"ab..");
    assert_eq!(copy(b"cdefg", &mut to), None);
    assert_eq!(&to, b"ab..");
}

/// A piece of what is no string, or is one no more, is a dead cell's.
#[test]
fn a_piece_of_no_string_is_refused() {
    let mut heap = Heap::default();
    let gone = heap.string(b"a text of more than two words").expect("room");
    heap.release(gone).expect("a live cell");
    let owner = binary::from_bytes(&mut heap, b"bytes of more than two words").expect("room");
    for v in [Value::NIL, Value::cell(gone), Value::cell(owner)] {
        for at in [0..0, 0..3, 0..10, 0..25] {
            let refused = piece(&mut heap, v, at);
            assert_eq!(refused.err(), Some(Fault::DeadCell), "{v:?}");
        }
    }
}
