use super::*;
use crate::binary;
use crate::code::Taken;
use crate::frame::{FIRST, WINDOW, window};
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
            if !needle.is_empty() {
                let at = find(text.as_bytes(), needle.as_bytes());
                assert_eq!(at, text.find(&needle), "{text:?} {needle:?}");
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
        let at = find(text.as_bytes(), needle.as_bytes());
        assert_eq!(at, text.find(&needle), "{text:?} {needle:?}");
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

/// Where a needle first is, in texts of two letters, where much of it may match before it does.
/// It is there, is there but for one letter, or is longer than the text.
#[test]
fn a_needle_is_found_where_it_first_is() {
    let letters = |of: u64, len: usize| -> Vec<u8> {
        let bit = |i: usize| of.rotate_right(i as u32 * 7 % 61) & 1 == 1;
        (0..len).map(|i| if bit(i) { b'b' } else { b'a' }).collect()
    };
    let (mut tried, mut found, mut late) = (0, 0, 0);
    for of in [0, 1, 1 << 40, 0x5555_5555_5555_5555, 0x9E37_79B9_7F4A_7C15] {
        for len in (0..=20).chain([31, 32, 33, 63, 64, 65, 97, 98, 110, 130]) {
            let text = letters(of, len);
            for n in (1..=20).chain([31, 32, 33, 34, 63, 64, 65, 96, 97, 110]) {
                for from in (0..=len).step_by((len / 12).max(1)) {
                    let mut needle: Vec<u8> = text.iter().skip(from).take(n).copied().collect();
                    needle.resize(n, b'a');
                    for other in [None, Some(0), Some(n / 2), Some(n - 1)] {
                        let mut needle = needle.clone();
                        if let Some(other) = other {
                            needle[other] ^= b'a' ^ b'b';
                        }
                        let want = text.windows(n).position(|w| w == needle);
                        assert_eq!(find(&text, &needle), want, "{needle:?} in {text:?}");
                        if let Some(tries) = Tries::of(&text, &needle) {
                            tried += 1;
                            found += i32::from(want.is_some());
                            late +=
                                i32::from(want.is_some_and(|at| tries.places().any(|p| p < at)));
                        }
                    }
                }
            }
        }
    }
    assert!(
        tried > 1000 && found > 300 && late > 100,
        "{tried} {found} {late}"
    );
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

/// Every place of `needle` in `text` that the search by words finds, if it is one for that.
fn near(text: &str, needle: &str) -> Option<Vec<usize>> {
    let (heap, texts, needles) = all_four(text, needle);
    let all = texts.into_iter().zip(needles).map(|(s, n)| {
        let (s, n) = (of(&heap, s)?, of(&heap, n)?);
        let one = Near::<true>::of(s, n).map(Iterator::collect);
        let more = Near::<false>::of(s, n).map(Iterator::collect);
        assert!(one.is_none() || more.is_none());
        one.or(more)
    });
    let all: Vec<Option<Vec<usize>>> = all.collect();
    assert_eq!(all[0], all[1], "{text:?} {needle:?}");
    all.into_iter().next().flatten()
}

/// The search by words finds a needle of up to eight bytes at each place where it is, though it lies
/// over one found before it, and is for short texts alone. A zero byte is one like any other, and
/// those behind a text are none of it.
#[test]
fn a_short_text_is_searched_by_words() {
    let mut seed = 7u32;
    let mut below = |n: u32| {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (seed >> 16) % n
    };
    let letters = ["a", "b", "\0", "é", "\u{7f}", "aa"];
    let mut found = 0;
    for round in 0..6_000 {
        let mut some = |n: u32| -> String {
            let one = |_| letters[below(letters.len() as u32) as usize];
            (0..n).map(one).collect()
        };
        let text = some(round % 60);
        let needle = some(round / 60 % 9);
        let places = |(text, needle): (&[u8], &[u8])| -> Vec<usize> {
            let all = text.windows(needle.len()).enumerate();
            all.filter(|(_, w)| *w == needle)
                .map(|(at, _)| at)
                .collect()
        };
        let most = match needle.len() {
            1 => NEAR_ONE,
            2..=8 => NEAR,
            _ => {
                assert_eq!(near(&text, &needle), None, "{text:?} {needle:?}");
                continue;
            }
        };
        let want = (text.len() <= most).then(|| places((text.as_bytes(), needle.as_bytes())));
        found += want.as_ref().map_or(0, Vec::len);
        assert_eq!(near(&text, &needle), want, "{text:?} {needle:?}");
    }
    assert!(found > 2_000, "{found}");
    for (text, needle) in [("a", "a\0"), ("aaaaaaaa", "a\0"), ("", "\0"), ("b", "\0")] {
        assert_eq!(near(text, needle), Some(vec![]), "{text:?} {needle:?}");
    }
}

/// `text` is cut at each `needle` as Rust cuts it.
fn is_split(text: &str, needle: &str) {
    let want: Vec<&str> = match needle {
        "" => text
            .char_indices()
            .map(|(at, c)| &text[at..at + c.len_utf8()])
            .collect(),
        needle => text.split(needle).collect(),
    };
    let (heap, texts, needles) = all_four(text, needle);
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

/// The pieces between one needle and the next are those Rust gives.
#[test]
fn a_text_is_split_where_the_needle_is() {
    for text in searched() {
        for needle in needles(&text) {
            is_split(&text, &needle);
        }
    }
    // A needle that lies over itself, in a text that has it one behind the other.
    for needle in [
        "aa", "aaa", "aaaaaaaa", "abab", "aabaa", "abaaba", "aaaaaaab",
    ] {
        for of in ["a", "ab", "aab", needle] {
            for n in 0..=66 {
                let text: String = of.chars().cycle().take(n).collect();
                for text in [text.clone(), format!("b{text}"), format!("{text}b")] {
                    is_split(&text, needle);
                }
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

/// `v` in a register that the running instruction takes.
fn given(v: Value) -> Given {
    let mut stack = vec![Value::NIL; WINDOW];
    stack[usize::from(FIRST.0)] = v;
    let win = window(&mut stack, 0).expect("a window");
    win.given(Taken(FIRST))
}

/// How a string was put behind another.
#[derive(Debug, PartialEq)]
enum How {
    /// As a word, where there was room.
    Pushed,
    Appended,
    Not,
}

/// What came of putting `more` behind `first` in its cell, as a join does it, unless something
/// else holds `first` or it is no string.
fn put_behind(heap: &mut Heap, first: Value, more: Value) -> Option<How> {
    let sole = sole(heap, &given(first))?;
    if let Some([len @ 1..=8, word]) = short(heap, more)
        && heap.append_word(sole.0, word, to_usize(len))
    {
        return Some(How::Pushed);
    }
    Some(match sole.may_grow(heap, more) && sole.append(heap, more) {
        true => How::Appended,
        false => How::Not,
    })
}

/// A heap whose free cells hold junk, with one literal.
fn spoiled(lit: &str) -> (Heap, Value) {
    let mut freezing = Freezing::default();
    let lit = Value::frozen(freezing.string(lit).expect("room"));
    let mut heap = Heap::with_literals(freezing.finish());
    heap.spoil_all_sizes();
    (heap, lit)
}

/// Put `more` behind a cell of `first` in `heap`. When it has room or is in a box it is there,
/// and nothing else has changed, and otherwise nothing has.
fn check_append(heap: &mut Heap, first: &str, more: &str, as_cell: Option<Value>) {
    let what = || format!("{} and {}, {as_cell:?}", first.len(), more.len());
    let cell = heap.string(first.as_bytes()).expect("room");
    let part = as_cell.unwrap_or_else(|| Value::cell(heap.string(more.as_bytes()).expect("room")));
    let behind = heap.string(b"the cell behind").expect("room");
    heap.spoil(&[cell]);
    let before = heap.data(cell).to_vec();
    let want = first.to_string() + more;
    let room = want.len() <= (before.len() - 1) * 8;
    let fits = room || first.len() > 2016;
    let how = match (fits, room && more.len() <= 8) {
        (true, true) => How::Pushed,
        (true, false) => How::Appended,
        (false, _) => How::Not,
    };
    let (made, grown) = (heap.made(), heap.grown());
    let put = put_behind(heap, Value::cell(cell), part).expect("nothing else holds it");
    // Nothing is put there for a part with no bytes.
    if !more.is_empty() {
        assert_eq!(put, how, "{}", what());
    }
    let longer = usize::from(fits && !more.is_empty());
    assert_eq!(heap.grown() - grown, longer, "{}", what());
    assert_eq!(heap.made(), made);
    if fits {
        assert!(heap.string_is(cell, want.as_bytes()), "{}", what());
        // It is word for word what a new string of those bytes is.
        let fresh = heap.string(want.as_bytes()).expect("room");
        assert_eq!(of_cell(heap, cell), of_cell(heap, fresh), "{}", what());
        heap.discard(fresh).expect("live");
        let len = match room {
            true => before.len(),
            false => (1 + want.len().div_ceil(8)).next_power_of_two(),
        };
        assert_eq!(heap.data(cell).len(), len, "{}", what());
    } else {
        assert_eq!(heap.data(cell), before, "{}", what());
    }
    assert!(audit(heap, cell), "{}", what());
    assert_eq!(heap.held_by(cell), Some(1));
    assert!(heap.string_is(behind, b"the cell behind"));
    heap.discard(behind).expect("live");
    if let Some(v) = part.as_cell() {
        assert!(heap.string_is(v, more.as_bytes()) && heap.held_by(v) == Some(1));
        heap.discard(v).expect("live");
    }
    heap.discard(cell).expect("live");
}

/// The other part goes behind the first in its own cell when it has room, whatever is in the
/// rest of that, at every place a word can end and across the ends of what a cell can be.
#[test]
fn an_append_writes_in_the_first_cell_when_there_is_room() {
    let text = |n: usize, from: usize| -> String {
        let all = "abcdefghijklmnopqrstuvwxyz".chars().cycle();
        all.skip(from).take(n).collect()
    };
    let edges = [
        2007, 2008, 2009, 2014, 2015, 2016, 2017, 2023, 2024, 2025, 5000,
    ];
    let firsts = (0..=80)
        .chain([127, 128, 129, 500, 1000, 1023])
        .chain(edges);
    let firsts: Vec<String> = firsts.map(|n| text(n, 0)).collect();
    for m in (0..=25).chain([63, 64, 65, 200, 250, 400]) {
        let more = text(m, 5);
        let (mut heap, lit) = spoiled(&more);
        for first in &firsts {
            for as_cell in [None, Some(lit)] {
                check_append(&mut heap, first, &more, as_cell);
            }
        }
        heap.audit(std::iter::empty()).expect("a whole heap");
        assert_eq!(heap.live(), 0);
    }
    for more in ["é", "😀", "漢字漢", "e\u{301}"] {
        let (mut heap, lit) = spoiled(more);
        for first in ["é", "漢字", "aé漢😀"] {
            check_append(&mut heap, first, more, None);
            check_append(&mut heap, first, more, Some(lit));
        }
    }
}

/// A string grows a byte at a time through all the room of its cell, of every size there is.
#[test]
fn a_string_fills_its_cell_byte_by_byte() {
    for words in 1..=260usize {
        let (mut heap, lit) = spoiled("x");
        let mut want = vec![b'a'; words * 8 - 7];
        let cell = heap.string(&want).expect("room");
        heap.spoil(&[cell]);
        let room = (heap.data(cell).len() - 1) * 8;
        assert!(room >= words * 8, "{words}");
        while want.len() < room {
            let put = put_behind(&mut heap, Value::cell(cell), lit);
            assert_eq!(put, Some(How::Pushed), "{words}");
            want.push(b'x');
            assert!(heap.string_is(cell, &want) && audit(&heap, cell), "{words}");
        }
        let full = heap.data(cell).to_vec();
        let put = put_behind(&mut heap, Value::cell(cell), lit);
        if words <= 252 {
            assert_eq!(put, Some(How::Not));
            assert_eq!(heap.data(cell), full);
        } else {
            // Its box is made as long as the next power of two.
            let len = (words + 2).next_power_of_two();
            assert_eq!((put, heap.data(cell).len()), (Some(How::Appended), len));
            want.push(b'x');
            assert!(heap.string_is(cell, &want) && audit(&heap, cell), "{words}");
        }
    }
}

/// A string in a box that is made longer again and again is what a new string of those bytes
/// is, to whatever compares, hashes and audits it, and its box is made longer a few times.
#[test]
fn a_string_in_a_box_is_made_longer_a_few_times() {
    for len in [1usize, 3, 8, 9, 63, 64, 65, 1000] {
        let more = "abcdefghij".repeat(100)[..len].to_string();
        let (mut heap, lit) = spoiled(&more);
        let mut want = "-".repeat(2017);
        let cell = heap.string(want.as_bytes()).expect("room");
        let v = Value::cell(cell);
        let mut lengths = vec![heap.data(cell).len()];
        let mut times = 0;
        while want.len() < 40_000 {
            assert_ne!(put_behind(&mut heap, v, lit), Some(How::Not));
            want += &more;
            times += 1;
            let now = heap.data(cell).len();
            if Some(&now) != lengths.last() {
                lengths.push(now);
            }
            assert!(now <= 2 * (1 + want.len().div_ceil(8)));
        }
        assert_eq!(lengths[0], 254);
        // More than a few bytes pass over 256.
        let doubled = [256, 512, 1024, 2048, 4096, 8192];
        assert!(lengths[1..].iter().all(|n| doubled.contains(n)));
        assert_eq!(lengths.len(), if len < 10 { 7 } else { 6 }, "{lengths:?}");
        assert_eq!(heap.grown(), times);
        assert_eq!(heap.audit(std::iter::once(v)), Ok(()));
        let fresh = heap.string(want.as_bytes()).expect("room");
        assert_eq!(of_cell(&heap, cell), of_cell(&heap, fresh));
        let hash = |v| crate::hash::hash(&heap, v);
        assert_eq!(hash(v), hash(Value::cell(fresh)));
        // What is left of the box goes when the cell does.
        for cell in [cell, fresh] {
            heap.release(cell).expect("live");
        }
        assert_eq!((heap.live(), heap.words_used()), (0, heap.words_carved()));
    }
}

/// Where the heap has no room for a longer box, nothing has changed. A box that has room already
/// is asked for none.
#[test]
fn an_append_with_no_room_for_a_longer_box_changes_nothing() {
    let (mut heap, lit) = spoiled("and more");
    let cell = heap.string(&[b'a'; 3000]).expect("room");
    let v = Value::cell(cell);
    let before = heap.data(cell).to_vec();
    let used = heap.words_used();
    // 376 words are to be 512.
    heap.limit_to(used + 135);
    assert_eq!(put_behind(&mut heap, v, lit), Some(How::Not));
    let sole = sole_in_box(&heap, &given(v)).expect("alone in a box");
    let filled = sole.extend(&mut heap, 3001, |_, _, _| panic!("there is no room"));
    assert_eq!(filled, Ok(false));
    assert_eq!((heap.data(cell), heap.words_used()), (&before[..], used));
    assert_eq!(heap.grown(), 0);
    heap.limit_to(used + 136);
    assert_eq!(put_behind(&mut heap, v, lit), Some(How::Appended));
    assert_eq!(
        (heap.data(cell).len(), heap.words_used()),
        (512, used + 136)
    );
    heap.limit_to(0);
    assert_eq!(put_behind(&mut heap, v, lit), Some(How::Pushed));
    let want = "a".repeat(3000) + "and moreand more";
    assert!(heap.string_is(cell, want.as_bytes()));
}

/// Only a string in a box with one holder is one that several parts go behind.
#[test]
fn nothing_but_a_string_alone_in_a_box_is_sole_there() {
    let (mut heap, lit) = spoiled("ab");
    let bits = Value::cell(heap.owner(300, 0));
    let tuple = heap.make(Kind::Tuple, &[Value::NIL.bits(); 300]);
    for v in [lit, Value::NIL, bits, Value::cell(tuple.expect("room"))] {
        assert!(sole_in_box(&heap, &given(v)).is_none(), "{v:?}");
    }
    for (len, in_box) in [
        (0, false),
        (100, false),
        (2016, false),
        (2017, true),
        (9000, true),
    ] {
        let cell = heap.string(&vec![b'a'; len]).expect("room");
        let v = Value::cell(cell);
        assert_eq!(sole_in_box(&heap, &given(v)).is_some(), in_box, "{len}");
        heap.share(cell).expect("live");
        assert!(sole_in_box(&heap, &given(v)).is_none());
        heap.release(cell).expect("live");
        assert_eq!(sole_in_box(&heap, &given(v)).is_some(), in_box, "{len}");
        heap.release(cell).expect("live");
        assert!(sole_in_box(&heap, &given(v)).is_none());
    }
    // One in the arena is made no longer.
    let cell = heap.string(b"ab").expect("room");
    let sole = sole(&heap, &given(Value::cell(cell))).expect("alone");
    let filled = sole.extend(&mut heap, 3, |_, _, _| panic!("it is in no box"));
    assert_eq!(filled, Ok(false));
    assert!(heap.string_is(cell, b"ab"));
}

/// A string that is not filled as it was counted is a fault, and has the bytes it had.
#[test]
fn a_string_in_a_box_that_is_not_filled_is_refused() {
    let (mut heap, _) = spoiled("x");
    let cell = heap.string(&[b'a'; 3000]).expect("room");
    for end in [None, Some(3000), Some(3009), Some(3011)] {
        let sole = sole_in_box(&heap, &given(Value::cell(cell))).expect("alone in a box");
        let filled = sole.extend(&mut heap, 3010, |_, to, at| {
            assert_eq!((to, at), (cell, 3000));
            end
        });
        assert_eq!(filled, Err(Fault::DeadCell));
        assert!(heap.string_is(cell, &[b'a'; 3000]) && audit(&heap, cell));
    }
    assert_eq!(heap.grown(), 0);
}

/// Only a string in a cell with one holder may be written to. What else has the layout of one
/// may not, and neither may what something else holds or the program does.
#[test]
fn nothing_but_a_string_alone_is_sole() {
    let (mut heap, lit) = spoiled("ab");
    let big = num_bigint::BigInt::from(1u64 << 62) << 64;
    let big = heap.big_int(&big).expect("room");
    let bits = heap.owner(3, 0);
    let pair = heap
        .make(Kind::Tuple, &[lit.bits(), lit.bits()])
        .expect("room");
    let words = [big, bits, pair].map(Value::cell);
    let all = [
        lit,
        Value::NIL,
        Value::bool(true),
        Value::float(0.5),
        Value::EMPTY_ARRAY,
    ];
    let all = all.into_iter().chain(words).chain(Value::int(7));
    for v in all {
        assert!(sole(&heap, &given(v)).is_none(), "{v:?}");
    }
    for len in [0, 2, 100, 3000] {
        let cell = heap.string(&vec![b'a'; len]).expect("room");
        let v = Value::cell(cell);
        assert!(sole(&heap, &given(v)).is_some());
        heap.share(cell).expect("live");
        assert!(sole(&heap, &given(v)).is_none());
        heap.release(cell).expect("live");
        assert!(sole(&heap, &given(v)).is_some());
        // A count that went past what one can be stays where it is.
        heap.own_times(v, i32::MAX as usize).expect("live");
        assert!(sole(&heap, &given(v)).is_none());
        let cell = heap.string(&vec![b'a'; len]).expect("room");
        heap.release(cell).expect("live");
        assert!(sole(&heap, &given(Value::cell(cell))).is_none());
    }
}

/// To put behind a string what is no string changes nothing, whichever door it comes to.
#[test]
fn an_append_of_what_is_no_string_changes_nothing() {
    let mut freezing = Freezing::default();
    let binary = Value::frozen(freezing.binary(&[5], 3).expect("room"));
    let mut heap = Heap::with_literals(freezing.finish());
    let cell = heap.string(b"ab").expect("room");
    let gone = heap.string(b"cd").expect("room");
    heap.release(gone).expect("live");
    let pair = heap.make(Kind::Tuple, &[Value::NIL.bits(); 2]);
    let first = Value::cell(cell);
    let others = [
        binary,
        Value::NIL,
        Value::int(7).expect("small"),
        Value::cell(gone),
        Value::cell(pair.expect("room")),
        Value::cell(heap.owner(2, 0)),
    ];
    for v in others {
        assert_eq!(put_behind(&mut heap, first, v), Some(How::Not), "{v:?}");
        let sole = sole(&heap, &given(first)).expect("alone");
        assert!(!sole.append(&mut heap, v), "{v:?}");
        assert!(heap.string_is(cell, b"ab") && audit(&heap, cell));
    }
    // Nor does itself, which only a fault of the loader's would bring about, and no box is made
    // longer for it.
    for len in [2, 3000] {
        let cell = heap.string(&vec![b'a'; len]).expect("room");
        let before = heap.data(cell).to_vec();
        let sole = sole(&heap, &given(Value::cell(cell))).expect("alone");
        assert!(!sole.append(&mut heap, Value::cell(cell)));
        assert_eq!(heap.data(cell), before);
    }
    // Nor does one with no bytes, which is there as it is.
    let empty = Value::cell(heap.string(b"").expect("room"));
    let sole = sole(&heap, &given(first)).expect("alone");
    assert!(sole.append(&mut heap, empty));
    assert!(heap.string_is(cell, b"ab"));
    assert_eq!(heap.grown(), 0);
}

/// Where a string is that is one of two.
#[derive(Debug, Clone, Copy, PartialEq)]
enum In {
    Literal,
    /// In a cell with one holder.
    Cell,
    /// In a cell that something else holds too.
    Held,
}

/// Join `first` and `more` in a heap that has a freed cell of each size unless it is `fresh`.
/// What comes of it is the two of them, or nothing has changed.
fn check_near(first: (&str, In), more: (&str, In), fresh: bool) {
    let what = format!("{first:?} {more:?} {fresh}");
    let mut freezing = Freezing::default();
    let literals = [first.0, more.0].map(|s| freezing.string(s).expect("room"));
    // Every program has some behind its own.
    freezing.string("behind them").expect("room");
    let mut heap = Heap::with_literals(freezing.finish());
    let parts = [first, more];
    let [a, b] = [0, 1].map(|i| {
        let (text, place) = parts[i];
        if place == In::Literal {
            return Value::frozen(literals[i]);
        }
        let cell = heap.string(text.as_bytes()).expect("room");
        heap.spoil(&[cell]);
        if place == In::Held {
            heap.share(cell).expect("live");
        }
        Value::cell(cell)
    });
    if !fresh {
        heap.spoil_all_sizes();
    }
    let counts = |heap: &Heap| [a, b].map(|v| v.as_cell().and_then(|c| heap.held_by(c)));
    let (before, made, grown) = (counts(&heap), heap.made(), heap.grown());
    let room = a.as_cell().map_or(0, |c| (heap.data(c).len() - 1) * 8);
    let want = first.0.to_string() + more.0;
    let in_place = first.1 == In::Cell && want.len() <= room && !more.0.is_empty();
    let short = (1..=8).contains(&first.0.len());
    let near = match more.0.len() {
        0 => more.1 == In::Literal,
        1..=8 if in_place => true,
        1..=8 if first.0.is_empty() => first.1 == In::Literal,
        1..=8 => short && !fresh,
        _ => false,
    };
    let got = join_near(&mut heap, &given(a), b);
    assert_eq!(got.is_some(), near, "{what}");
    let Some(v) = got else {
        assert_eq!(counts(&heap), before, "{what}");
        assert_eq!((heap.made(), heap.grown()), (made, grown), "{what}");
        for (v, (text, _)) in [a, b].into_iter().zip(parts) {
            assert_eq!(of(&heap, v).map(|t| t.bytes()), Some(text.as_bytes()));
        }
        return;
    };
    assert_eq!(of(&heap, v).map(|t| t.bytes()), Some(want.as_bytes()));
    let is_new = v.bits() != a.bits() && v.bits() != b.bits();
    assert_eq!(heap.made() - made, usize::from(is_new), "{what}");
    assert_eq!(heap.grown() - grown, usize::from(in_place), "{what}");
    if let Some(cell) = v.as_cell() {
        assert!(audit(&heap, cell), "{what}");
        let fresh = heap.string(want.as_bytes()).expect("room");
        assert_eq!(of_cell(&heap, cell), of_cell(&heap, fresh), "{what}");
        heap.discard(fresh).expect("live");
    }
    // The caller's reference to the first is the result's, or is given up.
    let held = |place: In| match place {
        In::Literal => 0,
        In::Cell => 1,
        In::Held => 2,
    };
    let mut roots = vec![v];
    roots.extend(vec![a; held(first.1) - usize::from(first.1 != In::Literal)]);
    roots.extend(vec![b; held(more.1)]);
    assert_eq!(heap.audit(roots.into_iter()), Ok(()), "{what}");
}

/// Two strings are joined without a call when the second is short and the first is short, has room
/// or is in a box, and are as they were when they are not.
#[test]
fn short_strings_are_joined_near() {
    let text = |n: usize| "abcdefghijklmnopqrstuvwxyz".repeat(90)[..n].to_string();
    let firsts = (0..=40).chain([63, 64, 65, 70, 500, 2007, 2015, 2016, 2017, 2100]);
    for n in firsts {
        for m in (0..=10).chain([16, 17, 70]) {
            for first in [In::Literal, In::Cell, In::Held] {
                for more in [In::Literal, In::Cell, In::Held] {
                    for fresh in [false, true] {
                        check_near((&text(n), first), (&text(m).to_uppercase(), more), fresh);
                    }
                }
            }
        }
    }
    // Of letters of two, three and four bytes, some lie across the end of a word.
    let letters = ["\u{e9}", "\u{6f22}", "\u{1f600}", "e\u{301}"];
    for n in 0..8 {
        for (a, b) in letters.iter().flat_map(|a| letters.map(|b| (a, b))) {
            let first = "x".repeat(n) + a;
            for place in [In::Literal, In::Cell, In::Held] {
                check_near((&first, place), (b, In::Literal), false);
            }
        }
    }
}

/// A string with no bytes that is in a cell with a word to spare, which may hold anything, is not joined
/// there.
#[test]
fn an_empty_string_in_a_long_cell_is_not_joined_near() {
    for n in 1..=8usize {
        let (mut heap, lit) = spoiled(&"abcdefgh"[..n]);
        let cell = heap.make(Kind::String, &[0, u64::MAX]).expect("room");
        assert!(join_near(&mut heap, &given(Value::cell(cell)), lit).is_none());
        assert_eq!(heap.data(cell), [0, u64::MAX]);
        assert_eq!(
            put_behind(&mut heap, Value::cell(cell), lit),
            Some(How::Pushed)
        );
        assert!(heap.string_is(cell, &b"abcdefgh"[..n]));
    }
}

/// What is no string, was freed or is never counted is not joined there, and is as it was.
#[test]
fn what_is_no_string_is_not_joined_near() {
    let mut freezing = Freezing::default();
    let lit = Value::frozen(freezing.string("ab").expect("room"));
    let empty = Value::frozen(freezing.string("").expect("room"));
    let binary = Value::frozen(freezing.binary(&[5], 8).expect("room"));
    let mut heap = Heap::with_literals(freezing.finish());
    heap.spoil_all_sizes();
    let gone = heap.string(b"cd").expect("room");
    heap.release(gone).expect("live");
    let pair = heap
        .make(Kind::Tuple, &[Value::NIL.bits(); 2])
        .expect("room");
    let for_ever = heap.string(b"ef").expect("room");
    heap.own_times(Value::cell(for_ever), i32::MAX as usize)
        .expect("live");
    let full = heap.string(b"abcdefgh").expect("room");
    let others = [
        binary,
        Value::NIL,
        Value::int(7).expect("small"),
        Value::float(0.5),
        Value::cell(gone),
        Value::cell(pair),
        Value::cell(heap.owner(2, 0)),
    ];
    let (made, grown) = (heap.made(), heap.grown());
    for v in others {
        for (a, b) in [(v, lit), (lit, v), (v, empty), (empty, v), (v, v)] {
            assert!(join_near(&mut heap, &given(a), b).is_none(), "{a:?} {b:?}");
        }
    }
    assert!(join_near(&mut heap, &given(Value::cell(for_ever)), lit).is_none());
    assert!(join_near(&mut heap, &given(empty), Value::cell(gone)).is_none());
    assert_eq!((heap.made(), heap.grown()), (made, grown));
    // A second part that is never counted is read all the same.
    let got = join_near(&mut heap, &given(Value::cell(full)), Value::cell(for_ever));
    let got = got.and_then(Value::as_cell).expect("a string");
    assert!(heap.string_is(got, b"abcdefghef"));
    assert_eq!(heap.held_by(full), Some(0));
}
