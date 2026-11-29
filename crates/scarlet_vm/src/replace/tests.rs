use super::*;
use crate::frozen::Freezing;

/// What `text` is with `new` in place of each `on`.
fn want(text: &str, on: &str, new: &str) -> String {
    if on.is_empty() {
        let all: Vec<String> = text.chars().map(String::from).collect();
        return all.join(new);
    }
    text.split(on).collect::<Vec<_>>().join(new)
}

/// A heap with a cell and a literal of each of `texts`, and every size of cell that a string
/// not much longer than they are has freed with junk in it.
fn heap_of<const N: usize>(texts: [&str; N]) -> (Heap, [[Value; N]; 2]) {
    let mut freezing = Freezing::default();
    let lits = texts.map(|t| Value::frozen(freezing.string(t).expect("room")));
    let mut heap = Heap::with_literals(freezing.finish());
    let longest = texts.iter().map(|t| t.len()).max().unwrap_or(0);
    heap.spoil_sizes((longest / 2 + 24).min(254));
    let cells = texts.map(|t| heap.string(t.as_bytes()).expect("room"));
    heap.spoil(&cells);
    (heap, [cells.map(Value::cell), lits])
}

/// Replace, and look at all of the heap behind it.
fn check(heap: &mut Heap, held: &[Value], s: Value, on: Value, new: Value) {
    let spell = |heap: &Heap, v| {
        let bytes = text::of(heap, v).expect("a string").to_vec();
        String::from_utf8(bytes).expect("UTF-8")
    };
    let (text, pattern, with) = (spell(heap, s), spell(heap, on), spell(heap, new));
    let want = want(&text, &pattern, &with);
    let what = format!(
        "{} {} {}",
        &text[..text.len().min(60)],
        &pattern[..pattern.len().min(40)],
        &with[..with.len().min(40)]
    );
    let (made, live) = (heap.made(), heap.live());
    let got = replace(heap, s, on, new).expect("room");
    if let Some(cell) = got.as_cell()
        && heap.made() > made
    {
        heap.spoil(&[cell]);
    }
    assert_eq!(spell(heap, got), want, "{what}");
    let nothing = pattern == with || text.matches(&pattern).next().is_none();
    let one_scalar = pattern.is_empty() && text.chars().count() < 2;
    if nothing || one_scalar {
        assert_eq!(got.bits(), s.bits(), "{what}");
    } else if text == pattern {
        assert_eq!(got.bits(), new.bits(), "{what}");
    } else {
        assert_eq!(heap.made(), made + 1, "{what}");
    }
    if got.bits() == s.bits() || got.bits() == new.bits() {
        assert_eq!(heap.made(), made, "{what}");
    }
    let all = held.iter().copied().chain([got]);
    heap.audit(all).expect("a whole heap");
    if let Some(cell) = got.as_cell() {
        heap.release(cell).expect("a live cell");
    }
    heap.audit(held.iter().copied()).expect("a whole heap");
    assert_eq!(heap.live(), live, "{what}");
}

fn check_all(text: &str, on: &str, new: &str) {
    let (mut heap, [cells, lits]) = heap_of([text, on, new]);
    for (s, on, new) in [
        (cells[0], cells[1], cells[2]),
        (lits[0], lits[1], lits[2]),
        (cells[0], lits[1], lits[2]),
        (lits[0], cells[1], lits[2]),
        (lits[0], lits[1], cells[2]),
    ] {
        check(&mut heap, &cells, s, on, new);
    }
}

#[test]
fn every_pattern_is_replaced() {
    let texts = [
        "",
        "a",
        "é",
        "aa",
        "aaa",
        "aaaaaaa",
        "abab",
        "ababa",
        "abcabcabc",
        "a,b,c",
        ",a,,b,",
        ",,",
        "é漢é漢é",
        "😀a😀",
        "id=77,user=u123,score=48213,tag=amber-birch",
        "abcdefghijklmnopqrstuvwxyz",
        "a\0b\0",
        "e\u{301}e\u{301}",
        "\u{301}",
    ];
    let patterns = [
        "",
        "a",
        "aa",
        "aba",
        "abc",
        ",",
        ",,",
        "é",
        "漢é",
        "=",
        "z",
        "\0",
        "é漢é漢é",
        "😀",
        "ab",
        "\u{301}",
        "a,b,c",
        "nothing like it, and longer than a word",
    ];
    let news = [
        "",
        "a",
        "b",
        "aa",
        "é",
        ": ",
        "eight by",
        "nine byte",
        "sixteen bytes it",
        "seventeen bytes i",
        "and a good deal more than that, so that it is copied",
    ];
    for text in texts {
        for on in patterns {
            for new in news {
                check_all(text, on, new);
            }
        }
    }
}

/// Runs between the patterns of every length about the ones that are copied in a way of
/// their own, at each place in a word.
#[test]
fn what_is_between_is_copied() {
    let letters = || "bcdefghijklmnopqrstuvwxyz".chars().cycle();
    for before in 0..34 {
        for behind in [0, 1, 7, 8, 9, 15, 16, 17, 33] {
            let text: String = letters()
                .take(before)
                .chain(['a'])
                .chain(letters().skip(3).take(behind))
                .chain(['a'])
                .chain(letters().take(before))
                .collect();
            for new in ["", "AB", "ABCDEFGH", "ABCDEFGHIJKL"] {
                check_all(&text, "a", new);
            }
        }
    }
}

/// The lengths at which a string is made in another way: out of the few words on the stack,
/// out of all that an arena's cell has, and in a box.
#[test]
fn a_result_of_any_length_is_made() {
    let lens = [
        0, 1, 7, 8, 9, 127, 128, 129, 135, 136, 137, 1000, 2007, 2008, 2009, 2015, 2016, 2017,
        2023, 2024, 2025, 2031, 2032, 5000,
    ];
    for len in lens {
        for new in ["", "x", "xy", "xyz", "a replacement of many bytes"] {
            // One place and all the others not, at the front, the back and in the middle.
            let Some(rest) = usize::checked_sub(len, new.len()) else {
                continue;
            };
            for at in [0, rest / 2, rest] {
                let text = format!("{}#-{}", "q".repeat(at), "q".repeat(rest - at));
                check_all(&text, "#-", new);
            }
            // Each place is another.
            let many = "#.".repeat(len / 2);
            check_all(&many, "#", new);
        }
    }
}

/// As many places as are kept, and one or two more or fewer. Of a pattern of more than 32
/// bytes they are all kept, and of one of 32 they are not.
#[test]
fn any_number_of_places_is_found() {
    let long = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJ";
    let patterns = [
        ("a", "b"),
        ("ab", "c"),
        ("abcdefghij", ""),
        ("é", ""),
        (&long[..32], "-"),
        (&long[..33], "-"),
        (long, "ab"),
        (long, ""),
    ];
    for n in (0..20).chain([33, 100, 1000]) {
        for (on, gap) in patterns {
            let text = format!("{gap}{on}").repeat(n);
            for new in ["", "-", "--------", "a longer one than that is"] {
                check_all(&text, on, new);
                check_all(&format!("{text}z"), on, new);
            }
        }
        let wide: String = "é漢a😀".chars().cycle().take(n).collect();
        for new in ["", "-", "é", "more than a word"] {
            check_all(&wide, "", new);
        }
    }
}

/// A pattern that nearly matches at every byte, and one that goes over itself.
#[test]
fn a_pattern_that_is_part_of_itself_is_replaced_from_the_left() {
    for n in [1, 2, 3, 4, 5, 30, 63, 64, 65, 96, 97, 200, 2016] {
        let text = "a".repeat(n);
        for k in [1, 2, 3, 31, 32, 33, 63, 64, 96, 97, 199] {
            if k <= n + 1 {
                check_all(&text, &"a".repeat(k), "b");
                check_all(&text, &"a".repeat(k), "");
                check_all(&text, &format!("{}b", "a".repeat(k)), "c");
                check_all(
                    &format!("{text}b{text}"),
                    &format!("{}b", "a".repeat(k)),
                    "c",
                );
            }
        }
    }
}

/// The three may be one string.
#[test]
fn a_string_is_replaced_in_itself() {
    for text in ["", "a", "é", "abc", "a longer one than a word"] {
        let (mut heap, all) = heap_of([text, "b"]);
        for [a, b] in all {
            for (s, on, new) in [(a, a, a), (a, a, b), (a, b, a), (b, a, a), (b, b, a)] {
                check(&mut heap, &all[0], s, on, new);
            }
        }
    }
}

/// The run stops where there is no room, and nothing is left behind.
#[test]
fn a_replacement_with_no_room_makes_nothing() {
    for len in [1, 8, 9, 100, 127, 128, 129, 2000, 2016, 2017, 5000, 40_000] {
        for on in ["#", "##"] {
            let text = format!("{on}{}", "q".repeat(len));
            let mut heap = Heap::default();
            let cells = [text.as_str(), on, "--"].map(|t| heap.string(t.as_bytes()));
            let [s, on, new] = cells.map(|c| Value::cell(c.expect("room")));
            let (made, live, used) = (heap.made(), heap.live(), heap.words_used());
            let words = (len + 2).div_ceil(8) + 1;
            let mut refused = 0;
            for more in 0..words + 80 {
                heap.limit_to(used + more);
                match replace(&mut heap, s, on, new) {
                    Err(stop) => {
                        assert_eq!(stop, Stop::HeapFull);
                        assert_eq!((heap.made(), heap.live()), (made, live), "{len} {more}");
                        refused += 1;
                    }
                    Ok(v) => {
                        assert!(more >= words, "{len} {more}");
                        heap.release(v.as_cell().expect("a cell")).expect("live");
                        break;
                    }
                }
                heap.audit([s, on, new].into_iter()).expect("a whole heap");
            }
            assert!(refused >= words, "{len} {refused}");
        }
    }
}

/// A result that is longer than any string is refused before any of it is made.
#[test]
fn a_result_too_long_is_refused() {
    let (text, new) = ("a".repeat(1 << 20), "b".repeat(1 << 12));
    let (mut heap, [[s, on, new], _]) = heap_of([&text, "a", &new]);
    let (made, used) = (heap.made(), heap.words_used());
    assert_eq!(
        replace(&mut heap, s, on, new).map(Value::bits),
        Err(Stop::HeapFull)
    );
    let between = heap.string(b"").expect("room");
    let empty = Value::cell(between);
    let got = replace(&mut heap, s, empty, new).map(Value::bits);
    assert_eq!(got, Err(Stop::HeapFull));
    assert!(heap.words_used() <= used + 2 && heap.made() == made + 1);
    heap.audit([s, on, new, empty].into_iter())
        .expect("a whole heap");
}

/// What is no string stops the run, whichever of the three it is.
#[test]
fn only_strings_are_replaced() {
    let (mut heap, [[s, on, new], _]) = heap_of(["abc", "b", "x"]);
    let freed = heap.string(b"gone").expect("room");
    heap.release(freed).expect("live");
    let binary = Value::cell(heap.owner(2, 4));
    let (made, live) = (heap.made(), heap.live());
    for wrong in [Value::NIL, Value::EMPTY_ARRAY, Value::cell(freed), binary] {
        let stop = Err(Stop::broken(Broken::NotString(wrong.view())));
        for (a, b, c) in [(wrong, on, new), (s, wrong, new), (s, on, wrong)] {
            assert_eq!(replace(&mut heap, a, b, c).map(Value::bits), stop);
            assert_eq!((heap.made(), heap.live()), (made, live));
        }
    }
    heap.audit([s, on, new, binary].into_iter())
        .expect("a whole heap");
}

/// A hostile text and pattern take time in proportion to how long they are. A search that
/// started again at each place would compare some 2^38 bytes here.
#[test]
fn a_hostile_pattern_is_found_in_time() {
    let n = 1 << 20;
    let a = "a".repeat(n);
    for (on, new) in [
        (format!("{}b", "a".repeat(n / 2)), "x".to_string()),
        (format!("b{}", "a".repeat(n / 2)), "x".to_string()),
        ("a".repeat(n - 50), "x".to_string()),
        ("a".repeat(33), "y".repeat(33)),
        ("aa".to_string(), String::new()),
    ] {
        let (mut heap, [cells, _]) = heap_of([&a, &on, &new]);
        let [s, on, new] = cells;
        check(&mut heap, &cells, s, on, new);
    }
}

/// A long pattern is never searched for twice, and of a short one there is never a list.
#[test]
fn every_place_of_a_long_pattern_is_kept() {
    let letters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJ";
    for n in [0, 1, 15, 16, 17, 18, 300] {
        for (len, long) in [(0, false), (1, false), (32, false), (33, true), (36, true)] {
            let on = &letters[..len];
            let text = format!("-{on}").repeat(n);
            let (heap, [[s, on], _]) = heap_of([&text, on]);
            let [s, on] = [s, on].map(|v| text::of(&heap, v).expect("a string"));
            let mut places = Places::NONE;
            places.find(on, s).expect("room");
            // One with no bytes is between every two.
            let found = if len == 0 { n.saturating_sub(1) } else { n };
            assert_eq!(places.found, found, "{n} of {len}");
            let kept = places.all().map(|all| all.concat());
            let ends = match long || found <= FEW {
                true if len == 0 => Some((1..n).collect()),
                true => Some((0..n).map(|i| i * (len + 1) + 1).collect()),
                false => None,
            };
            assert_eq!(kept, ends, "{n} of {len}");
            assert!(long || places.more.capacity() == 0, "{n} of {len}");
        }
    }
}
