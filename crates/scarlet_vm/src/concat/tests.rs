use super::*;
use crate::array::{Seq, seq};
use crate::frozen::Freezing;
use crate::heap::Cell;

/// What an array is, all of whose elements are read the same.
#[derive(Debug, Clone, Copy)]
enum Shape {
    Built,
    /// With its first element in its root, or in a head that another array has too.
    Walked,
    /// Behind an element that it has lost.
    Behind,
    /// A piece of a longer one.
    Cut,
    /// Two that were joined.
    Joined,
}

const SHAPES: [Shape; 5] = [
    Shape::Built,
    Shape::Walked,
    Shape::Behind,
    Shape::Cut,
    Shape::Joined,
];

fn stored(heap: &Heap, v: Value) -> Stored {
    let array = seq(heap, v).and_then(Seq::stored);
    array.expect("an array that stores its elements")
}

fn release(heap: &mut Heap, v: Value) {
    if let Some(cell) = v.as_cell() {
        heap.release(cell).expect("a live cell");
    }
}

/// The array without its first element, which is given up with the rest of it.
fn rest_of(heap: &mut Heap, v: Value) -> Value {
    array::skip(heap, stored(heap, v), 1).expect("room")
}

/// An array of `items`, whose references go to it.
fn array_of(heap: &mut Heap, shape: Shape, items: &[Value]) -> Value {
    let other = |heap: &mut Heap| Value::cell(heap.string(b"another").expect("room"));
    match shape {
        Shape::Built => array::from_values(heap, items).expect("room"),
        Shape::Walked => {
            let whole = array::from_values(heap, items).expect("room");
            let walked = match whole.as_cell() {
                Some(cell) if array::tree(heap, cell).is_some() => {
                    array::uncons(heap, cell, false).expect("room")
                }
                Some(_) | None => None,
            };
            if let Some((_, rest)) = walked {
                release(heap, rest);
            }
            whole
        }
        Shape::Behind => {
            let all = [&[other(heap)], items].concat();
            let whole = array::from_values(heap, &all).expect("room");
            rest_of(heap, whole)
        }
        Shape::Cut => {
            let mut all: Vec<Value> = (0..40).map(|_| other(heap)).collect();
            all.extend(items);
            all.extend((0..7).map(|_| other(heap)));
            let whole = array::from_values(heap, &all).expect("room");
            let whole = stored(heap, whole);
            array::slice(heap, whole, 40, 40 + items.len()).expect("room")
        }
        Shape::Joined => {
            let (a, b) = items.split_at(items.len() / 3);
            let [a, b] = [a, b].map(|part| {
                let part = array::from_values(heap, part).expect("room");
                stored(heap, part)
            });
            match array::join(heap, a, b).expect("room") {
                array::Joined::All(v) => v,
                array::Joined::Some(..) => panic!("a long join"),
            }
        }
    }
}

fn spell(heap: &Heap, v: Value) -> Vec<u8> {
    text::of(heap, v).expect("a string").to_vec()
}

fn concat_of(heap: &mut Heap, array: Value, between: Option<Value>) -> Result<Value, Stop> {
    let array = stored(heap, array);
    concat(heap, array, between)
}

/// Join an array of `parts` in every shape it may have, and look at all of the heap behind
/// each join. A part whose place in the list is even is a literal and any other a cell.
fn check(parts: &[String], between: Option<&str>) {
    let what = format!("{} parts, {between:?}", parts.len());
    let want = parts.join(between.unwrap_or(""));
    for lits in [false, true] {
        let mut freezing = Freezing::default();
        let frozen: Vec<Value> = parts
            .iter()
            .map(|t| Value::frozen(freezing.string(t).expect("room")))
            .collect();
        let between_lit = between.map(|t| Value::frozen(freezing.string(t).expect("room")));
        let mut heap = Heap::with_literals(freezing.finish());
        heap.spoil_sizes((want.len() / 8 + 24).min(254));
        let between = match (between, lits) {
            (Some(t), false) => Some(Value::cell(heap.string(t.as_bytes()).expect("room"))),
            (_, true) | (None, _) => between_lit,
        };
        for shape in SHAPES {
            let mut items = Vec::new();
            for (i, t) in parts.iter().enumerate() {
                items.push(match lits && i % 2 == 0 {
                    true => frozen[i],
                    false => Value::cell(heap.string(t.as_bytes()).expect("room")),
                });
            }
            let array = array_of(&mut heap, shape, &items);
            for held in [false, true] {
                if held && let Some(cell) = array.as_cell() {
                    heap.share(cell).expect("a live cell");
                }
                let holds = [array]
                    .into_iter()
                    .chain(between)
                    .chain(held.then_some(array));
                let holds: Vec<Value> = holds.collect();
                heap.audit(holds.iter().copied()).expect("a whole heap");
                let cells: Vec<Cell> = items.iter().filter_map(|v| v.as_cell()).collect();
                heap.spoil(&cells);
                let (made, live) = (heap.made(), heap.live());
                let got = concat_of(&mut heap, array, between).expect("room");
                let new = heap.made() - made;
                if new > 0 {
                    heap.spoil(&[got.as_cell().expect("a new cell")]);
                }
                assert_eq!(spell(&heap, got), want.as_bytes(), "{what} {shape:?}");
                let one = parts.contains(&want)
                    || (parts.len() == 2 && want.len() == parts_between(between, &heap));
                // A part or the string between that is all of it is it.
                assert_eq!(new == 0, one, "{what} {shape:?}");
                let after = holds.iter().copied().chain([got]);
                heap.audit(after).expect("a whole heap");
                release(&mut heap, got);
                heap.audit(holds.iter().copied()).expect("a whole heap");
                assert_eq!(heap.live(), live, "{what} {shape:?}");
                if held {
                    release(&mut heap, array);
                }
            }
            release(&mut heap, array);
        }
        if let Some(v) = between {
            release(&mut heap, v);
        }
        assert_eq!(heap.live(), 0, "{what}");
    }
}

/// How long the string between two is.
fn parts_between(between: Option<Value>, heap: &Heap) -> usize {
    between
        .and_then(|v| text::of(heap, v))
        .map_or(usize::MAX, Text::len)
}

/// `n` strings of about `len` bytes, no two alike.
fn strings(n: usize, len: usize) -> Vec<String> {
    let letters = || "abcdefghijklmnopqrstuvwxyzé漢".chars().cycle();
    (0..n)
        .map(|i| letters().skip(i % 23).take(len + i % 3).collect())
        .collect()
}

const BETWEEN: [Option<&str>; 6] = [
    None,
    Some(""),
    Some(","),
    Some(", "),
    Some("nine byte"),
    Some("a good deal longer than what it is between"),
];

#[test]
fn an_array_of_any_shape_is_joined() {
    for n in [1, 2, 3, 16, 32, 33, 65] {
        for len in [0, 1, 7, 8, 9, 16, 17, 40] {
            for between in BETWEEN {
                check(&strings(n, len), between);
            }
        }
    }
    for between in [None, Some(", ")] {
        check(&strings(1100, 6), between);
        check(&strings(1100, 40), between);
    }
}

/// Every length about those at which a string is made in another way.
#[test]
fn a_join_of_any_length_is_made() {
    for len in (0..=26).chain([127, 128, 129, 135, 136, 137, 500, 2007, 2008, 2009]) {
        for more in [0, 1, 8] {
            for between in [None, Some("-")] {
                check(&["q".repeat(len), "r".repeat(more)], between);
                check(&["r".repeat(more), "q".repeat(len)], between);
            }
        }
    }
    for len in [2015, 2016, 2017, 2023, 2024, 2025, 4032, 5000] {
        let mut parts = vec!["word".to_string(); len / 4];
        parts.push("wor"[..len % 4].to_string());
        check(&parts, None);
        check(&parts[..len / 8], Some("sep,"));
        check(&["q".repeat(len), String::new()], None);
        check(&["q".repeat(len - 1), "r".to_string()], None);
    }
}

/// Where only one of them has any bytes, it is the one that is given.
#[test]
fn a_part_that_is_all_of_it_is_it() {
    for at in 0..4 {
        for text in ["", "a", "a string of more than a word"] {
            let mut parts = vec![String::new(); 4];
            parts[at] = text.to_string();
            check(&parts, None);
            check(&parts, Some(""));
            check(&parts, Some(","));
            check(&parts[at..=at], Some(","));
        }
    }
    check(&[String::new(), String::new()], Some(","));
    check(&[String::new(), String::new(), String::new()], Some(","));
    check(&["a".to_string(), String::new()], Some("a"));
}

/// One string may be every part and what is between them.
#[test]
fn a_string_is_joined_with_itself() {
    for (text, n) in [
        ("ab", 2),
        ("ab", 40),
        ("a string of three words", 100),
        ("", 5),
    ] {
        let mut heap = Heap::default();
        let cell = heap.string(text.as_bytes()).expect("room");
        for _ in 0..n {
            heap.share(cell).expect("live");
        }
        let v = Value::cell(cell);
        let array = array::from_values(&mut heap, &vec![v; n]).expect("room");
        let got = concat_of(&mut heap, array, Some(v)).expect("room");
        assert_eq!(spell(&heap, got), vec![text; n].join(text).as_bytes());
        heap.audit([v, array, got].into_iter())
            .expect("a whole heap");
        release(&mut heap, array);
        // The array may have been all that held its elements.
        release(&mut heap, v);
        assert_eq!(spell(&heap, got), vec![text; n].join(text).as_bytes());
        release(&mut heap, got);
        assert_eq!(heap.live(), 0);
    }
}

/// The run stops where there is no room, and nothing is left behind.
#[test]
fn a_join_with_no_room_makes_nothing() {
    for (n, len) in [
        (2, 1),
        (2, 8),
        (20, 6),
        (20, 7),
        (33, 60),
        (33, 61),
        (40, 400),
    ] {
        for between in [None, Some(",")] {
            let parts = strings(n, len);
            let bytes = parts.join(between.unwrap_or("")).len();
            let words = bytes.div_ceil(8) + 1;
            let mut heap = Heap::default();
            let items: Vec<Value> = parts
                .iter()
                .map(|t| Value::cell(heap.string(t.as_bytes()).expect("room")))
                .collect();
            let array = array::from_values(&mut heap, &items).expect("room");
            let between = between.map(|t| Value::cell(heap.string(t.as_bytes()).expect("room")));
            let (made, live, used) = (heap.made(), heap.live(), heap.words_used());
            let mut room = false;
            for more in 0..words + 80 {
                heap.limit_to(used + more);
                match concat_of(&mut heap, array, between) {
                    Err(stop) => {
                        assert_eq!(stop, Stop::HeapFull);
                        assert_eq!((heap.made(), heap.live()), (made, live), "{n} {len}");
                    }
                    Ok(v) => {
                        assert!(more >= words, "{n} {len} {more}");
                        release(&mut heap, v);
                        room = true;
                        break;
                    }
                }
                let holds = [array].into_iter().chain(between);
                heap.audit(holds).expect("a whole heap");
            }
            assert!(room, "{n} {len}");
        }
    }
}

/// One that is longer than any string is refused before any of it is made.
#[test]
fn a_join_too_long_is_refused() {
    let mut heap = Heap::default();
    let big = heap.string(&vec![b'a'; 1 << 20]).expect("room");
    let n = 3000;
    for _ in 1..n {
        heap.share(big).expect("live");
    }
    let array = array::from_values(&mut heap, &vec![Value::cell(big); n]).expect("room");
    let (made, used) = (heap.made(), heap.words_used());
    for between in [None, Some(Value::cell(big))] {
        let got = concat_of(&mut heap, array, between).map(Value::bits);
        assert_eq!(got, Err(Stop::HeapFull));
    }
    assert_eq!((heap.made(), heap.words_used()), (made, used));
    heap.audit([array].into_iter()).expect("a whole heap");
}

/// An element that is no string stops the run, whichever it is, and so does what is between.
#[test]
fn only_strings_are_joined() {
    let mut heap = Heap::default();
    let s = heap.string(b"a string").expect("room");
    let freed = heap.string(b"gone").expect("room");
    heap.release(freed).expect("live");
    let binary = heap.owner(2, 4);
    let wrongs = [
        Value::NIL,
        Value::int(4).expect("small"),
        Value::EMPTY_ARRAY,
        Value::cell(binary),
        Value::cell(freed),
    ];
    for wrong in wrongs {
        let stop = Err(Stop::broken(Broken::NotString(wrong.view())));
        for n in [1, 2, 33, 100] {
            for at in [0, n / 2, n - 1] {
                let mut items = vec![Value::cell(s); n];
                items[at] = wrong;
                // The references are the array's, and it is never given up.
                let array = array::from_values(&mut heap, &items).expect("room");
                let made = heap.made();
                for between in [None, Some(Value::cell(s))] {
                    let got = concat_of(&mut heap, array, between).map(Value::bits);
                    assert_eq!(got, stop, "{at} of {n}");
                }
                assert_eq!(heap.made(), made);
            }
            let array = array::from_values(&mut heap, &vec![Value::cell(s); n]).expect("room");
            let got = concat_of(&mut heap, array, Some(wrong)).map(Value::bits);
            assert_eq!(got, stop, "between {n}");
        }
    }
}

/// An array with a part that is freed stops the run, and says where.
#[test]
fn a_part_that_is_freed_stops_the_run() {
    let mut heap = Heap::default();
    let s = heap.string(b"a string").expect("room");
    let array = array::from_values(&mut heap, &vec![Value::cell(s); 100]).expect("room");
    let cell = array.as_cell().expect("a tree");
    let tail = heap.field(cell, 3).expect("a tail").as_cell();
    heap.discard(tail.expect("a short array")).expect("live");
    let got = concat_of(&mut heap, array, None).map(Value::bits);
    let index = 96;
    let stop = Stop::broken(Broken::NoArrayElement { index });
    assert_eq!(got, Err(stop));
}
