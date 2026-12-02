use std::collections::BTreeMap;

use num_bigint::BigInt;
use scarlet_ir::TypeId;
use scarlet_ir::core_ir::{FuncIdx, TypeNames, VariantNames, VariantRef};

use super::*;
use crate::bigint;
use crate::code::Taken;
use crate::frame::{FIRST, Given, WINDOW, window};
use crate::frozen::{Freezing, Frozen};

const COLOUR: TypeId = TypeId(1);

fn types() -> Types {
    let variant = |name: &str| VariantNames {
        name: name.to_string(),
        fields: Vec::new(),
    };
    let colour = TypeNames {
        name: "Colour".to_string(),
        variants: vec![variant("Red"), variant("Ultramarine")],
    };
    BTreeMap::from([(COLOUR, colour)])
}

fn colour(variant_idx: u16) -> Value {
    Value::nullary(VariantRef {
        type_id: COLOUR,
        variant_idx,
    })
}

/// `n` bytes, which begin at another place in the alphabet for each `from`.
fn text(n: usize, from: usize) -> String {
    let all = "abcdefghijklmnopqrstuvwxyz".chars().cycle();
    all.skip(from % 26).take(n).collect()
}

struct Dice(u64);

impl Dice {
    fn roll(&mut self, below: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 >> 33).expect("31 bits") % below
    }

    fn one<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.roll(of.len())]
    }
}

/// The lengths at which a join is made in another way, and those about them.
const EDGES: [usize; 43] = [
    0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 23, 24, 25, 33, 63, 64, 65, 119, 120, 121, 127, 128, 129, 136,
    137, 247, 255, 256, 257, 503, 504, 505, 511, 512, 513, 600, 2015, 2016, 2017, 2024, 2025, 2500,
    5000,
];

fn joined(heap: &mut Heap, parts: &[Value]) -> Result<Value, Stop> {
    join(heap, &types(), parts.iter().copied())
}

fn bytes(heap: &Heap, v: Value) -> Vec<u8> {
    text::of(heap, v).expect("a string").to_vec()
}

/// A heap with a literal and a cell of each of `texts`, and every size of cell freed with
/// junk in it.
fn heap_of(texts: &[String]) -> (Heap, Vec<[Value; 2]>) {
    let mut freezing = Freezing::default();
    let lits = texts.iter().map(|t| freezing.string(t).expect("room"));
    let lits: Vec<_> = lits.collect();
    let mut heap = Heap::with_literals(freezing.finish());
    heap.spoil_all_sizes();
    let cells = texts.iter().map(|t| heap.string(t.as_bytes()));
    let cells: Vec<Value> = cells.map(|c| Value::cell(c.expect("room"))).collect();
    let all: Vec<Cell> = cells.iter().filter_map(|v| v.as_cell()).collect();
    heap.spoil(&all);
    let both = cells.into_iter().zip(lits);
    let both = both.map(|(cell, lit)| [cell, Value::frozen(lit)]).collect();
    (heap, both)
}

/// Join `parts`, which are `want` in all, and look at all of the heap behind it. The join
/// has made one cell, or none where one part is all of it, and has only its own references.
fn check(heap: &mut Heap, parts: &[Value], want: &[u8]) {
    let what = || format!("{parts:?} {}", want.len());
    let whole = parts.iter().copied().rfind(|v| match text::of(heap, *v) {
        Some(text) => text.len() == want.len(),
        None => false,
    });
    let whole = whole.filter(|_| !parts.is_empty());
    let (made, live) = (heap.made(), heap.live());
    let roots: Vec<Value> = {
        let mut cells: Vec<Value> = Vec::new();
        let new = |cells: &[Value], v: &Value| cells.iter().all(|c| c.bits() != v.bits());
        for v in parts.iter().filter(|v| v.as_cell().is_some()) {
            if new(&cells, v) {
                cells.push(*v);
            }
        }
        cells
    };
    let v = joined(heap, parts).expect("room");
    if let Some(cell) = v.as_cell()
        && whole.is_none()
    {
        heap.spoil(&[cell]);
    }
    assert_eq!(bytes(heap, v), want, "{}", what());
    assert_eq!(
        heap.made() - made,
        usize::from(whole.is_none()),
        "{}",
        what()
    );
    if let Some(whole) = whole {
        assert_eq!(bytes(heap, whole), want, "{}", what());
        let same = parts.iter().any(|p| p.bits() == v.bits());
        assert!(same, "{}", what());
    }
    if let Some(cell) = v.as_cell() {
        let holders = 1 + usize::from(roots.iter().any(|r| r.bits() == v.bits()));
        let holders = i32::try_from(holders).expect("few");
        assert_eq!(heap.held_by(cell), Some(holders), "{}", what());
        heap.release(cell).expect("a live cell");
    }
    assert_eq!(heap.live(), live, "{}", what());
}

/// Two parts of every length at which a join is made in another way, as cells and as
/// literals.
#[test]
fn two_strings_are_joined_at_every_length() {
    for a in EDGES {
        let texts: Vec<String> = [text(a, 0)]
            .into_iter()
            .chain(EDGES.map(|b| text(b, 7)))
            .collect();
        let (mut heap, values) = heap_of(&texts);
        for (b, other) in values.iter().zip(&texts).skip(1) {
            for x in values[0] {
                for y in b {
                    check(&mut heap, &[x, *y], (texts[0].clone() + other).as_bytes());
                }
            }
        }
        let all = values.iter().map(|[cell, _]| *cell);
        heap.audit(all).expect("a whole heap");
    }
}

/// Every length of a result, from parts that end in every place of a word.
#[test]
fn a_result_has_every_length() {
    for n in (0..=140).chain(500..=530).chain(2005..=2030) {
        for cut in [0, 1, 2, 3, 5, 7, 8, 9, 13, 16, 17] {
            let whole = text(n, 3);
            let (a, b) = whole.split_at(cut.min(n));
            let (b, c) = b.split_at(cut.min(b.len()));
            let texts = [a, b, c, ""].map(str::to_string);
            let (mut heap, values) = heap_of(&texts);
            let [a, b, c, none] = [0, 1, 2, 3].map(|i| values[i]);
            for k in [0, 1] {
                check(&mut heap, &[a[k], b[1 - k], c[k]], whole.as_bytes());
                let with_none = [none[k], a[k], none[0], none[1], b[k], c[1 - k], none[k]];
                check(&mut heap, &with_none, whole.as_bytes());
            }
            let cells = values.iter().map(|[cell, _]| *cell);
            heap.audit(cells).expect("a whole heap");
        }
    }
}

/// Many parts of every kind, each as often as it comes, against what they are when they are
/// put one behind the other.
#[test]
fn parts_of_every_kind_are_joined_in_order() {
    let mut dice = Dice(0x9E37_79B9_7F4A_7C15);
    let mut texts: Vec<String> = EDGES[..40].iter().map(|n| text(*n, 11)).collect();
    texts.extend(["é", "漢字", "a\0", "\0", "😀é"].map(String::from));
    let (mut heap, strings) = heap_of(&texts);
    let mut all: Vec<(Value, String)> = Vec::new();
    for (both, text) in strings.iter().zip(&texts) {
        all.extend(both.map(|v| (v, text.clone())));
    }
    let short = all.iter().filter(|(_, t)| t.len() < 20).cloned();
    let short: Vec<_> = short.collect();
    let mut shown: Vec<(Value, String)> = Vec::new();
    let small = |n: i64| Value::int(n).expect("small");
    for n in [
        0,
        7,
        -1,
        12_345_678,
        -123_456_789,
        (1 << 50) - 1,
        -(1 << 50),
    ] {
        shown.push((small(n), n.to_string()));
    }
    let mut big = |n: BigInt| {
        let text = n.to_string();
        shown.push((bigint::value(&mut heap, n).expect("room"), text));
    };
    big(BigInt::from(1u64 << 50));
    big(-BigInt::from(u64::MAX));
    big(BigInt::from(u64::MAX) + 1);
    big(BigInt::from(10).pow(60));
    big(-BigInt::from(7).pow(400));
    big(BigInt::from(3).pow(2000));
    for x in [
        0.0,
        -0.0,
        1.5,
        0.1,
        -1e-5,
        1.0 / 3.0,
        1e300,
        f64::MIN_POSITIVE,
        f64::MAX,
    ] {
        let text = String::from_utf8(float::text(x).to_vec()).expect("ASCII");
        shown.push((Value::float(x), text));
    }
    let names = [
        (Value::NIL, "Nil"),
        (Value::bool(true), "True"),
        (Value::bool(false), "False"),
        (colour(0), "Red"),
        (colour(1), "Ultramarine"),
    ];
    shown.extend(names.map(|(v, t)| (v, t.to_string())));
    let roots: Vec<Value> = all.iter().chain(&shown).map(|(v, _)| *v).collect();
    let cells: Vec<Value> = roots
        .into_iter()
        .filter(|v| v.as_cell().is_some())
        .collect();
    let kinds: [&[(Value, String)]; 3] = [&all, &short, &shown];
    let mut lens = [0, 0, 0];
    for n in 0..3000 {
        let many = dice.one(&[1, 2, 3, 4, 8, 9, 40, 90]);
        let of = dice.one(&[0, 1, 2, 3, 3, 4]);
        let mut parts = Vec::new();
        let mut want = String::new();
        for _ in 0..dice.roll(many + 1) {
            let kind = match of {
                3 => kinds[1 + dice.roll(2)],
                4 => kinds[dice.roll(3)],
                of => kinds[of],
            };
            let (v, text) = &kind[dice.roll(kind.len())];
            parts.push(*v);
            want.push_str(text);
        }
        lens[match want.len() {
            0..=128 => 0,
            129..=512 => 1,
            _ => 2,
        }] += 1;
        check(&mut heap, &parts, want.as_bytes());
        if n % 100 == 0 {
            heap.audit(cells.iter().copied()).expect("a whole heap");
        }
    }
    assert!(lens.iter().all(|n| *n > 400), "{lens:?}");
}

/// A join of no parts is the empty string, and one of nothing but empty strings is one of
/// them.
#[test]
fn a_join_of_nothing_is_empty() {
    let (mut heap, values) = heap_of(&[String::new()]);
    let [cell, lit] = values[0];
    check(&mut heap, &[], b"");
    for parts in [&[cell][..], &[lit], &[cell, lit], &[lit, lit, cell]] {
        check(&mut heap, parts, b"");
    }
    heap.audit([cell].into_iter()).expect("a whole heap");
}

/// Where one part has all the bytes there are, the join is that part, however many of no
/// bytes are beside it, and the part is held once more.
#[test]
fn a_part_that_is_all_of_it_is_the_result() {
    for n in [1, 8, 20, 129, 600, 2500] {
        let (mut heap, values) = heap_of(&[text(n, 0), String::new()]);
        for v in values[0] {
            for none in values[1] {
                for parts in [&[v][..], &[v, none], &[none, v], &[none, none, v, none]] {
                    let made = heap.made();
                    let got = joined(&mut heap, parts).expect("room");
                    assert_eq!((got.bits(), heap.made()), (v.bits(), made));
                    heap.audit([values[0][0], values[1][0], got].into_iter())
                        .expect("a whole heap");
                    if let Some(cell) = got.as_cell() {
                        heap.release(cell).expect("a live cell");
                    }
                }
                let twice = joined(&mut heap, &[v, none, v]).expect("room");
                assert_ne!(twice.bits(), v.bits());
                let cell = twice.as_cell().expect("a cell");
                heap.release(cell).expect("a live cell");
            }
        }
        // A number is no string, so it is shown in a new one.
        let seven = Value::int(7).expect("small");
        let got = joined(&mut heap, &[values[1][1], seven]).expect("room");
        assert_eq!(bytes(&heap, got), b"7");
    }
}

/// A join that the heap has no room for is refused with nothing made and nothing held,
/// whichever way it is made, and one that is one of its parts needs no room.
#[test]
fn a_join_with_no_room_is_refused() {
    let texts: Vec<String> = [1, 9, 100, 300, 2000, 6000].map(|n| text(n, 0)).to_vec();
    for i in 0..texts.len() {
        for j in 0..texts.len() {
            let mut heap = Heap::default();
            let [a, b] = [i, j].map(|i| heap.string(texts[i].as_bytes()).expect("room"));
            let [a, b] = [a, b].map(Value::cell);
            heap.limit_to(0);
            let seven = Value::int(7).expect("small");
            let before = (heap.live(), heap.made(), heap.words_carved());
            for parts in [
                &[a, b][..],
                &[a, seven],
                &[seven, b],
                &[a, seven, b, seven, a, a, a, seven, b],
            ] {
                assert_eq!(joined(&mut heap, parts).err(), Some(Stop::HeapFull));
                assert_eq!((heap.live(), heap.made(), heap.words_carved()), before);
                heap.audit([a, b].into_iter()).expect("a whole heap");
            }
            let whole = joined(&mut heap, &[a]).expect("it is there");
            assert_eq!(whole.bits(), a.bits());
            heap.audit([a, b, whole].into_iter()).expect("a whole heap");
        }
    }
}

/// A join that would take the heap past its limit is refused, and one that just fits is
/// made.
#[test]
fn a_join_goes_up_to_the_limit() {
    for n in [8, 2000, 4000] {
        let part = text(n, 0);
        let room = {
            let mut heap = Heap::default();
            let cell = heap.string(part.as_bytes()).expect("room");
            joined(&mut heap, &[Value::cell(cell), Value::cell(cell)]).expect("room");
            heap.words_used()
        };
        for (limit, fits) in [(room, true), (room - 1, false)] {
            let mut heap = Heap::limited(limit);
            let cell = heap.string(part.as_bytes()).expect("room");
            let got = joined(&mut heap, &[Value::cell(cell), Value::cell(cell)]);
            assert_eq!(got.is_ok(), fits, "{n} {limit}");
            let want = (!fits).then_some(Stop::HeapFull);
            assert_eq!(got.err(), want);
            assert_eq!(heap.live(), 1 + usize::from(fits));
        }
    }
}

/// What is neither a string nor shows as one word is no part, wherever it is, and stops the
/// run with nothing made.
#[test]
fn nothing_else_is_a_part() {
    let mut freezing = Freezing::default();
    let bits = freezing.binary(b"abc", 24).expect("room");
    let mut heap = Heap::with_literals(freezing.finish());
    let long = Value::cell(heap.string(text(700, 0).as_bytes()).expect("room"));
    let short = Value::cell(heap.string(b"ab").expect("room"));
    let gone = heap.string(b"gone").expect("room");
    heap.release(gone).expect("a live cell");
    let tuple = heap.tuple(&[Value::NIL; 2]).expect("room");
    let owner = heap.owner(5, 0);
    let others = [
        Value::EMPTY_ARRAY,
        Value::func(FuncIdx(0)),
        Value::frozen(bits),
        Value::cell(gone),
        Value::cell(tuple),
        Value::cell(owner),
    ];
    let seven = Value::int(7).expect("small");
    for other in others {
        let before = (heap.live(), heap.made());
        for parts in [
            &[other][..],
            &[short, other],
            &[other, short],
            &[short, seven, other, long],
            &[long, other],
            &[long, short, seven, other],
            &[short, long, other, seven],
        ] {
            let stop = Stop::missing(Missing::Join(other.view()));
            assert_eq!(joined(&mut heap, parts).err(), Some(stop));
            assert_eq!((heap.live(), heap.made()), before);
        }
    }
    let missing = colour(9);
    assert!(joined(&mut heap, &[short, missing]).is_err());
    assert!(joined(&mut heap, &[long, missing]).is_err());
}

/// Parts that turn out to be other than their lengths were are not a string.
#[test]
fn a_cell_that_is_not_filled_is_refused() {
    let mut heap = Heap::default();
    let part = Value::cell(heap.string(&[b'x'; 20]).expect("room"));
    let seven = Value::int(7).expect("small");
    let cell = heap.write_string(30, |_| Some(())).expect("room");
    let mut fill = |at, parts: &[Value], texts: &[Shown<'_>]| {
        super::fill(&mut heap, cell, at, parts.iter().copied(), texts)
    };
    assert_eq!(fill(10, &[part], &[]), Some(30));
    assert_eq!(fill(0, &[part], &[]), Some(20));
    assert_eq!(fill(0, &[part, part], &[]), None);
    let digits = || Shown::Digits(Digits::of(7_i64.into()));
    let long = || Shown::Long("1".repeat(40));
    assert_eq!(fill(0, &[part, seven], &[digits()]), Some(21));
    assert_eq!(fill(0, &[seven, part], &[Shown::Name(b"Nil")]), Some(23));
    assert_eq!(fill(0, &[seven], &[Shown::Name(b"T")]), Some(1));
    assert_eq!(fill(29, &[seven], &[digits()]), Some(30));
    assert_eq!(fill(0, &[part, seven], &[]), None);
    for text in [digits(), Shown::Name(b"Nil"), long()] {
        assert_eq!(fill(32, &[seven], &[text]), None);
    }
    assert_eq!(fill(40, &[seven], &[digits()]), None);
    assert_eq!(fill(0, &[seven], &[long()]), None);
}

/// Small Ints at every number of digits are shown in a join as they are in a string of
/// their own.
#[test]
fn a_number_in_a_join_has_its_digits() {
    let mut heap = Heap::with_literals(Frozen::default());
    let mut n: i64 = 1;
    while n < 1 << 50 {
        for n in [n, -n, n - 1, 1 - n] {
            let v = Value::int(n).expect("small");
            let got = joined(&mut heap, &[v, v, v]).expect("room");
            assert_eq!(bytes(&heap, got), n.to_string().repeat(3).as_bytes());
        }
        n *= 10;
    }
}

/// `v` in a register that the running instruction takes.
fn given(v: Value) -> Given {
    let mut stack = vec![Value::NIL; WINDOW];
    stack[usize::from(FIRST.0)] = v;
    let win = window(&mut stack, 0).expect("a window");
    win.given(Taken(FIRST))
}

/// Parts of every kind go behind a string in a box as they are joined, whether it has room for
/// them or its box is made longer, and no cell is made.
#[test]
fn parts_go_behind_a_string_in_a_box() {
    let mut dice = Dice(0x46);
    let texts: Vec<String> = EDGES.iter().map(|n| text(*n, *n)).collect();
    let (mut heap, strings) = heap_of(&texts);
    let mut kinds: Vec<(Value, String)> = Vec::new();
    for (both, text) in strings.iter().zip(&texts) {
        kinds.extend(both.map(|v| (v, text.clone())));
    }
    let long = BigInt::from(7).pow(400);
    let wide = BigInt::from(-1_i64 << 60);
    for n in [&long, &wide] {
        let v = bigint::value(&mut heap, n.clone()).expect("room");
        kinds.push((v, n.to_string()));
    }
    let others = [
        (Value::NIL, "Nil"),
        (Value::bool(true), "True"),
        (Value::float(0.5), "0.5"),
        (Value::int(-12).expect("small"), "-12"),
        (colour(1), "Ultramarine"),
    ];
    kinds.extend(others.map(|(v, text)| (v, text.to_string())));
    let roots: Vec<Value> = kinds.iter().map(|(v, _)| *v).collect();
    let roots: Vec<Value> = roots
        .into_iter()
        .filter(|v| v.as_cell().is_some())
        .collect();
    for len in [2017, 2023, 2024, 2025, 4088, 4089, 9000] {
        let mut want = text(len, 3);
        let cell = heap.string(want.as_bytes()).expect("room");
        let v = Value::cell(cell);
        for _ in 0..60 {
            let parts: Vec<&(Value, String)> = (0..dice.roll(7))
                .map(|_| &kinds[dice.roll(kinds.len())])
                .collect();
            // What is behind its last word may be anything.
            heap.spoil(&[cell]);
            let (made, grown) = (heap.made(), heap.grown());
            let sole = text::sole_in_box(&heap, &given(v)).expect("alone in a box");
            let values = parts.iter().map(|(v, _)| *v);
            let put = put_behind(&mut heap, &types(), sole, values);
            assert_eq!(put, Ok(true));
            let was = want.len();
            want.extend(parts.iter().map(|(_, text)| text.as_str()));
            assert!(heap.string_is(cell, want.as_bytes()), "{len} {parts:?}");
            let longer = usize::from(want.len() > was);
            assert_eq!((heap.made(), heap.grown()), (made, grown + longer));
            assert!(text::audit(&heap, cell));
        }
        assert_eq!(heap.audit(roots.iter().copied().chain([v])), Ok(()));
        heap.release(cell).expect("live");
    }
}

/// A part that is none is refused, and one that there is no room for goes nowhere. What was to
/// have them is as it was.
#[test]
fn parts_that_cannot_go_behind_a_string_leave_it_as_it_was() {
    let texts = [text(3000, 0), text(40, 1)];
    let (mut heap, strings) = heap_of(&texts);
    let first = strings[0][0];
    let part = strings[1][1];
    let cell = first.as_cell().expect("a cell");
    let tuple = heap.make(Kind::Tuple, &[Value::NIL.bits(); 2]);
    let tuple = Value::cell(tuple.expect("room"));
    let before = heap.data(cell).to_vec();
    let put = |heap: &mut Heap, parts: &[Value]| {
        let sole = text::sole_in_box(heap, &given(first)).expect("alone in a box");
        let put = put_behind(heap, &types(), sole, parts.iter().copied());
        assert_eq!(heap.data(cell), before);
        assert_eq!(heap.grown(), 0);
        put
    };
    for parts in [&[tuple][..], &[part, tuple], &[tuple, part]] {
        let stop = Stop::missing(Missing::Join(tuple.view()));
        assert_eq!(put(&mut heap, parts), Err(stop));
    }
    heap.limit_to(0);
    assert_eq!(put(&mut heap, &[part, part]), Ok(false));
    assert_eq!(put(&mut heap, &[]), Ok(true));
    heap.limit_to(usize::MAX);
    // One in the arena takes none.
    let short = heap.string(b"short").expect("room");
    let sole = text::sole(&heap, &given(Value::cell(short))).expect("alone");
    let put = put_behind(&mut heap, &types(), sole, [part].into_iter());
    assert_eq!(put, Ok(false));
    assert!(heap.string_is(short, b"short"));
}
