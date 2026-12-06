//! Long arrays against a list, with the tree they are checked at each step.

use super::*;
use std::collections::VecDeque;

/// Numbers that look random.
struct Dice(u64);

impl Dice {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) as usize % n.max(1)
    }
}

/// Which numbers are strings that say them, and which are cells that hold such a string.
#[derive(Debug, Clone, Copy)]
enum Cells {
    None,
    Some,
    All,
}

impl Cells {
    fn value(self, heap: &mut Heap, n: i64) -> Value {
        match self {
            Cells::Some if n.rem_euclid(5) > 2 => small(n),
            Cells::Some if n.rem_euclid(5) > 0 => string(heap, &n.to_string()),
            Cells::None => small(n),
            Cells::Some | Cells::All => holder(heap, &n.to_string()),
        }
    }

    fn values(self, heap: &mut Heap, all: &[i64]) -> Vec<Value> {
        all.iter().map(|n| self.value(heap, *n)).collect()
    }
}

/// The number that [`Cells::value`] was given.
fn number(heap: &Heap, v: Value) -> i64 {
    int(v).unwrap_or_else(|| text(heap, v).parse().expect("a number"))
}

/// The array holds what the list does, its tree is whole, and what it reads at some indexes
/// is there.
fn same(heap: &Heap, a: Value, want: &VecDeque<i64>, dice: &mut Dice, what: &str) {
    check(heap, a);
    let got = elements(heap, a).into_iter().map(|v| number(heap, v));
    assert!(got.eq(want.iter().copied()), "{what}");
    for _ in 0..3 {
        let i = dice.below(want.len() + 2);
        let got = get(heap, a, i).map(|v| number(heap, v));
        assert_eq!(got, want.get(i).copied(), "{what}");
    }
}

/// An array that is pushed to, added to, cut, joined and written at random, about some length
/// that changes, does what a list does, whether or not something else holds it at the time.
/// What held it is as it was.
#[test]
fn a_long_array_does_what_a_list_does() {
    for seed in 1..=9u64 {
        let cells = [Cells::None, Cells::Some, Cells::All][seed as usize % 3];
        let mut heap = Heap::default();
        let mut dice = Dice(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut a = Value::EMPTY_ARRAY;
        let mut want = VecDeque::new();
        let mut kept: Vec<(Value, VecDeque<i64>)> = Vec::new();
        let mut n = 0i64;
        for step in 0..1500 {
            let aim = [70, 1000, 1100, 2100, 40, 3000][step / 250 % 6];
            let grow = dice.below(aim * 2) > want.len();
            let end = [End::Front, End::Back][dice.below(2)];
            let size = [1, 2, 31, 32, 33, 64, 100, 300][dice.below(8)];
            let size = 1 + dice.below(size);
            let new: Vec<i64> = (n..).take(size).collect();
            n += size as i64;
            if dice.below(9) == 0 {
                heap.own(a).expect("live");
                kept.push((a, want.clone()));
            }
            let put = |want: &mut VecDeque<i64>| match end {
                End::Back => want.extend(&new),
                End::Front => new.iter().rev().for_each(|x| want.push_front(*x)),
            };
            match dice.below(5) {
                0 if grow => {
                    let items = cells.values(&mut heap, &new);
                    a = extend(&mut heap, a, &items, end).expect("room");
                    put(&mut want);
                }
                1 if grow => {
                    // With a new array, or with one that was kept.
                    let old = kept.get(dice.below(6)).filter(|(_, old)| old.len() < 1500);
                    let (b, more) = match old {
                        Some((b, old)) => (heap.own(*b).expect("live"), old.clone()),
                        None => {
                            let items = cells.values(&mut heap, &new);
                            let b = from_values(&mut heap, &items).expect("room");
                            (b, new.iter().copied().collect())
                        }
                    };
                    let (l, r) = if end == End::Front { (b, a) } else { (a, b) };
                    a = concat(&mut heap, l, r).expect("room");
                    match end {
                        End::Back => want.extend(more),
                        End::Front => more.into_iter().rev().for_each(|x| want.push_front(x)),
                    }
                }
                2 if grow => {
                    for x in &new {
                        let item = cells.value(&mut heap, *x);
                        a = push(&mut heap, a, item, end).expect("room");
                        match end {
                            End::Back => want.push_back(*x),
                            End::Front => want.push_front(*x),
                        }
                    }
                }
                0 | 1 if !want.is_empty() => {
                    let (from, to) = match dice.below(3) {
                        0 => (size.min(want.len()), want.len()),
                        1 => (0, want.len().saturating_sub(size)),
                        _ => {
                            let from = size.min(want.len());
                            (from, want.len().saturating_sub(size).max(from))
                        }
                    };
                    a = slice(&mut heap, a, from, to).expect("room");
                    want.truncate(to);
                    want.drain(..from);
                }
                2 if !want.is_empty() => {
                    let by = size.min(want.len());
                    a = skip(&mut heap, a, by).expect("room");
                    want.drain(..by);
                }
                3 => {
                    for _ in 0..size {
                        let taken = dice.below(4) > 0;
                        let found = uncons(&mut heap, a, true, taken).expect("room");
                        let Some((first, left)) = found else { break };
                        let got = Some(number(&heap, first));
                        assert_eq!(got, want.pop_front(), "{seed} {step}");
                        release(&mut heap, first).expect("live");
                        if !taken {
                            release(&mut heap, a).expect("live");
                        }
                        a = left;
                    }
                }
                _ => {
                    for x in &new {
                        let i = dice.below(want.len() + 1);
                        let item = cells.value(&mut heap, *x);
                        a = set(&mut heap, a, i, item).expect("room");
                        if let Some(slot) = want.get_mut(i) {
                            *slot = *x;
                        }
                    }
                }
            }
            same(&heap, a, &want, &mut dice, &format!("{seed} {step}"));
            if kept.len() > 3 {
                let (k, items) = kept.swap_remove(dice.below(4));
                same(&heap, k, &items, &mut dice, &format!("{seed} {step} kept"));
                release(&mut heap, k).expect("live");
            }
            if step % 50 == 0 {
                let held = kept.iter().map(|(v, _)| *v).chain([a]);
                assert_eq!(heap.audit(held), Ok(()), "{seed} {step}");
            }
        }
        for (k, items) in kept {
            same(&heap, k, &items, &mut dice, "kept to the end");
            release(&mut heap, k).expect("live");
        }
        release(&mut heap, a).expect("live");
        assert_eq!(heap.live(), 0, "{seed}");
    }
}

/// A queue's leaves go round in its tree, so however many have gone through it, it is as tall
/// as its length asks for and no more cells are live than one that was made at once has.
#[test]
fn a_queue_goes_round_in_its_tree() {
    for len in [40usize, 64, 100, 1000, 1023, 1024, 1090, 1100, 1200, 2100] {
        for (put, by) in [
            (End::Back, 1),
            (End::Back, 33),
            (End::Back, 100),
            (End::Front, 1),
        ] {
            for held in [false, true] {
                let mut heap = Heap::default();
                let mut want: VecDeque<i64> = (0..len as i64).collect();
                let items: Vec<Value> = want.iter().copied().map(small).collect();
                let mut a = from_values(&mut heap, &items).expect("room");
                let live = heap.live();
                let mut next = len as i64;
                let turns = 3 * 1024 / by;
                for turn in 0..turns {
                    let before = a;
                    if held {
                        heap.own(before).expect("live");
                    }
                    let new: Vec<i64> = (next..).take(by).collect();
                    next += by as i64;
                    let items: Vec<Value> = new.iter().copied().map(small).collect();
                    a = extend(&mut heap, a, &items, put).expect("room");
                    a = match put {
                        End::Back => {
                            want.extend(new);
                            want.drain(..by);
                            skip(&mut heap, a, by).expect("room")
                        }
                        End::Front => {
                            new.into_iter().rev().for_each(|x| want.push_front(x));
                            want.truncate(len);
                            slice(&mut heap, a, 0, len).expect("room")
                        }
                    };
                    if held {
                        release(&mut heap, before).expect("live");
                    }
                    if turn % 37 == 0 {
                        check(&heap, a);
                        assert!(ints(&heap, a).iter().eq(&want), "{len} {by} {turn}");
                    }
                }
                check(&heap, a);
                // The head and the tail are each part full, and the leaves' run may be over
                // one branch more.
                assert!(heap.live() <= live + 3, "{len} {by}: {}", heap.live());
                release(&mut heap, a).expect("live");
                assert_eq!(heap.live(), 0, "{len} {by} {held}");
            }
        }
    }
}

/// A piece of a very long array is as tall as its own length asks for, wherever it is from,
/// and what it is of is as it was.
#[test]
fn a_piece_of_a_long_array_is_no_taller_than_it_needs() {
    let mut heap = Heap::default();
    let n = 70_000usize;
    let items: Vec<Value> = (0..n as i64).map(small).collect();
    let mut whole = from_values(&mut heap, &items).expect("room");
    // The second time its first leaf is in the last place but two.
    for start in [0, -100i64] {
        for at in (start + 1..0).rev() {
            whole = push(&mut heap, whole, small(at), End::Front).expect("room");
        }
        let first = ints(&heap, whole)[0];
        for len in [
            33usize, 100, 1000, 1024, 1025, 1056, 1057, 1100, 2000, 33_000,
        ] {
            for from in [
                0, 1, 31, 32, 33, 1000, 1023, 1024, 32_700, 32_768, 32_769, 36_000,
            ] {
                let piece = cut(&mut heap, whole, from, from + len).expect("room");
                check(&heap, piece);
                let got = ints(&heap, piece);
                let from = first + from as i64;
                assert!(got.into_iter().eq(from..from + len as i64), "{len} {from}");
                // It can be changed at both ends.
                let more: Vec<Value> = (0..40).map(small).collect();
                let longer = extend(&mut heap, piece, &more, End::Front).expect("room");
                let longer = extend(&mut heap, longer, &more, End::Back).expect("room");
                check(&heap, longer);
                let want = (0..40).chain(from..from + len as i64).chain(0..40);
                assert!(ints(&heap, longer).into_iter().eq(want), "{len} {from}");
                release(&mut heap, longer).expect("live");
            }
        }
        check(&heap, whole);
        assert!(ints(&heap, whole).into_iter().eq(first..n as i64));
    }
    release(&mut heap, whole).expect("live");
    assert_eq!(heap.live(), 0);
}

/// An array of any number of leaves that start at any place becomes a level taller, and one
/// less tall again, with every leaf where it was.
#[test]
fn a_tree_that_goes_round_becomes_taller_and_less_tall() {
    let items: Vec<Value> = (0..1024).map(small).collect();
    for turned in (0..32).step_by(3) {
        for end in [End::Front, End::Back] {
            for held in [false, true] {
                let mut heap = Heap::default();
                // As many leaves as one branch has, the first of which is in place `turned`.
                let mut a = from_values(&mut heap, &items).expect("room");
                let round: Vec<Value> = (0..turned * 32).map(small).collect();
                a = extend(&mut heap, a, &round, End::Back).expect("room");
                a = skip(&mut heap, a, round.len()).expect("room");
                let mut want: VecDeque<i64> = (round.len() as i64..1024).collect();
                want.extend(0..round.len() as i64);
                let mut kept = Vec::new();
                for x in 0..200 {
                    if held {
                        heap.own(a).expect("live");
                        kept.push((a, want.clone()));
                    }
                    a = push(&mut heap, a, small(-x), end).expect("room");
                    match end {
                        End::Back => want.push_back(-x),
                        End::Front => want.push_front(-x),
                    }
                    check(&heap, a);
                }
                assert!(ints(&heap, a).iter().eq(&want), "{turned} {end:?} {held}");
                for (from, to) in [(100, 1224), (0, 1000), (30, 900), (1, 870), (800, 869)] {
                    a = slice(&mut heap, a, from, to).expect("room");
                    want.truncate(to);
                    want.drain(..from);
                    check(&heap, a);
                    assert!(ints(&heap, a).iter().eq(&want), "{turned} {end:?} {held}");
                }
                for (k, want) in kept {
                    check(&heap, k);
                    assert!(ints(&heap, k).iter().eq(&want), "{turned} {end:?}");
                    release(&mut heap, k).expect("live");
                }
                release(&mut heap, a).expect("live");
                assert_eq!(heap.live(), 0, "{turned} {end:?} {held}");
            }
        }
    }
}

/// A join moves the shorter array onto the longer one in steps, each of which moves a bounded
/// number of elements and leaves two arrays that are the join together. An array that
/// something else holds is as it was.
#[test]
fn a_join_is_made_in_steps() {
    let sizes = [1usize, 33, 100, 2047, 2048, 2049, 4096, 5000, 9001];
    for &x in &sizes {
        for &y in &sizes {
            for (front, held) in [(0, false), (0, true), (5, true)] {
                let mut heap = Heap::default();
                let a = long(&mut heap, 0, x, front);
                let b = long(&mut heap, x as i64, y, front);
                if held {
                    heap.own(a).expect("live");
                    heap.own(b).expect("live");
                }
                let (mut l, mut r) = (stored(&heap, a), stored(&heap, b));
                let mut steps = 1;
                let all = loop {
                    match join(&mut heap, l, r).expect("room") {
                        Joined::All(all) => break all,
                        Joined::Some(one, other) => {
                            check(&heap, one);
                            check(&heap, other);
                            assert_eq!(len(&heap, one) + len(&heap, other), x + y);
                            let held = [a, b].into_iter().filter(|_| held);
                            let now = held.chain([one, other]);
                            assert_eq!(heap.audit(now), Ok(()), "{x} {y}");
                            (l, r) = (stored(&heap, one), stored(&heap, other));
                            steps += 1;
                        }
                    }
                };
                // 64 leaves, and what else is in the last of them.
                let most = x.min(y).div_ceil(2048) + 1;
                let least = x.min(y).div_ceil(2048 + 32);
                assert!((least..=most).contains(&steps), "{x} {y} {steps}");
                check(&heap, all);
                let want: Vec<i64> = (0..(x + y) as i64).collect();
                assert_eq!(ints(&heap, all), want, "{x} {y}");
                release(&mut heap, all).expect("live");
                if held {
                    for (v, from, n) in [(a, 0, x), (b, x, y)] {
                        check(&heap, v);
                        assert_eq!(ints(&heap, v), want[from..from + n]);
                        release(&mut heap, v).expect("live");
                    }
                }
                assert_eq!(heap.live(), 0, "{x} {y} {held}");
            }
        }
    }
}

/// The `n` numbers from `first` on, with `front` of them pushed at the front.
fn long(heap: &mut Heap, first: i64, n: usize, front: usize) -> Value {
    let all: Vec<Value> = (first..first + n as i64).map(small).collect();
    let (before, rest) = all.split_at(front.min(n - 1));
    let mut a = from_values(heap, rest).expect("room");
    for x in before.iter().rev() {
        a = push(heap, a, *x, End::Front).expect("room");
    }
    a
}

/// A join of long arrays whose leaves line up shares them, and makes one node for each 32.
#[test]
fn a_join_shares_the_leaves_that_line_up() {
    for (x, y) in [(4096usize, 3200usize), (3200, 4096), (1024, 1024)] {
        let mut heap = Heap::default();
        let a = long(&mut heap, 0, x, 0);
        let b = long(&mut heap, x as i64, y, 0);
        let made = heap.made();
        let all = joined(&mut heap, a, b).expect("room");
        let made = heap.made() - made;
        check(&heap, all);
        assert!(made <= 2 * x.min(y) / 32 / 32 + 12, "{x} {y}: {made}");
        for v in [a, b, all] {
            release(&mut heap, v).expect("live");
        }
        assert_eq!(heap.live(), 0);
    }
}

/// An array joined to itself again and again is as long as that says, and its leaves that
/// line up are one leaf.
#[test]
fn an_array_is_joined_to_itself_over_and_over() {
    let mut heap = Heap::default();
    let mut a = long(&mut heap, 0, 32, 0);
    for _ in 0..12 {
        heap.own(a).expect("live");
        a = concat(&mut heap, a, a).expect("room");
        check(&heap, a);
    }
    assert_eq!(len(&heap, a), 32 << 12);
    let want = (0..32).cycle().take(32 << 12);
    assert!(ints(&heap, a).into_iter().eq(want));
    assert!(heap.live() < 4200, "{}", heap.live());
    release(&mut heap, a).expect("live");
    assert_eq!(heap.live(), 0);
}

/// How an array came to be, and whether another has its head too.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Form {
    Made,
    /// Its first is in its root.
    Front {
        twin: bool,
    },
    /// Its head has a number that it has lost.
    Behind {
        twin: bool,
    },
}

const FORMS: [Form; 5] = [
    Form::Made,
    Form::Front { twin: false },
    Form::Front { twin: true },
    Form::Behind { twin: false },
    Form::Behind { twin: true },
];

/// The array of `items`, whose references pass to it and the first of which is not plain, and the
/// other that has its head.
fn formed(heap: &mut Heap, items: &[Value], form: Form) -> (Value, Option<Value>) {
    let number = [small(-1)];
    let before: &[Value] = match form {
        Form::Made | Form::Front { .. } => &[],
        Form::Behind { .. } => &number,
    };
    let whole = from_values(heap, &[before, items].concat()).expect("room");
    if form == Form::Made {
        return (whole, None);
    }
    let found = uncons(heap, whole, false, false).expect("room");
    let left = found.expect("an element").1;
    let (array, other, kept) = match form {
        Form::Made => (whole, left, true),
        Form::Front { twin } => (whole, left, twin),
        Form::Behind { twin } => (left, whole, twin),
    };
    if !kept {
        release(heap, other).expect("live");
    }
    let r = root(heap, array);
    assert_eq!(
        r.start,
        if form == (Form::Front { twin: kept }) {
            FRONT
        } else {
            1
        }
    );
    assert_eq!(
        heap.unique(r.head.items.as_cell().expect("a head")),
        Ok(!kept)
    );
    (array, kept.then_some(other))
}

/// Words that are no place in an array: small Ints below 0 and past every end, and what is no
/// small Int.
fn no_places() -> Vec<Value> {
    let mut words: Vec<Value> = (1..70).map(|n| small(-n)).collect();
    words.extend([SMALL_INT_MIN, SMALL_INT_MAX, 1 << 40].map(small));
    words.extend([Value::NIL, Value::EMPTY_ARRAY, Value::bool(true)]);
    words.extend([0.0, -0.0, 1.0, -1.0, f64::MAX].map(Value::float));
    words
}

/// Every place of an array of `n` that is near an end, some others, some Ints that are past its end and
/// what is no place in any.
fn some_places(n: usize) -> Vec<Value> {
    let ends = (0..70).chain(n.saturating_sub(70)..n + 70);
    let mut places: Vec<usize> = ends.chain((0..n).step_by(37)).collect();
    places.sort_unstable();
    places.dedup();
    let places = places.into_iter().map(|i| small(i as i64));
    places.chain(no_places()).collect()
}

/// A read and a write in place are of the element that is there, in every form of a tree. An Int that is
/// no place is past the end. They may say nothing of one below 0, and do not of what is no Int or of what
/// is in the root. A write says nothing of what is shared either. What is no place in the array is none in
/// what it has lost.
#[test]
fn a_write_in_place_is_where_a_read_is() {
    let sizes = [33usize, 40, 64, 97, 1060, 5000].map(|n| FORMS.map(|form| (n, form)));
    for (n, form) in sizes.into_iter().flatten() {
        let mut heap = Heap::default();
        let mut items = vec![holder(&mut heap, "first")];
        items.extend((1..n as i64).map(small));
        let (array, twin) = formed(&mut heap, &items, form);
        let front = root(&heap, array).start == FRONT;
        for index in some_places(n) {
            let what = format!("{n} {form:?} {index:?}");
            let before = words(&heap, array);
            let place = int(index).and_then(|i| usize::try_from(i).ok());
            let place = place.filter(|i| *i < n);
            let in_root = front && place == Some(0);
            let wants = |near: &Near, shared: bool| match near {
                Near::Found(old) => {
                    !shared && !in_root && Some(old.bits()) == place.map(|i| before[i])
                }
                Near::Past => place.is_none() && int(index).is_some(),
                Near::Other => match place {
                    Some(_) => shared || in_root,
                    None => int(index).is_none_or(|i| i < 0),
                },
            };
            assert!(wants(&far(&heap, array, index), false), "{what}");
            let wrote = set_alone(&mut heap, array, index, small(-7));
            assert!(wants(&wrote, twin.is_some()), "{what}");
            let mut want = before.clone();
            if let (Near::Found(old), Some(i)) = (wrote, place) {
                release(&mut heap, old).expect("live");
                want[i] = small(-7).bits();
            }
            assert_eq!(words(&heap, array), want, "{what}");
        }
        check(&heap, array);
        for v in [Some(array), twin].into_iter().flatten() {
            release(&mut heap, v).expect("live");
        }
        assert_eq!(heap.live(), 0);
    }
}

/// Two elements change places in place, and one with itself, where both can be written so. Where the array
/// does not have one of them, it says so, unless something else holds it.
#[test]
fn two_elements_change_places_in_place() {
    for n in [33usize, 64, 97, 1060, 5000] {
        for form in FORMS {
            let mut heap = Heap::default();
            let mut items = vec![holder(&mut heap, "first")];
            items.extend((1..n as i64).map(small));
            let (array, twin) = formed(&mut heap, &items, form);
            let start = root(&heap, array).start;
            let some = [0, 1, 31, 32, 40, n / 2, n - 1, n, n + 9].map(|i| small(i as i64));
            let some: Vec<Value> = some
                .into_iter()
                .chain(no_places().into_iter().step_by(7))
                .collect();
            for (i, j) in some.iter().flat_map(|i| some.iter().map(move |j| (*i, *j))) {
                let mut want = words(&heap, array);
                let place = |v| {
                    int(v)
                        .and_then(|i| usize::try_from(i).ok())
                        .filter(|i| *i < n)
                };
                let far = |i| twin.is_some() || (start == FRONT && i == 0);
                let has = place(i).zip(place(j));
                let both = has.filter(|(i, j)| !far(*i) && !far(*j));
                let [at, to] = [i, j].map(|v| to_usize(v.past_zero()));
                let did = match swap_alone(&mut heap, array, at, to) {
                    Tried::Done => both.is_some(),
                    Tried::Past => has.is_none(),
                    // What is no place in any array is told from others by where it starts.
                    Tried::Other => {
                        both.is_none() && (has.is_some() || twin.is_some() || start != 0)
                    }
                };
                assert!(did, "{n} {form:?} {i:?} {j:?}");
                if let Some((i, j)) = both {
                    want.swap(i, j);
                }
                assert_eq!(words(&heap, array), want, "{n} {form:?} {i:?} {j:?}");
            }
            check(&heap, array);
            for v in [Some(array), twin].into_iter().flatten() {
                release(&mut heap, v).expect("live");
            }
            assert_eq!(heap.live(), 0);
        }
    }
}

/// The same of a short array, which says of an Int that it is past the end.
#[test]
fn a_write_in_place_to_a_short_array_is_where_a_read_is() {
    for n in [1usize, 3, 4, 5, 8, 9, 16, 17, 31, 32] {
        for turned in [false, true] {
            let mut heap = Heap::default();
            let mut array = Value::EMPTY_ARRAY;
            let end = if turned { End::Front } else { End::Back };
            for i in 0..n as i64 {
                array = push(&mut heap, array, small(i), end).expect("room");
            }
            let words = (0..80).map(small).chain(no_places());
            for index in words {
                let mut want = ints(&heap, array);
                let place = int(index).and_then(|i| usize::try_from(i).ok());
                match set_alone(&mut heap, array, index, small(-7)) {
                    Near::Found(old) => {
                        let i = place.expect("a place");
                        assert_eq!(int(old), Some(want[i]));
                        want[i] = -7;
                    }
                    Near::Past => assert!(int(index).is_some() && place.is_none_or(|i| i >= n)),
                    Near::Other => assert_eq!(int(index), None),
                }
                assert_eq!(ints(&heap, array), want, "{n} {index:?}");
            }
            heap.own(array).expect("live");
            let found = set_alone(&mut heap, array, small(0), small(-8));
            assert!(matches!(found, Near::Other));
            release(&mut heap, array).expect("live");
            release(&mut heap, array).expect("live");
            assert_eq!(heap.live(), 0);
        }
    }
}

/// A first element that is taken in place is the array's first, and leaves the others. Another array
/// that has its parts is as it was.
#[test]
fn a_step_in_place_takes_the_first_element() {
    let sizes = [1usize, 2, 5, 32, 33, 40, 64, 97, 1060].map(|n| FORMS.map(|form| (n, form)));
    let mut taken = 0;
    for (n, form) in sizes.into_iter().flatten() {
        for cells in [Cells::None, Cells::Some, Cells::All] {
            let mut heap = Heap::default();
            if n < 33 && form != Form::Made {
                continue;
            }
            let mut items = vec![holder(&mut heap, "-1")];
            items.extend((1..n as i64).map(|i| match i % 3 == 0 {
                true => small(i),
                false => cells.value(&mut heap, i),
            }));
            let (array, twin) = formed(&mut heap, &items, form);
            let cell = array.as_cell().expect("a cell");
            let whole: Vec<u64> = twin.iter().flat_map(|t| words(&heap, *t)).collect();
            let mut left = words(&heap, array);
            let mut held: Vec<Value> = twin.into_iter().collect();
            let made = heap.made();
            let mut only = false;
            while let Some((first, last)) = stepped(&mut heap, cell) {
                taken += 1;
                assert_eq!(first.bits(), left.remove(0), "{n} {form:?}");
                held.push(first);
                only = last;
                assert_eq!(only, left.is_empty());
                if only {
                    break;
                }
                assert_eq!(words(&heap, array), left, "{n} {form:?}");
                check(&heap, array);
            }
            assert_eq!(heap.made(), made);
            let twins: Vec<u64> = twin.iter().flat_map(|t| words(&heap, *t)).collect();
            assert_eq!(twins, whole, "{n} {form:?}");
            if !only {
                held.push(array);
            }
            assert_eq!(heap.audit(held.iter().copied()), Ok(()), "{n} {form:?}");
            for v in held {
                release(&mut heap, v).expect("live");
            }
            assert_eq!(heap.live(), 0);
        }
    }
    assert!(taken > 400, "{taken}");
}

fn words(heap: &Heap, array: Value) -> Vec<u64> {
    elements(heap, array).iter().map(|v| v.bits()).collect()
}

/// What something else holds too.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Also {
    Nothing,
    Root,
    /// The top of the tree.
    Top,
    Edge,
}

const ALSO: [Also; 4] = [Also::Nothing, Also::Root, Also::Top, Also::Edge];

impl Also {
    fn part(self, array: Value, r: &Root, edge: Edge) -> Option<Value> {
        let part = match self {
            Also::Nothing => return None,
            Also::Root => array,
            Also::Top => r.tree,
            Also::Edge => edge.items,
        };
        part.as_cell().map(|_| part)
    }
}

/// An array of `n` with `front` of them in its head, all of them numbers but the first.
fn with_head(heap: &mut Heap, n: usize, front: usize) -> Value {
    let mut array = Value::EMPTY_ARRAY;
    for i in front..n {
        array = push(heap, array, small(i as i64), End::Back).expect("room");
    }
    for i in (1..front).rev() {
        array = push(heap, array, small(i as i64), End::Front).expect("room");
    }
    let first = holder(heap, "0");
    push(heap, array, first, End::Front).expect("room")
}

/// Leave the space of a freed cell of 32 slots.
fn free_one(heap: &mut Heap) {
    let spare = from_values(heap, &[small(0); B]).expect("room");
    release(heap, spare).expect("live");
}

/// A push where the edge of a tree is full hangs that on, with one branch changed, when nothing else
/// holds that or what is above it, and there is a place for it and a freed cell. Otherwise nothing
/// changes.
#[test]
fn a_full_edge_is_hung_on_in_place() {
    let mut hung = 0;
    for end in [End::Front, End::Back] {
        for leaves in [0usize, 1, 2, 5, 31, 32, 33, 40, 1023, 1024, 1030] {
            for (also, freed) in ALSO.into_iter().flat_map(|a| [(a, true), (a, false)]) {
                let what = format!("{end:?} {leaves} {also:?} {freed}");
                let mut heap = Heap::default();
                // The head and the tail are full, and what is between them are leaves.
                let items: Vec<Value> = (0..(leaves + 2) * B).map(|i| small(i as i64)).collect();
                let array = from_values(&mut heap, &items).expect("room");
                let cell = array.as_cell().expect("a tree");
                let mut r = root(&heap, array);
                assert_eq!((r.head.len, r.tail.len, r.tree_len), (B, B, leaves * B));
                let edge = *r.edge(end);
                let mut roots = vec![array];
                roots.extend(also.part(array, &r, edge));
                for part in roots.iter().skip(1) {
                    heap.own(*part).expect("live");
                }
                let x = holder(&mut heap, "x");
                if freed {
                    free_one(&mut heap);
                }
                let was = words(&heap, array);
                let (made, carved) = (heap.made(), heap.words_carved());
                let held = match also {
                    Also::Nothing | Also::Edge => false,
                    Also::Root => true,
                    Also::Top => r.shift > 0,
                };
                // Where it goes there is a branch when another leaf is under that.
                let all = room(r.shift);
                let at = match end {
                    End::Front => (r.first + all - B) % all,
                    End::Back => (r.first + r.tree_len) % all,
                };
                let mut there = (0..leaves).map(|i| (r.first + i * B) % all);
                let branch = r.shift == 0 || there.any(|p| p / (B * B) == at / (B * B));
                let want = freed && !held && branch && r.tree_len < all;
                let did = push_past_edge(&mut heap, cell, x, end);
                assert_eq!(did, want, "{what}");
                let made = heap.made() - made;
                let mut now = was.clone();
                if did {
                    hung += 1;
                    assert_eq!(made, 1, "{what}: the edge");
                    match end {
                        End::Front => now.insert(0, x.bits()),
                        End::Back => now.push(x.bits()),
                    }
                } else {
                    roots.push(x);
                    assert_eq!(made, 0, "{what}");
                }
                assert_eq!(heap.words_carved(), carved, "{what}");
                assert_eq!(words(&heap, array), now, "{what}");
                check(&heap, array);
                assert_eq!(heap.audit(roots.iter().copied()), Ok(()), "{what}");
                for v in roots {
                    release(&mut heap, v).expect("live");
                }
                assert_eq!(heap.live(), 0);
            }
        }
    }
    assert!(hung > 20, "{hung}");
}

/// A step that takes the last element of a tree's head leaves it with none, when nothing else holds that.
/// The next one takes the first of the first leaf, which is then the head, with one branch changed, when
/// nothing else holds that or what is above it, and the tree stays as it is otherwise. If not nothing
/// changes.
#[test]
fn the_first_leaf_becomes_the_head_in_place() {
    let (mut heads, mut leafs) = (0, 0);
    for leaves in [0usize, 1, 2, 3, 31, 32, 33, 34, 64, 1025, 1030] {
        for (tail, also) in [0usize, 1, 32]
            .into_iter()
            .flat_map(|t| ALSO.map(|a| (t, a)))
        {
            for in_leaf in [false, true] {
                let what = format!("{leaves} {tail} {also:?} {in_leaf}");
                let mut heap = Heap::default();
                let mut array = with_head(&mut heap, 1 + leaves * B + tail, 1);
                let is_tree = |heap: &Heap, v| matches!(stored(heap, v), Stored::Tree(_));
                if in_leaf {
                    let left = uncons(&mut heap, array, false, true).expect("room");
                    array = left.expect("an element").1;
                }
                if !is_tree(&heap, array) {
                    release(&mut heap, array).expect("live");
                    continue;
                }
                let cell = array.as_cell().expect("a tree");
                let r = root(&heap, array);
                let mut roots = vec![array];
                roots.extend(also.part(array, &r, r.head));
                for part in roots.iter().skip(1) {
                    heap.own(*part).expect("live");
                }
                let was = words(&heap, array);
                let made = heap.made();
                let found = next_past_edge(&mut heap, cell);
                let want = match r.head.len {
                    0 => {
                        // Where the tree is one leaf that something else holds, a number stays there.
                        let held = roots.len() > 1 && !(also == Also::Top && r.shift == 0);
                        let stays = r.shift == 0 || r.tree_len - B > room(r.shift - BITS);
                        let more = r.tree_len > B || r.tail.len > 0;
                        let last = r.shift > 0 && place_of(r.first) == B - 1;
                        !held && stays && more && !last
                    }
                    // Its one element is a cell, so a head that something else holds keeps it.
                    1 => {
                        r.tree_len > 0 && also.part(array, &r, r.head).is_none()
                            || r.tree_len > 0 && also == Also::Top
                    }
                    _ => false,
                };
                assert_eq!(found.is_some(), want, "{what}");
                assert_eq!(heap.made(), made, "{what}");
                let mut now = was;
                if let Some(first) = found {
                    assert_eq!(first.bits(), now.remove(0), "{what}");
                    roots.push(first);
                    let head = root(&heap, array).head.len;
                    match r.head.len {
                        0 => {
                            leafs += 1;
                            assert!(head >= B - 1, "{what}");
                        }
                        _ => {
                            heads += 1;
                            assert_eq!(head, 0, "{what}");
                        }
                    }
                }
                assert_eq!(words(&heap, array), now, "{what}");
                check(&heap, array);
                assert_eq!(heap.audit(roots.iter().copied()), Ok(()), "{what}");
                for v in roots {
                    release(&mut heap, v).expect("live");
                }
                assert_eq!(heap.live(), 0);
            }
        }
    }
    assert!(heads > 5 && leafs > 5, "{heads} {leafs}");
}

/// The same where another array has the head, which is how an array that is held is walked. A number
/// stays there, and the head loses a holder. What has been lost is given up, also where the other array
/// goes first.
#[test]
fn the_first_leaf_becomes_the_head_of_an_array_that_is_walked() {
    for (n, ends) in [70usize, 200, 1100]
        .into_iter()
        .flat_map(|n| [(n, n), (n, 5), (n, 40)])
    {
        for texts in [false, true] {
            let what = format!("{n} {ends} {texts}");
            let mut heap = Heap::default();
            let item = |heap: &mut Heap, i| match texts && i % 4 < 2 {
                true => string(heap, &format!("text {i}")),
                false => small(i),
            };
            let items: Vec<Value> = (0..n as i64).map(|i| item(&mut heap, i)).collect();
            let whole = from_values(&mut heap, &items).expect("room");
            let was = words(&heap, whole);
            let found = uncons(&mut heap, whole, true, false).expect("room");
            let (first, mut left) = found.expect("an element");
            let mut held = vec![whole, first];
            let (mut at, mut past) = (1, 0);
            while let Some(cell) = left.as_cell() {
                if at == ends {
                    release(&mut heap, held.remove(0)).expect("live");
                }
                let (first, rest) = match next(&mut heap, cell) {
                    Some(first) => (first, left),
                    None => match next_past_edge(&mut heap, cell) {
                        Some(first) => {
                            past += 1;
                            (first, left)
                        }
                        None => uncons(&mut heap, left, true, true)
                            .expect("room")
                            .expect("an element"),
                    },
                };
                assert_eq!(first.bits(), was[at], "{what} {at}");
                held.push(first);
                (left, at) = (rest, at + 1);
                check(&heap, left);
                assert_eq!(words(&heap, left), was[at..], "{what} {at}");
                let roots = held.iter().copied().chain([left]);
                assert_eq!(heap.audit(roots), Ok(()), "{what} {at}");
            }
            assert_eq!(at, n, "{what}");
            assert!(n < 200 || past > 0, "{what}");
            for v in held {
                release(&mut heap, v).expect("live");
            }
            assert_eq!(heap.live(), 0, "{what}");
        }
    }
}

/// A root that counts one more than its tail has finds nothing there, and writes nothing.
#[test]
fn what_a_root_counts_and_is_not_there_is_not_found() {
    let mut heap = Heap::default();
    let mut array = Value::EMPTY_ARRAY;
    for i in 0..40 {
        array = push(&mut heap, array, small(i), End::Back).expect("room");
    }
    let cell = array.as_cell().expect("a tree");
    heap.data_mut(cell)[LENS] += IN_TAIL;
    let at = small(40);
    assert!(matches!(far(&heap, array, at), Near::Other));
    let swapped = swap_alone(&mut heap, array, 0, 40);
    assert!(matches!(swapped, Tried::Other));
    let wrote = set_alone(&mut heap, array, at, small(-1));
    assert!(matches!(wrote, Near::Past));
}

/// The first Int of a range is taken in place when it is a small one and not the last, and nothing
/// else holds the range.
#[test]
fn a_step_of_a_range_is_taken_in_place() {
    let (low, high) = (SMALL_INT_MIN, SMALL_INT_MAX);
    for (start, end, steps) in [
        (0i64, 1i64, 0usize),
        (0, 2, 1),
        (-3, 4, 6),
        (high - 2, high + 3, 3),
        (low - 2, low + 3, 0),
        (high, i64::MAX, 1),
        (i64::MAX - 1, i64::MAX, 0),
        (i64::MIN, i64::MAX, 0),
    ] {
        let mut heap = Heap::default();
        let array = range(&mut heap, start, end).expect("room");
        let cell = array.as_cell().expect("a range");
        heap.own(array).expect("live");
        assert!(stepped(&mut heap, cell).is_none());
        release(&mut heap, array).expect("live");
        for step in 0..steps {
            let (first, only) = stepped(&mut heap, cell).expect("a first");
            assert_eq!(int(first), Some(start + step as i64), "{start} {end}");
            assert!(!only);
            let left = range_at(&heap, cell);
            assert_eq!(left, Some((start + step as i64 + 1, end)));
        }
        assert!(stepped(&mut heap, cell).is_none(), "{start} {end}");
        assert_eq!(range_at(&heap, cell), Some((start + steps as i64, end)));
    }
}

/// With no room for what it makes, everything that changes a tree gives up what it was handed,
/// at whichever step that is, and what something else holds is as it was.
#[test]
fn a_tree_that_has_no_room_gives_up_what_it_was_handed() {
    let (mut full, mut done) = (0, 0);
    let sizes = [33usize, 64, 97, 1060, 5000].map(|n| FORMS.map(|form| (n, form)));
    for (n, form) in sizes.into_iter().flatten() {
        if n > 1060 && form != Form::Made {
            continue;
        }
        for held in [false, true] {
            for way in 0..13 {
                for more in (0..40).map(|i| i * i * 13) {
                    let mut heap = Heap::default();
                    let strings = |heap: &mut Heap, n: usize| -> Vec<Value> {
                        let one = |i| match i % 2 {
                            0 => holder(heap, &format!("s{i}")),
                            _ => string(heap, &format!("s{i}")),
                        };
                        (0..n).map(one).collect()
                    };
                    let items = strings(&mut heap, n);
                    let (a, other) = formed(&mut heap, &items, form);
                    let items = strings(&mut heap, n - 1);
                    let b = from_values(&mut heap, &items).expect("room");
                    let x = string(&mut heap, "x");
                    let given = strings(&mut heap, 70);
                    if held {
                        heap.own(a).expect("live");
                    }
                    heap.limit_to(heap.words_used() + more);
                    let made = match way {
                        0 => push(&mut heap, a, x, End::Back),
                        1 => push(&mut heap, a, x, End::Front),
                        2 => extend(&mut heap, a, &given, End::Back),
                        3 => extend(&mut heap, a, &given, End::Front),
                        4 => set(&mut heap, a, n / 2, x),
                        5 => skip(&mut heap, a, 1),
                        6 => slice(&mut heap, a, 1, n - 1),
                        7 => slice(&mut heap, a, n / 2, n / 2 + 20),
                        8 => concat(&mut heap, a, b),
                        9 => concat(&mut heap, b, a),
                        10 => skip(&mut heap, a, 2),
                        11 => skip(&mut heap, a, 40.min(n - 1)),
                        // What it finds keeps the array that it is asked of.
                        _ => {
                            let found = uncons(&mut heap, a, true, false);
                            let found = found.map(|found| found.expect("an element"));
                            if found.is_err() || !held {
                                release(&mut heap, a).expect("live");
                            }
                            found.map(|(first, left)| {
                                release(&mut heap, first).expect("live");
                                if held {
                                    release(&mut heap, a).expect("live");
                                }
                                left
                            })
                        }
                    };
                    let what = format!("{n} {form:?} {held} {way} {more}");
                    let mut left = Vec::new();
                    left.extend(other);
                    if ![0, 1, 4].contains(&way) {
                        left.push(x);
                    }
                    if ![2, 3].contains(&way) {
                        left.extend(&given);
                    }
                    if ![8, 9].contains(&way) {
                        left.push(b);
                    }
                    if held {
                        left.push(a);
                        assert_eq!(elements(&heap, a).len(), n, "{what}");
                    }
                    match made {
                        Ok(made) => {
                            check(&heap, made);
                            left.push(made);
                            done += 1;
                        }
                        Err(why) => {
                            assert_eq!(why, Fault::Full, "{what}");
                            full += 1;
                        }
                    }
                    assert_eq!(heap.audit(left.iter().copied()), Ok(()), "{what}");
                    for v in left {
                        release(&mut heap, v).expect("live");
                    }
                    assert_eq!(heap.live(), 0, "{what}");
                }
            }
        }
    }
    assert!(full > 1000 && done > 1000, "{full} {done}");
}

/// A join that has no room for a step, or for what a step leaves, gives up both of what it has,
/// wherever that is.
#[test]
fn a_join_with_no_room_for_what_a_step_leaves_gives_up_both() {
    let mut steps = 0;
    for held in [false, true] {
        for front in [0, 7] {
            for more in (0..12_000).step_by(90) {
                let mut heap = Heap::default();
                let mut a = long(&mut heap, 0, 6000, front);
                let mut b = long(&mut heap, 6000, 5000, 3);
                let kept: Vec<Value> = [a, b].into_iter().filter(|_| held).collect();
                for v in &kept {
                    heap.own(*v).expect("live");
                }
                heap.limit_to(heap.words_used() + more);
                let made = loop {
                    let (l, r) = (stored(&heap, a), stored(&heap, b));
                    match join(&mut heap, l, r) {
                        Ok(Joined::All(all)) => break Some(all),
                        Ok(Joined::Some(l, r)) => (a, b) = (l, r),
                        Err(why) => {
                            assert_eq!(why, Fault::Full);
                            break None;
                        }
                    }
                    steps += 1;
                };
                let left = kept.iter().copied().chain(made);
                assert_eq!(heap.audit(left.clone()), Ok(()), "{held} {front} {more}");
                for v in left {
                    release(&mut heap, v).expect("live");
                }
                assert_eq!(heap.live(), 0, "{held} {front} {more}");
            }
        }
    }
    assert!(steps > 50, "{steps}");
}

/// An array that something held when it lost some of its head keeps none of them, nor any that
/// it loses at its back, when it is cut to some of that head or to all of it.
#[test]
fn a_cut_at_the_back_leaves_the_head_its_own_elements() {
    for n in [33usize, 36, 40] {
        for gone in 1..8 {
            for cut in n - 32..14 {
                let mut heap = Heap::default();
                let items: Vec<Value> = (0..n)
                    .map(|i| Value::cell(heap.make(Kind::Handle, &[i as u64]).expect("room")))
                    .collect();
                let whole = from_values(&mut heap, &items).expect("room");
                let a = without(&mut heap, whole, gone).expect("room");
                release(&mut heap, whole).expect("live");
                let left = slice(&mut heap, a, 0, n - gone - cut).expect("room");
                check(&heap, left);
                let got = elements(&heap, left);
                let want = &items[gone..n - cut];
                assert!(
                    got.iter()
                        .map(|v| v.bits())
                        .eq(want.iter().map(|v| v.bits()))
                );
                let mut released = heap.take_released();
                released.sort_unstable();
                let want: Vec<u64> = (0..gone).chain(n - cut..n).map(|i| i as u64).collect();
                assert_eq!(released, want, "{n} {gone} {cut}");
                release(&mut heap, left).expect("live");
                assert_eq!(heap.live(), 0);
            }
        }
    }
}

/// What is asked for before a change is all that it comes to need: with that much room, and
/// no freed cell to use, nothing is refused half way.
#[test]
fn a_change_takes_no_more_room_than_it_asks_for() {
    let sizes = [33usize, 1024, 1060, 33_000].map(|n| FORMS.map(|form| (n, form)));
    for (n, form) in sizes.into_iter().flatten() {
        for round in [0, 500] {
            for way in 0..11 {
                if form != Form::Made && round > 0 {
                    continue;
                }
                let mut heap = Heap::default();
                let first = holder(&mut heap, "first");
                let rest = (1..n as i64).map(small);
                let items: Vec<Value> = std::iter::once(first).chain(rest).collect();
                let (mut a, _other) = formed(&mut heap, &items, form);
                for x in 0..round {
                    a = push(&mut heap, a, small(x), End::Back).expect("room");
                    a = skip(&mut heap, a, 1).expect("room");
                }
                let m = n.min(STEP);
                let b = long(&mut heap, 0, m, 3);
                let few: Vec<Value> = (0..40).map(small).collect();
                let full = from_values(&mut heap, &few[..32]).expect("room");
                let more: Vec<Value> = (0..20_000).map(small).collect();
                let whole = heap.own(a).expect("live");
                // Nothing that was freed is there to be used.
                heap.forget_freed();
                let before = heap.words_carved();
                let asked = match way {
                    0..=2 => CHANGE,
                    3 | 4 | 8 => words_for(20_000),
                    5 => words_for(1),
                    6 | 7 => words_for(m),
                    _ => words_for(40),
                };
                heap.limit_to(heap.words_used() + asked);
                let made = match way {
                    0 => slice(&mut heap, a, n / 3, n / 2 + 40),
                    1 => set(&mut heap, a, n / 2, small(1)),
                    2 => skip(&mut heap, a, n / 2),
                    3 => extend(&mut heap, a, &more, End::Back),
                    4 => extend(&mut heap, a, &more, End::Front),
                    5 => push(&mut heap, a, small(1), End::Front),
                    6 => concat(&mut heap, a, b),
                    7 => concat(&mut heap, b, a),
                    8 => from_values(&mut heap, &more),
                    9 => extend(&mut heap, full, &few, End::Back),
                    _ => extend(&mut heap, full, &few, End::Front),
                };
                let took = heap.words_carved() - before;
                let what = format!("{n} {form:?} {round} {way}: {took} of {asked}");
                assert!(took <= asked, "{what}");
                check(&heap, whole);
                // Nor was it refused when that was all the room there was.
                check(&heap, made.expect(&what));
            }
        }
    }
}
