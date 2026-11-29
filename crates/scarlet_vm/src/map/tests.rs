use super::*;

/// A key is the string `k<n>`, so keys are cells whose references count.
fn key(heap: &mut Heap, n: u64) -> Value {
    Value::cell(heap.string(format!("k{n}").as_bytes()).expect("room"))
}

/// The `n` a [`key`] was made from.
fn number(heap: &Heap, v: Value) -> u64 {
    let mut text = Vec::new();
    if let Some(cell) = v.as_cell() {
        heap.read_string(cell, &mut text);
    }
    String::from_utf8_lossy(&text[1..]).parse().expect("a key")
}

/// A hash where keys differ only in the top bits, which makes long paths
/// of one-child nodes.
fn deep(heap: &Heap, v: Value) -> u64 {
    (number(heap, v) % 13) << 60 | 0x0555_5555_5555_5555
}

/// A hash that puts every key in one of three groups whose whole hashes
/// are equal, which makes collisions.
fn clashing(heap: &Heap, v: Value) -> u64 {
    number(heap, v) % 3
}

fn release(heap: &mut Heap, v: Value) {
    if let Some(cell) = v.as_cell() {
        heap.release(cell).expect("a live cell");
    }
}

impl Sole {
    /// The map in `cell`, by the question that [`sole`] asks.
    pub(crate) fn of(heap: &Heap, cell: Cell) -> Option<Sole> {
        Sole::of_cell(heap, cell)
    }
}

/// [`set_by`] of a map that the caller gives up, as an instruction does it.
fn set_given(
    heap: &mut Heap,
    map: Cell,
    key: Value,
    value: Value,
    hash: Hasher,
) -> Result<Cell, Fault> {
    if let Some(sole) = Sole::of(heap, map) {
        sole.set_by(heap, key, value, hash)?;
        return Ok(map);
    }
    let next = set_by(heap, map, key, value, hash)?;
    heap.release(map)?;
    Ok(next)
}

/// [`delete_by`] of one.
fn delete_given(heap: &mut Heap, map: Cell, key: Value, hash: Hasher) -> Result<Cell, Fault> {
    if let Some(sole) = Sole::of(heap, map) {
        sole.delete_by(heap, key, hash)?;
        return Ok(map);
    }
    match delete_by(heap, map, key, hash)? {
        Some(next) => {
            heap.release(map)?;
            Ok(next)
        }
        None => Ok(map),
    }
}

/// [`delete_by`] of one that stays, with the same map where there is nothing to delete.
fn delete_held(heap: &mut Heap, map: Cell, key: Value, hash: Hasher) -> Result<Cell, Fault> {
    match delete_by(heap, map, key, hash)? {
        Some(next) => Ok(next),
        None => {
            heap.share(map)?;
            Ok(map)
        }
    }
}

/// A small random number generator, the same every run.
struct Lcg(u64);

impl Lcg {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        (self.0 >> 33) % n
    }
}

/// Run `set` and `delete` at random, then delete until the map is empty,
/// and check it against a plain list after each step. Every key must find
/// what the list says, the size must agree, and the map must be `==` to
/// one built fresh from the list in another order. That last check holds
/// only if the shape depends on the entries alone. Some versions are kept
/// and checked again at the end, then all are freed, leaving nothing.
fn against_a_list(hash: Hasher) {
    const KEYS: u64 = 120;
    let mut heap = Heap::default();
    let mut rng = Lcg(7);
    let mut model: Vec<Option<u64>> = vec![None; KEYS as usize];
    let mut map = empty(&mut heap).expect("room");
    let mut versions = Vec::new();
    for step in 0..1500 {
        let k = rng.below(KEYS);
        let kv = key(&mut heap, k);
        let before = model.clone();
        // A version kept for later shares its nodes with every map made
        // from it, so a set that gives its map up must not change them.
        let keep = step % 50 == 0;
        let next = if rng.below(3) == 0 {
            model[k as usize] = None;
            if keep {
                delete_held(&mut heap, map, kv, hash).expect("room")
            } else {
                delete_given(&mut heap, map, kv, hash).expect("room")
            }
        } else {
            let v = rng.below(1000);
            model[k as usize] = Some(v);
            let vv = Value::cell(heap.string(format!("v{v}").as_bytes()).expect("room"));
            // What passes to the map, beside the one that is let go of below.
            heap.own(kv).expect("live");
            let next = if keep {
                set_by(&mut heap, map, kv, vv, hash)
            } else {
                set_given(&mut heap, map, kv, vv, hash)
            };
            next.expect("room")
        };
        release(&mut heap, kv);
        if keep {
            versions.push((map, before));
        }
        map = next;
        check(&mut heap, map, &model, hash);
    }
    // Then empty it, in a random order, so every node shrinks away.
    let mut left: Vec<u64> = (0..KEYS).filter(|&k| model[k as usize].is_some()).collect();
    while !left.is_empty() {
        let k = left.swap_remove(rng.below(left.len() as u64) as usize);
        let kv = key(&mut heap, k);
        let next = delete_given(&mut heap, map, kv, hash).expect("room");
        release(&mut heap, kv);
        map = next;
        model[k as usize] = None;
        check(&mut heap, map, &model, hash);
    }
    assert_eq!(top(&heap, map).bits(), Value::NIL.bits());
    versions.push((map, model));
    for (map, model) in &versions {
        check(&mut heap, *map, model, hash);
    }
    for (map, _) in versions {
        heap.release(map).expect("a live cell");
    }
    assert_eq!(heap.live(), 0, "a map lost track of a reference");
}

fn check(heap: &mut Heap, map: Cell, model: &[Option<u64>], hash: Hasher) {
    let mut text = Vec::new();
    for (k, want) in model.iter().enumerate() {
        let kv = key(heap, k as u64);
        let got = get_by(heap, map, kv, hash).map(|v| {
            text.clear();
            heap.read_string(v.as_cell().expect("a string"), &mut text);
            String::from_utf8_lossy(&text).into_owned()
        });
        assert_eq!(got, want.map(|v| format!("v{v}")), "key k{k}");
        release(heap, kv);
    }
    let present = model.iter().filter(|v| v.is_some()).count() as u64;
    assert_eq!(size(heap, map), present);
    assert_eq!(entries(heap, map).len() as u64, present);

    let mut fresh = empty(heap).expect("room");
    for (k, v) in model.iter().enumerate().rev() {
        if let Some(v) = v {
            let kv = key(heap, k as u64);
            let vv = Value::cell(heap.string(format!("v{v}").as_bytes()).expect("room"));
            fresh = set_given(heap, fresh, kv, vv, hash).expect("room");
        }
    }
    assert!(
        eq::equal(heap, Value::cell(map), Value::cell(fresh)),
        "equal entries, different shapes"
    );
    heap.release(fresh).expect("a live cell");
}

#[test]
fn a_map_agrees_with_a_list() {
    against_a_list(hash::hash);
}

#[test]
fn a_map_agrees_with_a_list_down_long_paths() {
    against_a_list(deep);
}

#[test]
fn a_map_agrees_with_a_list_when_whole_hashes_clash() {
    against_a_list(clashing);
}

/// A set copies only the path to its key: one new node a level, and the
/// new map's root. Every other node is shared with the old map.
#[test]
fn a_set_copies_only_its_path() {
    let mut heap = Heap::default();
    let mut map = empty(&mut heap).expect("room");
    for n in 0..5000 {
        let kv = key(&mut heap, n);
        let next = set(&mut heap, map, kv, Value::NIL).expect("room");
        heap.release(map).expect("a live cell");
        map = next;
    }
    let before = heap.live();
    let kv = key(&mut heap, 5000);
    let next = set(&mut heap, map, kv, Value::NIL).expect("room");
    // 5,000 entries is three levels, so at most three nodes and a root,
    // and the new key's string is the one other cell.
    assert!(
        heap.live() - before <= 5,
        "{} new cells",
        heap.live() - before
    );
    heap.release(next).expect("a live cell");
    heap.release(map).expect("a live cell");
    assert_eq!(heap.live(), 0);
}

/// Only a live map that has one holder is edited in place.
#[test]
fn a_map_with_one_holder_is_the_only_one_edited_in_place() {
    let mut heap = Heap::default();
    let map = empty(&mut heap).expect("room");
    assert!(Sole::of(&heap, map).is_some());
    heap.share(map).expect("live");
    assert!(Sole::of(&heap, map).is_none());
    heap.release(map).expect("a live cell");
    let node = heap.make(Kind::MapNode, &[0]).expect("room");
    assert!(Sole::of(&heap, node).is_none());
    heap.release(map).expect("a live cell");
    assert!(Sole::of(&heap, map).is_none());
}

/// A set over a key gives up the value that was there. When that value
/// was freed behind the map's back, the set stops at it.
#[test]
fn a_set_over_a_freed_value_is_a_dead_cell() {
    let mut heap = Heap::default();
    let map = empty(&mut heap).expect("room");
    let k = Value::int(1).expect("small");
    let v = key(&mut heap, 9);
    let map = set_given(&mut heap, map, k, v, hash::hash).expect("room");
    release(&mut heap, v);
    let over = set_given(&mut heap, map, k, k, hash::hash);
    assert_eq!(over, Err(Fault::DeadCell));
}

/// A key that is a literal and one that is a cell with the same bytes are one key, whichever
/// of them the map was given first, and when whole hashes clash too.
#[test]
fn a_literal_and_a_cell_are_one_key() {
    let names: Vec<String> = (0..40).map(|n| format!("k{n}")).collect();
    let mut freezing = crate::frozen::Freezing::default();
    let lits: Vec<Value> = names
        .iter()
        .map(|t| Value::frozen(freezing.string(t).expect("room")))
        .collect();
    let mut heap = Heap::with_literals(freezing.finish());
    let cells: Vec<Value> = names
        .iter()
        .map(|t| Value::cell(heap.string(t.as_bytes()).expect("room")))
        .collect();
    let same: Hasher = |_, _| 7;
    let few: Hasher = |heap, v| hash::hash(heap, v) % 3;
    for hash in [hash::hash, same, few] {
        for (first, second) in [(&lits, &cells), (&cells, &lits)] {
            let mut map = empty(&mut heap).expect("room");
            let int = |n: usize| Value::int(i64::try_from(n).expect("small")).expect("small");
            for (keys, put) in [(first, 0), (second, 100)] {
                for (n, k) in keys.iter().enumerate() {
                    let k = heap.own(*k).expect("live");
                    let next = set_by(&mut heap, map, k, int(n + put), hash).expect("room");
                    heap.release(map).expect("live");
                    map = next;
                }
                assert_eq!(size(&heap, map), 40);
            }
            for (n, (a, b)) in first.iter().zip(second).enumerate() {
                for k in [a, b] {
                    let got = get_by(&heap, map, *k, hash).map(Value::bits);
                    assert_eq!(got, Some(int(n + 100).bits()));
                }
            }
            for k in second {
                let next = delete_held(&mut heap, map, *k, hash).expect("room");
                heap.release(map).expect("live");
                map = next;
            }
            assert_eq!(size(&heap, map), 0);
            heap.release(map).expect("live");
        }
    }
    for k in cells {
        release(&mut heap, k);
    }
    assert_eq!(heap.live(), 0);
}

/// Keys that are Ints are told apart by their words, unless one is a big Int, and no key
/// is told from another of its kind by its word alone.
#[test]
fn two_keys_are_one_when_they_are_equal() {
    let mut heap = Heap::default();
    let int = |n| Value::int(n).expect("small");
    let big = [(); 2].map(|()| {
        let n = num_bigint::BigInt::from(1) << 70;
        Value::cell(heap.big_int(&n).expect("room"))
    });
    let all = [int(0), int(1), big[0], Value::float(0.0), Value::float(1.0)];
    for (i, a) in all.iter().enumerate() {
        for (j, b) in all.iter().enumerate() {
            assert_eq!(same_key(&heap, *a, *b), i == j, "{a:?} {b:?}");
        }
    }
    assert!(same_key(&heap, big[0], big[1]));
    assert!(same_key(&heap, Value::float(0.0), Value::float(-0.0)));
}

/// An edit at a heap's limit.
#[derive(Debug, Clone, Copy)]
enum Edits {
    Set(u64),
    Delete(u64),
}

/// The number of each key of `map` and the word of its value, in order.
fn entries_of(heap: &Heap, map: Cell) -> Vec<(u64, u64)> {
    let mut all: Vec<(u64, u64)> = entries(heap, map)
        .into_iter()
        .filter(|(k, _)| k.as_cell().is_some())
        .map(|(k, v)| (number(heap, k), v.bits()))
        .collect();
    all.sort_unstable();
    all
}

/// `map` edited as `edit` says with room for `more` words, and whether there was room.
/// The map that is given up is `held` by something else too, or each of its nodes is, or it
/// is by nothing. A `tight` one was copied at each step, so no node has a word to spare.
fn edited_in(
    hash: Hasher,
    of: &[u64],
    edit: Edits,
    (held, tight): (Holds, bool),
    more: usize,
) -> bool {
    let what = format!("{of:?} {edit:?} {held:?} {tight} in {more}");
    let mut heap = Heap::default();
    let mut map = empty(&mut heap).expect("room");
    for n in of {
        let k = key(&mut heap, *n);
        // Cells and numbers by turns.
        let v = match n % 2 {
            0 => Value::int(*n as i64).expect("small"),
            _ => Value::cell(heap.tuple(&[Value::NIL]).expect("room")),
        };
        if tight {
            let next = set_by(&mut heap, map, k, v, hash).expect("room");
            heap.release(map).expect("live");
            map = next;
        } else {
            map = set_given(&mut heap, map, k, v, hash).expect("room");
        }
    }
    let before = entries_of(&heap, map);
    let holder = match held {
        Holds::Nothing => None,
        Holds::Map => {
            heap.share(map).expect("live");
            Some(map)
        }
        // A map of the same nodes.
        Holds::Nodes => {
            let top = top(&heap, map);
            let words = [size(&heap, map), top.bits()];
            heap.own(top).expect("live");
            Some(heap.make(Kind::Map, &words).expect("room"))
        }
    };
    let (n, delete) = match edit {
        Edits::Set(n) => (n, false),
        Edits::Delete(n) => (n, true),
    };
    let k = key(&mut heap, n);
    let v = Value::cell(heap.tuple(&[Value::NIL]).expect("room"));
    let mine = [k, v];
    if !delete {
        for v in mine {
            heap.own(v).expect("live");
        }
    }
    let limit = heap.words_used() + more;
    heap.limit_to(limit);
    let got = match delete {
        true => delete_given(&mut heap, map, k, hash),
        false => set_given(&mut heap, map, k, v, hash),
    };
    let next = match &got {
        Ok(next) => *next,
        Err(why) => {
            assert_eq!(*why, Fault::Full, "{what}");
            map
        }
    };
    let after = entries_of(&heap, next);
    let mut want = before.clone();
    want.retain(|(k, _)| *k != n || (got.is_err() && !delete));
    let others = |all: &[(u64, u64)]| all.iter().filter(|(k, _)| *k != n).count();
    if got.is_ok() {
        if !delete {
            want.push((n, v.bits()));
            want.sort_unstable();
        }
        assert_eq!(after, want, "{what}");
    } else {
        // No more than one that was on the move is missing, and only from a map that was
        // the instruction's alone.
        assert!(others(&after) + 1 >= others(&want), "{what}");
        assert!(after.iter().all(|e| before.contains(e)), "{what}");
        if !matches!(held, Holds::Nothing) {
            assert_eq!(after, before, "{what}");
        }
    }
    if let Some(holder) = holder {
        assert_eq!(entries_of(&heap, holder), before, "{what}");
        assert_eq!(size(&heap, holder), before.len() as u64, "{what}");
        heap.release(holder).expect("live");
    }
    for v in mine {
        release(&mut heap, v);
    }
    heap.release(next).expect("live");
    assert_eq!(heap.live(), 0, "{what}");
    got.is_ok()
}

/// What else holds a map that is edited.
#[derive(Debug, Clone, Copy)]
enum Holds {
    Nothing,
    Map,
    Nodes,
}

/// An edit that the heap has no room for has freed what it made and given up what it was
/// handed, wherever it is refused, and what something else holds is as it was.
#[test]
fn an_edit_with_no_room_leaves_nothing_behind() {
    // Keys that are one in four, so that nodes of two are common and go away.
    fn near(heap: &Heap, v: Value) -> u64 {
        let n = number(heap, v);
        (n % 4) | (n / 4 % 4) << 5 | (n / 16) << 10
    }
    let mut full = 0;
    for hash in [hash::hash, near, deep, clashing] {
        for size in [0u64, 1, 2, 3, 4, 5, 9, 16, 17, 33, 64] {
            let of: Vec<u64> = (0..size).collect();
            let edits = (0..size.min(20)).flat_map(|n| [Edits::Set(n), Edits::Delete(n)]);
            let new = [size, size + 1, size + 7, size + 40].map(Edits::Set);
            for edit in edits.chain(new) {
                for held in [Holds::Nothing, Holds::Map, Holds::Nodes] {
                    for tight in [false, true] {
                        let mut more = 0;
                        while !edited_in(hash, &of, edit, (held, tight), more) {
                            full += 1;
                            more += 1;
                            assert!(more < 2000, "{of:?} {edit:?}");
                        }
                    }
                }
            }
        }
    }
    assert!(full > 10_000, "{full}");
}
