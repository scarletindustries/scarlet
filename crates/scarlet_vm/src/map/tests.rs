use super::*;
use crate::code::Taken;
use crate::frame::{FIRST, WINDOW, window};

/// A key is the string `k<n>`, so keys are cells whose references count.
fn key(heap: &mut Heap, n: u64) -> Value {
    Value::cell(heap.string(format!("k{n}").as_bytes()).expect("room"))
}

/// How many entries `map` says it has.
fn size(heap: &Heap, map: Cell) -> u64 {
    let n = super::size(heap, map).small_int().expect("a small Int");
    u64::try_from(n).expect("a count")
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

    /// The words that the map in `cell` has to spare in it.
    pub(crate) fn spare(heap: &Heap, cell: Cell) -> usize {
        let d = heap.data(cell);
        room(d.len(), true) - Used::of(d).len()
    }
}

/// An empty map, with no word to spare when it is a `tight` one.
fn empty_of(heap: &mut Heap, tight: bool) -> Cell {
    match tight {
        true => heap.make(Kind::Map, &[0, Value::ZERO.bits()]),
        false => empty(heap),
    }
    .expect("room")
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
        return sole.set_by(heap, key, value, hash);
    }
    let next = set_by(heap, map, key, value, hash)?;
    heap.release(map)?;
    Ok(next)
}

/// [`delete_by`] of one.
fn delete_given(heap: &mut Heap, map: Cell, key: Value, hash: Hasher) -> Result<Cell, Fault> {
    if let Some(sole) = Sole::of(heap, map) {
        return sole.delete_by(heap, key, hash);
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
    assert_eq!((size(&heap, map), heap.data(map)[0]), (0, 0));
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

/// A set copies only the path to its key: one new node a level, of which the
/// first is the new map. Every other node is shared with the old map.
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
    // 5,000 entries is three levels, so this is three nodes, the first of which is the map, and
    // the new key's string.
    assert_eq!(heap.live() - before, 4);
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

/// A node with no words, which nothing makes, is not taken for one that holds nothing.
#[test]
fn a_node_with_no_words_is_no_empty_node() {
    let mut heap = Heap::default();
    let node = heap.make(Kind::MapNode, &[]).expect("room");
    let slot = u64::from(bit(hash::hash(&heap, small(1)), 0));
    let words = [
        slot << 32,
        Value::cell(node).bits(),
        Value::NIL.bits(),
        small(1).bits(),
    ];
    let below = heap.make(Kind::Map, &words).expect("room");
    let nothing = heap.make(Kind::Map, &[]).expect("room");
    for map in [below, nothing] {
        let set = set_given(&mut heap, map, small(1), Value::NIL, hash::hash);
        assert_eq!(set, Err(Fault::DeadCell));
        let delete = delete_given(&mut heap, map, small(1), hash::hash);
        assert_eq!(delete, Err(Fault::DeadCell));
        assert!(get(&heap, map, small(1)).is_none());
    }
    assert_eq!(heap.data(below), words.as_slice());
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
/// The map that is given up is `held` by something else too, or each of the nodes below it is, or
/// those that are not on the way to one key, or it is by nothing. A `tight` one was copied at each
/// step, so no node has a word to spare.
fn edited_in(
    hash: Hasher,
    of: &[u64],
    edit: Edits,
    (held, tight): (Holds, bool),
    more: usize,
) -> bool {
    let what = format!("{of:?} {edit:?} {held:?} {tight} in {more}");
    let mut heap = Heap::default();
    let mut map = empty_of(&mut heap, tight);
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
    let holder = match held {
        Holds::Nothing => None,
        // A map that this one was made of, so that only the way to one key is its own.
        Holds::Below => {
            let k = key(&mut heap, 3);
            let next = set_by(&mut heap, map, k, Value::NIL, hash).expect("room");
            Some(std::mem::replace(&mut map, next))
        }
        Holds::Map => {
            heap.share(map).expect("live");
            Some(map)
        }
        // A map of the same nodes.
        Holds::Nodes => {
            let words = heap.data(map).to_vec();
            heap.own_all(&words[1..]).expect("live");
            Some(heap.make(Kind::Map, &words).expect("room"))
        }
    };
    let before = entries_of(&heap, map);
    let of_holder = holder.map(|map| entries_of(&heap, map)).unwrap_or_default();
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
        if matches!(held, Holds::Map) {
            assert_eq!(after, before, "{what}");
        }
    }
    let roots = [Some(next), holder].into_iter().flatten().map(Value::cell);
    assert_eq!(heap.audit(roots.chain(mine)), Ok(()), "{what}");
    if let Some(holder) = holder {
        assert_eq!(entries_of(&heap, holder), of_holder, "{what}");
        assert_eq!(size(&heap, holder), of_holder.len() as u64, "{what}");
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
    Below,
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
                for held in [Holds::Nothing, Holds::Map, Holds::Nodes, Holds::Below] {
                    for tight in [false, true] {
                        let mut more = 0;
                        while !edited_in(hash, &of, edit, (held, tight), more) {
                            full += 1;
                            // No cell takes less, so each that is made is refused once.
                            more += 2;
                            assert!(more < 2000, "{of:?} {edit:?}");
                        }
                    }
                }
            }
        }
    }
    assert!(full > 10_000, "{full}");
}

/// Key `n` of a kind by turns: a small Int, with the least and the most among them, a string, a
/// big Int, a Float, what is no number and no cell, and a map.
fn any_key(heap: &mut Heap, n: u64) -> Value {
    let i = i64::try_from(n).expect("small");
    match n {
        0 => return Value::int(-(1 << 50)).expect("small"),
        1 => return Value::int((1 << 50) - 1).expect("small"),
        2 => return Value::NIL,
        3 => return Value::bool(true),
        4 => return Value::bool(false),
        5 => return Value::EMPTY_ARRAY,
        6 => return Value::float(0.0),
        _ => {}
    }
    match n % 5 {
        0 => Value::int(i).expect("small"),
        1 => key(heap, n),
        2 => {
            let big = num_bigint::BigInt::from(1) << 50;
            Value::cell(heap.big_int(&(big + i)).expect("room"))
        }
        3 => Value::float(i as f64 + 0.5),
        _ => {
            let map = empty(heap).expect("room");
            let k = key(heap, n);
            Value::cell(set_given(heap, map, k, Value::NIL, hash::hash).expect("room"))
        }
    }
}

/// Value `n`: a cell of its own, a small Int or `Nil`.
fn any_value(heap: &mut Heap, n: u64) -> Value {
    let int = Value::int(i64::try_from(n).expect("small")).expect("small");
    match n % 4 {
        0 => Value::NIL,
        1 => int,
        _ => Value::cell(heap.tuple(&[int]).expect("room")),
    }
}

fn is_any_value(heap: &Heap, v: Value, n: u64) -> bool {
    let int = Value::int(i64::try_from(n).expect("small")).expect("small");
    match n % 4 {
        0 => v.bits() == Value::NIL.bits(),
        1 => v.bits() == int.bits(),
        _ => v
            .as_cell()
            .is_some_and(|c| heap.data(c) == [int.bits()].as_slice()),
    }
}

/// `map` has the one shape that its entries give it: each key is where its hash says, no node
/// below the map has one entry and nothing else, a collision is where the hash has run out, the
/// words a node does not use are `Nil`, and the last word of the map, and of nothing else, is how
/// many entries there are.
fn well_shaped(heap: &Heap, map: Cell, hash: Hasher) {
    let mut entries = 0;
    let mut todo: Vec<(Cell, u32, u64)> = vec![(map, 0, 0)];
    while let Some((at, depth, path)) = todo.pop() {
        let d = heap.data(at);
        let shift = depth * BITS;
        let below = match shift {
            0..64 => (1u64 << shift) - 1,
            _ => u64::MAX,
        };
        if depth == 13 {
            assert!(is_collision(heap, at));
            let (h, of) = collision(heap, at);
            assert!(h == path && of.len() >= 2 && d.len() == 1 + 2 * of.len());
            assert!(of.iter().all(|(k, _)| hash(heap, *k) == h));
            entries += of.len() as u64;
            continue;
        }
        let kind = if depth == 0 { Kind::Map } else { Kind::MapNode };
        assert!(heap.is(at, kind));
        let d = &d[..room(d.len(), depth == 0)];
        let used = Used::of(d);
        let (n, c) = (used.entries.count_ones(), used.children.count_ones());
        assert_eq!(used.entries & used.children, 0);
        assert!(depth == 0 || c > 0 || n > 1);
        assert!(used.len() <= d.len() && d.len() <= NODE_MAX);
        assert!(d[used.len()..].iter().all(|w| *w == Value::NIL.bits()));
        let of = node(heap, at);
        let slots = |mask: u32| (0..32).filter(move |s| mask >> s & 1 == 1);
        for (s, (k, _)) in slots(used.entries).zip(&of.entries) {
            let h = hash(heap, *k);
            assert!(slot(h, shift) == s && h & below == path);
        }
        for (s, child) in slots(used.children).zip(&of.children) {
            let path = path | u64::from(s) << shift;
            todo.push((child.as_cell().expect("a node"), depth + 1, path));
        }
        entries += u64::from(n);
    }
    assert_eq!(size(heap, map), entries);
}

/// What up to six maps that share nodes hold, where an edit of one of them, taken or not, leaves
/// the others as they are. After each edit every count in the heap is the number of references
/// to its cell. Every so often each map is whole, and has the shape of one that was built of its
/// entries in another order.
fn among_versions(hash: Hasher, steps: u64) {
    const KEYS: u64 = 160;
    type Model = std::collections::BTreeMap<u64, u64>;
    let mut heap = Heap::default();
    let mut rng = Lcg(11);
    let first = empty(&mut heap).expect("room");
    let mut maps: Vec<(Cell, Model)> = vec![(first, Model::new())];
    let mut emptying = 0;
    for step in 1..=steps {
        let i = rng.below(maps.len() as u64) as usize;
        let n = match rng.below(2) {
            0 => rng.below(KEYS),
            // Keys of which some map has many, and of which deletes find many.
            _ => rng.below(KEYS / 8),
        };
        let kv = any_key(&mut heap, n);
        let (map, mut model) = (maps[i].0, maps[i].1.clone());
        let action = match emptying {
            0 => rng.below(12),
            _ => 11,
        };
        match action {
            0 if maps.len() < 6 => {
                heap.share(map).expect("live");
                maps.push((map, model));
            }
            0 | 1 if maps.len() > 1 => {
                maps.swap_remove(i);
                heap.release(map).expect("live");
            }
            0..=2 => emptying = 120,
            3..=8 => {
                let value = any_value(&mut heap, step);
                heap.own(kv).expect("live");
                model.insert(n, step);
                if rng.below(3) == 0 && maps.len() < 6 {
                    let next = set_by(&mut heap, map, kv, value, hash).expect("room");
                    maps.push((next, model));
                } else {
                    let next = set_given(&mut heap, map, kv, value, hash).expect("room");
                    maps[i] = (next, model);
                }
            }
            _ => {
                emptying = u64::saturating_sub(emptying, 1);
                // One that it has, when there is one.
                let has: Vec<u64> = model.keys().copied().collect();
                let n = match has.len() as u64 {
                    0 => n,
                    some if rng.below(4) > 0 => has[rng.below(some) as usize],
                    _ => n,
                };
                model.remove(&n);
                let gone = any_key(&mut heap, n);
                if rng.below(3) == 0 && maps.len() < 6 {
                    let next = delete_held(&mut heap, map, gone, hash).expect("room");
                    maps.push((next, model));
                } else {
                    let next = delete_given(&mut heap, map, gone, hash).expect("room");
                    maps[i] = (next, model);
                }
                release(&mut heap, gone);
            }
        }
        release(&mut heap, kv);
        let roots = maps.iter().map(|(map, _)| Value::cell(*map));
        assert_eq!(heap.audit(roots), Ok(()), "step {step}");
        if step % 40 != 0 && step != steps {
            continue;
        }
        for (map, model) in &maps {
            well_shaped(&heap, *map, hash);
            let mut again = empty(&mut heap).expect("room");
            for (n, v) in model.iter().rev() {
                let k = any_key(&mut heap, *n);
                let got = get_by(&heap, *map, k, hash).expect("an entry");
                assert!(is_any_value(&heap, got, *v), "step {step}");
                heap.own(got).expect("live");
                again = set_given(&mut heap, again, k, got, hash).expect("room");
            }
            assert_eq!(size(&heap, *map), model.len() as u64);
            let (a, b) = (Value::cell(*map), Value::cell(again));
            assert!(eq::equal(&heap, a, b), "step {step}");
            heap.release(again).expect("live");
        }
    }
    for (map, _) in maps {
        heap.release(map).expect("live");
    }
    assert_eq!(heap.live(), 0);
}

#[test]
fn versions_of_a_map_are_kept_apart() {
    among_versions(hash::hash, 10_000);
}

/// One of eight whole hashes, so that collisions come and go at the end of long paths.
#[test]
fn versions_of_a_map_are_kept_apart_when_whole_hashes_clash() {
    among_versions(|heap, v| hash::hash(heap, v) & 7, 10_000);
}

/// Hashes that differ in six bits that only the last two levels read, below a long path that they
/// share.
#[test]
fn versions_of_a_map_are_kept_apart_down_long_paths() {
    among_versions(|heap, v| hash::hash(heap, v) & 0x3F << 55, 10_000);
}

/// Half of the keys with few hashes and half with hashes of their own.
#[test]
fn versions_of_a_map_are_kept_apart_with_hashes_of_both_kinds() {
    let mixed: Hasher = |heap, v| match hash::hash(heap, v) {
        h if h & 1 == 0 => h & 0xFF,
        h => h,
    };
    among_versions(mixed, 10_000);
}

/// An edit goes down and up a path of every level there is in little stack.
#[test]
fn an_edit_of_the_longest_path_takes_little_stack() {
    let edits = || {
        for hash in [deep, clashing] {
            let mut heap = Heap::default();
            let mut map = empty(&mut heap).expect("room");
            for n in 0..40 {
                let k = key(&mut heap, n);
                map = set_given(&mut heap, map, k, Value::NIL, hash).expect("room");
            }
            for n in 0..40 {
                let k = key(&mut heap, n);
                let next = delete_held(&mut heap, map, k, hash).expect("room");
                heap.release(map).expect("live");
                release(&mut heap, k);
                map = next;
            }
            heap.release(map).expect("live");
            assert_eq!(heap.live(), 0);
        }
    };
    let little = std::thread::Builder::new().stack_size(64 << 10);
    let done = little.spawn(edits).expect("a thread").join();
    assert!(done.is_ok());
}

/// A set at a key that an equal one is there for keeps the one that is there.
#[test]
fn a_set_keeps_the_key_that_is_there() {
    let mut heap = Heap::default();
    for taken in [true, false] {
        let mut map = empty(&mut heap).expect("room");
        let there = key(&mut heap, 1);
        map = set_given(&mut heap, map, there, Value::NIL, hash::hash).expect("room");
        let equal = key(&mut heap, 1);
        let next = match taken {
            true => set_given(&mut heap, map, equal, Value::bool(true), hash::hash),
            false => set(&mut heap, map, equal, Value::bool(true)),
        };
        let next = next.expect("room");
        let words = |of: Vec<(Value, Value)>| -> Vec<(u64, u64)> {
            of.iter().map(|(k, v)| (k.bits(), v.bits())).collect()
        };
        let got = words(entries(&heap, next));
        assert_eq!(got, [(there.bits(), Value::bool(true).bits())]);
        assert_eq!(heap.unique(there.as_cell().expect("a cell")), Ok(taken));
        // The one that was given is gone, and there is a cell for each map that is held.
        assert_eq!(heap.live(), if taken { 2 } else { 3 });
        heap.release(next).expect("live");
        if !taken {
            heap.release(map).expect("live");
        }
        assert_eq!(heap.live(), 0);
    }
}

/// The order a map's entries come in is part of what a program prints.
#[test]
fn the_order_of_a_map_stays() {
    let mut heap = Heap::default();
    let mut numbers = empty(&mut heap).expect("room");
    let mut names = empty(&mut heap).expect("room");
    let int = |n: i64| Value::int(n).expect("small");
    for n in (1..=60).rev() {
        numbers = set_given(
            &mut heap,
            numbers,
            int(n * 7919 - 100_000),
            int(n),
            hash::hash,
        )
        .expect("room");
        let name = Value::cell(heap.string(format!("key {n}").as_bytes()).expect("room"));
        names = set_given(&mut heap, names, name, int(n), hash::hash).expect("room");
    }
    let order = |map| -> Vec<i64> {
        let all = entries(&heap, map).into_iter();
        all.filter_map(|(_, v)| v.small_int()).collect()
    };
    assert_eq!(
        order(numbers),
        [
            5, 46, 48, 35, 37, 25, 36, 23, 14, 26, 49, 19, 33, 18, 2, 15, 31, 60, 53, 45, 40, 7,
            28, 51, 58, 16, 52, 13, 27, 57, 24, 39, 4, 32, 6, 59, 10, 11, 42, 29, 30, 41, 50, 43,
            38, 8, 54, 17, 56, 47, 55, 34, 9, 44, 20, 12, 3, 22, 21, 1
        ]
    );
    assert_eq!(
        order(names),
        [
            18, 35, 43, 36, 57, 20, 26, 21, 17, 27, 46, 19, 1, 54, 55, 30, 58, 48, 4, 52, 2, 32,
            34, 33, 15, 38, 51, 47, 24, 13, 22, 31, 7, 16, 45, 50, 3, 44, 40, 37, 9, 11, 56, 10, 5,
            59, 60, 8, 23, 41, 39, 29, 12, 28, 14, 42, 49, 53, 25, 6
        ]
    );
}

/// The hash of a small Int is its bits, for keys that go where a test says.
fn bits_of(_: &Heap, v: Value) -> u64 {
    v.small_int().expect("a small Int").cast_unsigned()
}

fn small(n: i64) -> Value {
    Value::int(n).expect("small")
}

/// An entry that is left alone goes up past a node that only the edit holds, from one below it
/// that something else holds too.
#[test]
fn a_lone_entry_goes_up_from_a_node_that_is_held() {
    let mut heap = Heap::default();
    // Two that part at the seventh level, and one that leaves their way at the fourth.
    let (a, b, aside) = (small(0), small(1 << 30), small(1 << 15));
    let mut map = empty(&mut heap).expect("room");
    for k in [a, b] {
        let v = Value::cell(heap.tuple(&[k]).expect("room"));
        map = set_given(&mut heap, map, k, v, bits_of).expect("room");
    }
    let mut other = set_by(&mut heap, map, aside, Value::NIL, bits_of).expect("room");
    other = delete_given(&mut heap, other, aside, bits_of).expect("room");
    well_shaped(&heap, other, bits_of);
    let same = other;
    other = delete_given(&mut heap, other, a, bits_of).expect("room");
    assert_eq!(other, same);
    well_shaped(&heap, other, bits_of);
    let roots = [map, other].map(Value::cell);
    assert_eq!(heap.audit(roots.into_iter()), Ok(()));
    assert_eq!((size(&heap, map), size(&heap, other)), (2, 1));
    assert!(get_by(&heap, other, b, bits_of).is_some());
    heap.release(map).expect("live");
    heap.release(other).expect("live");
    assert_eq!(heap.live(), 0);
}

/// A lone entry goes up into a node below the map that has just the room for it, which stays where
/// it is.
#[test]
fn a_lone_entry_goes_up_into_a_node_with_just_the_room() {
    let mut heap = Heap::default();
    let mut map = empty(&mut heap).expect("room");
    // The first two part at the second level, and the third is below the first there.
    for k in [0, 1 << 5, 1 << 10].map(small) {
        map = set_given(&mut heap, map, k, k, bits_of).expect("room");
    }
    let (made, live) = (heap.made(), heap.live());
    let same = delete_given(&mut heap, map, small(1 << 10), bits_of).expect("room");
    assert_eq!((same, heap.made(), heap.live()), (map, made, live - 1));
    well_shaped(&heap, map, bits_of);
    assert_eq!(size(&heap, map), 2);
    heap.release(map).expect("live");
    assert_eq!(heap.live(), 0);
}

/// A copy of a node has as many words to spare as the node, and no more than one that moves to a
/// bigger cell is given.
#[test]
fn a_copy_has_the_room_that_its_node_has_or_that_of_a_new_one() {
    // How many entries there are, how many of them go, and what that leaves to spare in the node
    // and in a copy of it.
    for (sets, deletes, room, copy) in [(3, 0, 2, 2), (3, 1, 4, 4), (5, 2, 8, 4), (9, 7, 16, 4)] {
        let mut heap = Heap::default();
        let mut map = empty(&mut heap).expect("room");
        for k in 0..sets {
            map = set_given(&mut heap, map, small(k), Value::NIL, bits_of).expect("room");
        }
        for k in 0..deletes {
            map = delete_given(&mut heap, map, small(k), bits_of).expect("room");
        }
        let (there, new, down) = (deletes, sets, deletes + 32);
        assert_eq!(Sole::spare(&heap, map), room);
        let sets = [there, new, down].map(|k| {
            let of = set_by(&mut heap, map, small(k), Value::NIL, bits_of);
            of.expect("room")
        });
        let gone = delete_held(&mut heap, map, small(there), bits_of).expect("room");
        // The entry that went down comes up again.
        let up = delete_held(&mut heap, sets[2], small(down), bits_of).expect("room");
        for of in sets.into_iter().chain([gone, up]) {
            assert_eq!(Sole::spare(&heap, of), copy, "{room}");
            well_shaped(&heap, of, bits_of);
        }
        assert_eq!(Sole::spare(&heap, map), room);
        for of in sets.into_iter().chain([gone, up, map]) {
            heap.release(of).expect("live");
        }
        assert_eq!(heap.live(), 0);
    }
}

/// A full node is copied with no word to spare, and one a bit less than full with what there is
/// room for.
#[test]
fn a_copy_is_no_bigger_than_the_biggest_node() {
    for (entries, room) in [(32, 0), (31, 2), (30, 4), (29, 4)] {
        let mut heap = Heap::default();
        let mut map = empty(&mut heap).expect("room");
        for k in 0..32 {
            map = set_given(&mut heap, map, small(k), Value::NIL, bits_of).expect("room");
        }
        for k in entries..32 {
            map = delete_given(&mut heap, map, small(k), bits_of).expect("room");
        }
        let of = set_by(&mut heap, map, small(0), Value::NIL, bits_of).expect("room");
        assert_eq!(Sole::spare(&heap, of), room, "{entries}");
        well_shaped(&heap, of, bits_of);
        for map in [of, map] {
            heap.release(map).expect("live");
        }
        assert_eq!(heap.live(), 0);
    }
}

/// An edit of a map that is held and then one that undoes it where it is, over and over, do not
/// make a node bigger than it was. Each such pair leaves a word or two to spare in the copy that
/// the first makes, which the next copies are not to have as well.
#[test]
fn a_node_does_not_grow_when_an_edit_is_made_and_undone() {
    let mut heap = Heap::default();
    let mut map = empty(&mut heap).expect("room");
    for k in 0..4 {
        map = set_given(&mut heap, map, small(k), small(k), bits_of).expect("room");
    }
    // An entry in and out, and one that goes down into a child and comes up again.
    for key in [9, 33] {
        for turn in 0..400 {
            let held = map;
            map = set_by(&mut heap, held, small(key), small(turn), bits_of).expect("room");
            heap.release(held).expect("live");
            assert_eq!(size(&heap, map), 5, "{key} {turn}");
            map = delete_given(&mut heap, map, small(key), bits_of).expect("room");
            well_shaped(&heap, map, bits_of);
            assert_eq!(size(&heap, map), 4, "{key} {turn}");
            assert!(Sole::spare(&heap, map) <= ROOM + 2, "{key} {turn}");
        }
    }
    // And the other way round: the one that is down comes up in the copy.
    map = set_given(&mut heap, map, small(33), small(33), bits_of).expect("room");
    for turn in 0..400 {
        let held = map;
        map = delete_held(&mut heap, held, small(33), bits_of).expect("room");
        heap.release(held).expect("live");
        map = set_given(&mut heap, map, small(33), small(33), bits_of).expect("room");
        well_shaped(&heap, map, bits_of);
        assert!(Sole::spare(&heap, map) <= ROOM + 1, "{turn}");
    }
    assert_eq!(heap.audit([Value::cell(map)].into_iter()), Ok(()));
    let all = |heap: &Heap, map| -> Vec<(Option<i64>, Option<i64>)> {
        let of = entries(heap, map).into_iter();
        of.map(|(k, v)| (k.small_int(), v.small_int())).collect()
    };
    let want = [0, 2, 3, 1, 33].map(|n| (Some(n), Some(n)));
    assert_eq!(all(&heap, map), want);
    heap.release(map).expect("live");
    assert_eq!(heap.live(), 0);
}

/// Two versions of a map of few keys, edited at random for long. Each edit is of a version that
/// stays or of one that goes, and what it gives takes the place of the other or of itself.
fn two_versions(hash: Hasher, keys: u64, steps: u64) {
    let mut heap = Heap::default();
    let mut rng = Lcg(5);
    let new = empty(&mut heap).expect("room");
    let mut held = (new, vec![None; keys as usize]);
    let mut other = (empty(&mut heap).expect("room"), held.1.clone());
    for step in 0..steps {
        let i = rng.below(keys);
        let (k, v) = (small(i as i64), small(step as i64));
        let set = rng.below(2) == 0;
        let stays = rng.below(2) == 0;
        let mut model = if stays { &held.1 } else { &other.1 }.clone();
        model[i as usize] = set.then_some(step);
        let next = match (stays, set) {
            (true, true) => set_by(&mut heap, held.0, k, v, hash),
            (true, false) => delete_held(&mut heap, held.0, k, hash),
            (false, true) => set_given(&mut heap, other.0, k, v, hash),
            (false, false) => delete_given(&mut heap, other.0, k, hash),
        };
        let next = (next.expect("room"), model);
        if stays {
            heap.release(other.0).expect("live");
            other = next;
        } else {
            other = std::mem::replace(&mut held, next);
        }
        assert_eq!(
            get_by(&heap, if stays { other.0 } else { held.0 }, k, hash).map(Value::bits),
            set.then_some(v.bits()),
            "{step}"
        );
        if step % 100 != 0 {
            continue;
        }
        let roots = [held.0, other.0].map(Value::cell);
        assert_eq!(heap.audit(roots.into_iter()), Ok(()), "{step}");
        for (map, model) in [&held, &other] {
            well_shaped(&heap, *map, hash);
            for (i, want) in model.iter().enumerate() {
                let got = get_by(&heap, *map, small(i as i64), hash);
                let want = want.map(|step: u64| small(step as i64).bits());
                assert_eq!(got.map(Value::bits), want, "{step} {i}");
            }
        }
    }
    for (map, _) in [held, other] {
        heap.release(map).expect("live");
    }
    assert_eq!(heap.live(), 0);
}

#[test]
fn a_small_map_of_two_versions_lasts() {
    two_versions(hash::hash, 20, 100_000);
    two_versions(hash::hash, 60, 100_000);
    // Two keys to a slot, so that entries go down and come up.
    two_versions(|heap, v| bits_of(heap, v) << 4, 12, 100_000);
}

/// A map that has no entries asks for no hash, and says so at once.
#[test]
fn an_empty_map_hashes_no_key() {
    let mut heap = Heap::default();
    let none: Hasher = |_, _| panic!("a hash of a key of no map");
    let map = empty(&mut heap).expect("room");
    let made = heap.made();
    assert!(get_by(&heap, map, small(1), none).is_none());
    assert_eq!(delete_by(&mut heap, map, small(1), none), Ok(None));
    assert_eq!(delete_given(&mut heap, map, small(1), none), Ok(map));
    assert_eq!((heap.made(), size(&heap, map)), (made, 0));
    assert!(entries(&heap, map).is_empty());
    heap.release(map).expect("live");
    assert_eq!(heap.live(), 0);
}

/// A map whose last entry goes keeps its cell when that is a small one and nothing else holds it.
/// A bigger one is freed, so a map that had many entries takes no more than a new one. An empty
/// map is the same one whatever its cell has room for, and what it is given next goes where it is.
#[test]
fn a_map_that_is_emptied_is_an_empty_map() {
    let mut heap = Heap::default();
    let fresh = empty(&mut heap).expect("room");
    for n in [1, 2, 3, 40] {
        let mut map = empty(&mut heap).expect("room");
        for k in 0..n {
            let v = Value::cell(heap.tuple(&[small(k)]).expect("room"));
            map = set_given(&mut heap, map, small(k), v, bits_of).expect("room");
        }
        for k in 1..n {
            map = delete_given(&mut heap, map, small(k), bits_of).expect("room");
            well_shaped(&heap, map, bits_of);
        }
        // With one left, a copy of it is empty, and it is as it was.
        let copy = delete_held(&mut heap, map, small(0), bits_of).expect("room");
        assert_eq!((size(&heap, copy), size(&heap, map)), (0, 1));
        let (made, live) = (heap.made(), heap.live());
        let all = delete_given(&mut heap, map, small(0), bits_of).expect("room");
        let moved = usize::from(n > 1);
        assert_eq!((all == map, heap.made()), (n == 1, made + moved));
        // The value that went was a cell.
        assert_eq!(heap.live(), live - 1);
        assert_eq!(heap.data(all).len(), heap.data(fresh).len());
        for of in [copy, all] {
            well_shaped(&heap, of, bits_of);
            let values = [of, fresh].map(Value::cell);
            assert!(eq::equal(&heap, values[0], values[1]));
            let [a, b] = values.map(|v| hash::hash(&heap, v));
            assert_eq!(a, b);
            let made = heap.made();
            let one = set_given(&mut heap, of, small(5), small(6), bits_of).expect("room");
            assert_eq!((one, heap.made()), (of, made));
            assert_eq!(size(&heap, one), 1);
            heap.release(one).expect("live");
        }
    }
    // A cell keeps its place with as many words to spare as a new node may have, and no more.
    for spare in 0..60 {
        let mut words = vec![1, small(0).bits(), small(0).bits()];
        words.resize(3 + spare, Value::NIL.bits());
        words.push(small(1).bits());
        let map = heap.make(Kind::Map, &words).expect("room");
        let none = delete_given(&mut heap, map, small(0), bits_of).expect("room");
        assert_eq!(none == map, spare + 2 <= ROOM, "{spare}");
        well_shaped(&heap, none, bits_of);
        heap.release(none).expect("live");
    }
    // With no room for a new cell it keeps the one it has.
    let mut full = Heap::default();
    let mut words = vec![1, small(0).bits(), small(0).bits()];
    words.resize(NODE_MAX, Value::NIL.bits());
    words.push(small(1).bits());
    let map = full.make(Kind::Map, &words).expect("room");
    let limit = full.words_used();
    full.limit_to(limit);
    let none = delete_given(&mut full, map, small(0), bits_of);
    assert_eq!((none, size(&full, map)), (Ok(map), 0));
    assert_eq!(full.data(map).len(), words.len());
    well_shaped(&full, map, bits_of);
    assert_eq!(full.audit([Value::cell(map)].into_iter()), Ok(()));
    // An entry put in one that stays is a map of that and no more.
    let one = set_by(&mut heap, fresh, small(5), small(6), bits_of).expect("room");
    assert_eq!((Sole::spare(&heap, one), size(&heap, fresh)), (0, 0));
    well_shaped(&heap, one, bits_of);
    heap.release(one).expect("live");
    heap.release(fresh).expect("live");
    assert_eq!(heap.live(), 0);
}

/// A lone entry goes up through every level into the map, which moves to a bigger cell where it has
/// no room for it, past nodes that are the edit's own and past ones that are held from some level
/// down.
#[test]
fn a_lone_entry_goes_up_into_the_map() {
    // Two that part at the last level, or never, and others with a place of their own in the map.
    let far: Hasher = |heap, v| match bits_of(heap, v) {
        n @ 0..2 => n << 60,
        n => n,
    };
    let same: Hasher = |heap, v| match bits_of(heap, v) {
        0..2 => 0,
        n => n,
    };
    for hash in [far, same] {
        for (others, tight) in [0, 1, 2, 9, 30]
            .into_iter()
            .flat_map(|n| [(n, false), (n, true)])
        {
            // How many cells of the path are the edit's own, when not all are.
            for own in [None, Some(1), Some(2), Some(6), Some(10)] {
                let what = format!("{others} {tight} {own:?}");
                let mut heap = Heap::default();
                let mut map = empty_of(&mut heap, tight);
                let keys = std::iter::once(0).chain(2..2 + others).chain([1]);
                let mut model = Vec::new();
                for k in keys.map(small) {
                    let v = Value::cell(heap.tuple(&[k]).expect("room"));
                    model.push((k, v));
                    let next = if tight {
                        let next = set_by(&mut heap, map, k, v, hash).expect("room");
                        heap.release(map).expect("live");
                        next
                    } else {
                        set_given(&mut heap, map, k, v, hash).expect("room")
                    };
                    map = next;
                }
                let holder = own.map(|own| match own {
                    // A map of the same nodes.
                    1 => {
                        let words = heap.data(map).to_vec();
                        heap.own_all(&words[1..]).expect("live");
                        heap.make(Kind::Map, &words).expect("room")
                    }
                    // A key that leaves the path in the last cell that is not shared.
                    _ => {
                        let aside = small(1 << (BITS as usize * (own - 1)));
                        let of = set_by(&mut heap, map, aside, Value::NIL, hash).expect("room");
                        delete_given(&mut heap, of, aside, hash).expect("room")
                    }
                });
                let path = &mut Path::of(Of::Sole(Sole::of(&heap, map).expect("one holder")));
                let gone = small(1);
                down(&heap, path, (gone, false), hash(&heap, gone)).expect("live");
                assert!(path.len >= DEEPEST, "{what}");
                assert_eq!(path.alone, own.unwrap_or(path.len), "{what}");
                let next = delete_given(&mut heap, map, gone, hash).expect("room");
                assert_eq!(next != map, tight, "{what}");
                well_shaped(&heap, next, hash);
                assert_eq!(size(&heap, next), model.len() as u64 - 1, "{what}");
                for (k, v) in &model {
                    let want = (k.small_int() != Some(1)).then(|| v.bits());
                    let got = get_by(&heap, next, *k, hash).map(Value::bits);
                    assert_eq!(got, want, "{what}");
                }
                let roots = [Some(next), holder].into_iter().flatten();
                assert_eq!(heap.audit(roots.map(Value::cell)), Ok(()), "{what}");
                if let Some(holder) = holder {
                    well_shaped(&heap, holder, hash);
                    assert_eq!(size(&heap, holder), model.len() as u64, "{what}");
                    for (k, v) in &model {
                        let got = get_by(&heap, holder, *k, hash).map(Value::bits);
                        assert_eq!(got, Some(v.bits()), "{what}");
                    }
                    heap.release(holder).expect("live");
                }
                heap.release(next).expect("live");
                assert_eq!(heap.live(), 0, "{what}");
            }
        }
    }
}

/// `cell` in a register that the running instruction takes.
fn given(cell: Cell) -> Given {
    let mut stack = vec![Value::NIL; WINDOW];
    stack[usize::from(FIRST.0)] = Value::cell(cell);
    let win = window(&mut stack, 0).expect("a window");
    win.given(Taken(FIRST))
}

/// How often each thing was in the slot of a key: its entry, nothing with room, nothing with none or
/// another's, and a cell that something else holds on the way.
#[derive(Debug, Default)]
struct Seen([usize; 4]);

/// [`set_given`] of a key that is a small Int, as [`reach`] lets it be done.
fn set_near(heap: &mut Heap, map: Cell, key: Value, value: Value, seen: &mut Seen) -> Cell {
    let (map, what) = match reach(heap, &given(map), key) {
        Some(Reached::Own(own)) => {
            let word = own.value(heap).expect("a value");
            let old = std::mem::replace(word, value.bits());
            release(heap, Value::from_bits(old));
            (map, 0)
        }
        Some(Reached::Free(free)) => (free.fill(heap, key, value), 1),
        Some(Reached::Crowded(crowded)) => (crowded.fill(heap, key, value).expect("room"), 2),
        None => {
            let next = set_given(heap, map, key, value, hash::hash);
            (next.expect("room"), 3)
        }
    };
    seen.0[what] += 1;
    map
}

/// What [`get_near`] finds, when it says.
fn got_near(heap: &Heap, map: Cell, key: Value) -> Option<Option<u64>> {
    match get_near(heap, Value::cell(map), key) {
        Near::Found(v) => Some(Some(v.bits())),
        Near::Missing => Some(None),
        Near::Other => None,
    }
}

/// A map of small Ints that is set where a key's slot is is the map that it would be, and what it has
/// and has not is found there. One that something else holds, or any cell of it, is as it was.
#[test]
fn small_int_keys_are_set_and_found_near() {
    let mut seen = Seen::default();
    for (keys, steps) in [(3, 200), (40, 1500), (700, 6000), (40_000, 9000)] {
        let mut heap = Heap::default();
        let mut rng = Lcg(keys);
        let mut model = std::collections::BTreeMap::new();
        let mut map = empty(&mut heap).expect("room");
        let mut other = empty(&mut heap).expect("room");
        let mut held: Vec<(Cell, Vec<(i64, u64)>)> = Vec::new();
        for step in 0..steps {
            let k = i64::try_from(rng.below(keys)).expect("small") - 7;
            let key = small(k * 1_000_003);
            if rng.below(4) == 0 {
                model.remove(&k);
                map = delete_given(&mut heap, map, key, hash::hash).expect("room");
                other = delete_given(&mut heap, other, key, hash::hash).expect("room");
            } else {
                // Some are cells, which each map has a reference to.
                let v = match rng.below(2) {
                    0 => small(i64::from(step)),
                    _ => Value::cell(heap.string(format!("v{step}").as_bytes()).expect("room")),
                };
                heap.own(v).expect("live");
                model.insert(k, v.bits());
                map = set_near(&mut heap, map, key, v, &mut seen);
                other = set_given(&mut heap, other, key, v, hash::hash).expect("room");
            }
            let want = model.get(&k).copied();
            assert_eq!(got_near(&heap, map, key), Some(want), "{keys} {step}");
            if step % (steps / 20) == 0 {
                assert!(eq::equal(&heap, Value::cell(map), Value::cell(other)));
                assert_eq!(entries(&heap, map).len(), model.len());
                well_shaped(&heap, map, hash::hash);
                for k in -9..i64::try_from(keys.min(800)).expect("small") {
                    let found = got_near(&heap, map, small(k * 1_000_003));
                    assert_eq!(found, Some(model.get(&k).copied()), "{keys} {step} {k}");
                }
                let was = model.iter().map(|(k, v)| (*k, *v)).collect();
                heap.share(map).expect("live");
                held.push((map, was));
            }
        }
        let roots: Vec<Value> = held
            .iter()
            .map(|(map, _)| *map)
            .chain([map, other])
            .map(Value::cell)
            .collect();
        assert_eq!(heap.audit(roots.into_iter()), Ok(()));
        for (map, was) in held {
            for (k, v) in was {
                let found = got_near(&heap, map, small(k * 1_000_003));
                assert_eq!(found, Some(Some(v)));
            }
            heap.release(map).expect("live");
        }
        heap.release(map).expect("live");
        heap.release(other).expect("live");
        assert_eq!(heap.live(), 0);
    }
    assert!(seen.0.iter().all(|n| *n > 50), "{seen:?}");
}

/// What is no small Int, no map or a collision is for others to look for.
#[test]
fn other_keys_are_not_found_near() {
    let mut heap = Heap::default();
    let map = empty(&mut heap).expect("room");
    let map = set(&mut heap, map, small(5), small(6)).expect("room");
    let text = key(&mut heap, 1);
    let big = crate::bigint::int(&mut heap, 1u64 << 60).expect("room");
    for k in [text, big, Value::NIL, Value::float(5.0), Value::bool(true)] {
        assert_eq!(got_near(&heap, map, k), None, "{k:?}");
        assert!(reach(&heap, &given(map), k).is_none());
    }
    for v in [Value::NIL, small(5), text] {
        assert!(matches!(get_near(&heap, v, small(5)), Near::Other));
    }
    let gone = empty(&mut heap).expect("room");
    heap.release(gone).expect("live");
    assert_eq!(got_near(&heap, gone, small(5)), None);
    assert!(reach(&heap, &given(gone), small(5)).is_none());
    // A child that is none of a map's nodes, which is what the last is of keys that clash.
    let hash = hash::number(5);
    let words = [
        u64::from(bit(hash, 0)) << 32,
        text.bits(),
        Value::ZERO.bits(),
    ];
    let clash = heap.make(Kind::Map, &words).expect("room");
    assert_eq!(got_near(&heap, clash, small(5)), None);
    assert!(reach(&heap, &given(clash), small(5)).is_none());
}

/// A set that there is no room for, where another key has the slot or the node is full, gives its value up.
/// The map is whole, and has what it had but for a key whose slot it was.
#[test]
fn a_crowded_slot_with_no_room_gives_the_value_up() {
    let (mut full, mut others) = (0, 0);
    for keys in 0..200 {
        let mut heap = Heap::default();
        let mut map = empty(&mut heap).expect("room");
        for n in 0..keys {
            map = set_given(&mut heap, map, small(n), small(n), hash::hash).expect("room");
        }
        let Some(Reached::Crowded(crowded)) = reach(&heap, &given(map), small(keys)) else {
            continue;
        };
        let v = Value::cell(heap.string(b"a value").expect("room"));
        heap.own(v).expect("live");
        heap.limit_to(0);
        let put = crowded.fill(&mut heap, small(keys), v);
        if put.is_ok() {
            // There was a freed cell for it.
            continue;
        }
        assert_eq!(put, Err(Fault::Full));
        assert_eq!(heap.held_by(v.as_cell().expect("a cell")), Some(1));
        assert_eq!(heap.audit([Value::cell(map), v].into_iter()), Ok(()));
        let left = (0..keys).filter(|n| get(&heap, map, small(*n)).is_some());
        match keys - i64::try_from(left.count()).expect("a few") {
            0 => full += 1,
            1 => others += 1,
            more => panic!("{more} of {keys}"),
        }
    }
    assert!(full > 5 && others > 5, "{full} {others}");
}
