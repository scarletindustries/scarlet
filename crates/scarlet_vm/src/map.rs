//! A map is a persistent hash array mapped trie in the process's heap. It
//! takes the CHAMP form (Steindorfer & Vinju, 2015), which Scala's and
//! Kotlin's immutable maps use.
//!
//! ```text
//!   map [ which slots hold an entry | which a child ]  32 slots
//!       [ key value  key value ... ][ child child ... ][ size ]
//!                                      |
//!                    node ...          the next 5 bits of the hash
//!                                      pick the slot, one level down
//!
//!   collision [ hash | key value  key value ... ]
//! ```
//!
//! A map is the top node of its trie, with one word more that says how many
//! entries there are in all of it. A key's hash (`hash.rs`) picks its slot. Its
//! lowest 5 bits pick the slot in the map, the next 5 pick it one level down,
//! and so on. An entry sits in the first node where no other key shares its
//! slot, so a map of a million entries is about 4 levels deep. When the bits run
//! out, keys whose whole 64-bit hashes are equal share a collision cell, which is
//! a plain list.
//!
//! `set` and `delete` build new nodes along the one path to the key and share
//! every other node with the map they came from, which stays as it was. A node
//! shared this way holds one more reference.
//!
//! An instruction that was given the last reference to a map edits that map
//! instead ([`Sole`]). Each node on the path that has one holder is changed where
//! it is, or its words move to a bigger one. From the first node on the way that
//! something else holds, the path is copied.
//!
//! So an edit first goes down such a map by itself ([`down_alone`]). When every cell on
//! the way has one holder it is done at the last, which is most edits. Otherwise it goes
//! down again and keeps the path ([`Path`]), changes or copies the last cell, and goes up
//! to the first cell that is its own, which takes what was made below. Where words move,
//! [`reshape`] moves them inside a cell and changes no count, [`moved`] takes them to
//! another and frees the first, and [`copied`] and [`with_word`] add a reference to each
//! value that is in both then.
//!
//! A key that is a small Int is looked for with no calls ([`get_near`]), and so is its slot for a
//! set ([`reach`]).
//!
//! An edit that finds no room in the heap has given up what it was handed and
//! freed what it made. A map it was to change in place may then lack an entry that
//! was to move to another node.
//!
//! What CHAMP adds to the older trie is that its shape depends only on what
//! the map holds, never on the order it was built in. A delete that leaves a
//! node with one entry moves that entry up into the node above, where an
//! insert would have put it. So two equal maps have the same nodes, and
//! `==`, the hash and the order entries come out in all follow from that.
//!
//! This is the layout, in words after each cell's header:
//!
//! - A node holds the two 32-bit slot masks in one word, with the entry mask
//!   low. Then come each entry's key and value, then each child, both in
//!   slot order, and then the words it has to spare, which hold `Nil`.
//! - A map is a node whose last word is its size, as a small Int.
//! - A collision holds the keys' shared hash, then each entry's key and value.

use crate::eq;
use crate::frame::Given;
use crate::hash;
use crate::heap::{Cell, DeadCell, Fault, Heap, Kind};
use crate::value::Value;
use crate::word::{high_u32, low_byte, low_u32};

/// A node's or collision's words, for building a new cell from. A node's
/// never spill to the heap. A long collision's can.
type Words = smallvec::SmallVec<[u64; NODE_MAX + 1]>;

/// The most words a node can use: its mask and 32 slots of two words. No node's
/// cell is bigger, but for the size of a map, so none is ever a long cell.
const NODE_MAX: usize = 65;
/// The most spare words a new node is given, so the next few entries fit where it
/// is. Two entries' worth.
const ROOM: usize = 4;

/// What places a key. It is always [`hash::hash`], except in tests, which
/// pass a poor one to reach the paths a good one almost never takes.
type Hasher = fn(&Heap, Value) -> u64;

/// Bits of the hash each level takes, which is `log2` of the 32 slots.
const BITS: u32 = 5;
/// The first shift with none of a 64-bit hash left.
const END: u32 = 64;
/// The shift of what is below the last node, which is a collision cell.
const LAST: u32 = 65;

/// A new empty map, with room for an entry.
pub(crate) fn empty(heap: &mut Heap) -> Result<Cell, Fault> {
    let nil = Value::NIL.bits();
    heap.make(Kind::Map, &[0, nil, nil, Value::ZERO.bits()])
}

/// How many entries `map` holds, as a small Int.
pub(crate) fn size(heap: &Heap, map: Cell) -> Value {
    Value::from_bits(size_in(heap.data(map)))
}

/// The word of the size of the map whose words are `d`.
fn size_in(d: &[u64]) -> u64 {
    d.last().copied().unwrap_or(Value::ZERO.bits())
}

/// Whether the words `d` have room for a map's masks and entries and end with a size.
pub(crate) fn audit(d: &[u64]) -> bool {
    let size = Value::from_bits(size_in(d)).small_int();
    matches!(size, Some(0..)) && Used::of(d).len() <= room(d.len(), true)
}

/// The word of the size of that map when it has `more` entries.
fn resized_word(d: &[u64], more: i64) -> u64 {
    Value::from_bits(size_in(d)).moved(more).bits()
}

fn word(d: &[u64], i: usize) -> Value {
    Value::from_bits(d.get(i).copied().unwrap_or(Value::NIL.bits()))
}

/// The slot `hash` takes at `shift`.
fn slot(hash: u64, shift: u32) -> u32 {
    (hash.checked_shr(shift).unwrap_or(0) & 0x1F) as u32
}

fn bit(hash: u64, shift: u32) -> u32 {
    1 << slot(hash, shift)
}

/// Where the one set bit `bit` of `mask` goes among the ones `mask` sets.
/// `bit` is never 0, so the bits below it are exact.
fn index(mask: u32, bit: u32) -> usize {
    (mask & bit.saturating_sub(1)).count_ones() as usize
}

/// The shift one level down.
fn deeper(shift: u32) -> u32 {
    shift.saturating_add(BITS)
}

// Where things are in a node's or a collision's words: entry `i`'s key and
// value, the words of the whole entry, and child `i` after `entries` entries.
// A cell has at most `MAX_CELL_WORDS` words, so for anything it holds these
// are exact. One that saturates is past every cell's end, and reads as not
// there.

fn key_at(i: usize) -> usize {
    i.saturating_mul(2).saturating_add(1)
}

fn value_at(i: usize) -> usize {
    key_at(i).saturating_add(1)
}

fn entry_words(i: usize) -> std::ops::Range<usize> {
    key_at(i)..key_at(i).saturating_add(2)
}

fn child_at(entries: usize, i: usize) -> usize {
    key_at(entries).saturating_add(i)
}

/// What a new cell of a trie is.
#[derive(Clone, Copy)]
enum New {
    /// A map, which is the top node, and the word of its size.
    Map(u64),
    Node,
    Collision,
}

impl New {
    fn kind(self) -> Kind {
        match self {
            New::Map(_) => Kind::Map,
            New::Node => Kind::MapNode,
            New::Collision => Kind::MapCollision,
        }
    }

    fn is_map(self) -> bool {
        match self {
            New::Map(_) => true,
            New::Node | New::Collision => false,
        }
    }

    /// Put its size behind `words`, when it is a map.
    #[inline(always)]
    fn finish(self, words: &mut Words) {
        match self {
            New::Map(size) => words.push(size),
            New::Node | New::Collision => {}
        }
    }
}

/// How many words there are for a node to use in the `words` of a cell, which is a map's when
/// it is the `top` one.
#[inline(always)]
fn room(words: usize, top: bool) -> usize {
    words.saturating_sub(usize::from(top))
}

/// A node's entries and children, read out, each in slot order. Reading them
/// adds no reference.
struct Node {
    entries: Vec<(Value, Value)>,
    children: Vec<Value>,
}

fn node(heap: &Heap, cell: Cell) -> Node {
    let d = heap.data(cell);
    let used = Used::of(d);
    let n = used.entries.count_ones() as usize;
    Node {
        entries: (0..n)
            .map(|i| (word(d, key_at(i)), word(d, value_at(i))))
            .collect(),
        children: (0..used.children.count_ones() as usize)
            .map(|i| word(d, child_at(n, i)))
            .collect(),
    }
}

/// A collision cell's hash and entries. Reading them adds no reference.
fn collision(heap: &Heap, cell: Cell) -> (u64, Vec<(Value, Value)>) {
    let d = heap.data(cell);
    let n = d.len().saturating_sub(1) / 2;
    let entries = (0..n)
        .map(|i| (word(d, key_at(i)), word(d, value_at(i))))
        .collect();
    (d.first().copied().unwrap_or(0), entries)
}

fn is_collision(heap: &Heap, cell: Cell) -> bool {
    heap.is(cell, Kind::MapCollision)
}

/// A cell of `kind` holding `words`, the first of which is no value. The references
/// in the others pass to it, and are given up when there is no room for it.
#[inline(always)]
fn made(heap: &mut Heap, kind: Kind, words: &[u64]) -> Result<Cell, Fault> {
    heap.make(kind, words)
        .map_err(|why| refused(heap, words.get(1..).unwrap_or_default(), why))
}

/// `why`, with the references in `words` given up.
#[cold]
#[inline(never)]
fn refused(heap: &mut Heap, words: &[u64], why: Fault) -> Fault {
    match words.iter().try_for_each(|w| release(heap, *w)) {
        Ok(()) => why,
        Err(dead) => dead.into(),
    }
}

/// Whether two keys are `==`. Two small Ints are when they are the same word, so
/// for those the words alone decide, without a walk.
fn same_key(heap: &Heap, a: Value, b: Value) -> bool {
    a.bits() == b.bits() || (a.both_small(b).is_none() && eq::equal(heap, a, b))
}

fn release(heap: &mut Heap, w: u64) -> Result<(), DeadCell> {
    match Value::from_bits(w).as_cell() {
        Some(cell) => heap.release(cell),
        None => Ok(()),
    }
}

/// Entry `i` of the words of a node or a collision cell.
#[inline(always)]
fn entry_of(d: &[u64], i: usize) -> (Value, Value) {
    (word(d, key_at(i)), word(d, value_at(i)))
}

/// Which entry of collision cell `cell` is `key`'s.
fn entry_in(heap: &Heap, cell: Cell, key: Value) -> Option<usize> {
    let d = heap.data(cell);
    (0..d.len() / 2).find(|&i| same_key(heap, word(d, key_at(i)), key))
}

fn release_entry(heap: &mut Heap, (k, v): (Value, Value)) -> Result<(), DeadCell> {
    release(heap, k.bits())?;
    release(heap, v.bits())
}

/// Which of a node's 32 slots hold an entry and which hold a child, with one
/// bit per slot. A slot holds one, the other or neither.
#[derive(Clone, Copy)]
struct Used {
    entries: u32,
    children: u32,
}

impl Used {
    /// The slots node words `d` use.
    fn of(d: &[u64]) -> Used {
        Used::of_word(d.first().copied().unwrap_or(0))
    }

    /// The slots that a node's first word `m` says.
    fn of_word(m: u64) -> Used {
        Used {
            entries: low_u32(m),
            children: high_u32(m),
        }
    }

    /// How many words a node using these slots holds, its mask among them.
    /// A node's cell may have room past that, holding `Nil`.
    fn len(self) -> usize {
        let e = self.entries.count_ones() as usize;
        let c = self.children.count_ones() as usize;
        e.saturating_mul(2).saturating_add(c).saturating_add(1)
    }

    /// How many words a new node using these slots has: what it needs and `spare` more, or
    /// as many of those as it may have.
    fn len_with(self, spare: usize) -> usize {
        let room = spare.min(ROOM);
        self.len().saturating_add(room).min(NODE_MAX)
    }

    /// Which word of the node names the child in slot `bit`, or would.
    #[inline(always)]
    fn child_at(self, bit: u32) -> usize {
        let entries = self.entries.count_ones() as usize;
        child_at(entries, index(self.children, bit))
    }

    fn with_entry(self, bit: u32) -> Used {
        Used {
            entries: self.entries | bit,
            ..self
        }
    }

    fn without_entry(self, bit: u32) -> Used {
        Used {
            entries: self.entries & !bit,
            ..self
        }
    }

    /// The slots when `child` takes the place of entry `i`, which is in slot `bit`, and what
    /// that does to the words.
    #[inline(always)]
    fn entry_down(self, bit: u32, i: usize, child: Cell) -> (Used, Edit<1>) {
        let after = Used {
            entries: self.entries & !bit,
            children: self.children | bit,
        };
        let edit = Edit {
            cut: entry_words(i),
            at: self.child_at(bit),
            put: [Value::cell(child).bits()],
        };
        (after, edit)
    }

    /// As a node's first word.
    fn word(self) -> u64 {
        u64::from(self.entries) | u64::from(self.children) << 32
    }
}

/// The value `key` is bound to in `map`, or `None`. Reading it adds no
/// reference.
pub(crate) fn get(heap: &Heap, map: Cell, key: Value) -> Option<Value> {
    get_by(heap, map, key, hash::hash)
}

fn get_by(heap: &Heap, map: Cell, key: Value, hash: Hasher) -> Option<Value> {
    let d = any_in(heap, map)?;
    let h = hash(heap, key);
    find(heap, d, key, h)
}

/// What a search that makes no calls came to.
pub(crate) enum Near {
    Found(Value),
    /// The map has no such key.
    Missing,
    /// It is for [`get`] to say.
    Other,
}

/// [`get`] of a key that is a small Int, with no calls.
#[inline(always)]
pub(crate) fn get_near(heap: &Heap, map: Value, key: Value) -> Near {
    let (Some(map), Some(n)) = (map.as_cell(), key.small_int()) else {
        return Near::Other;
    };
    let h = hash::number(n);
    let mut found = heap.short_of(map, Kind::Map);
    let mut shift = 0;
    while let Some(d) = found
        && let Some(masks) = d.first()
    {
        let used = Used::of_word(*masks);
        let b = bit(h, shift);
        if used.entries & b != 0 {
            let i = index(used.entries, b);
            // A small Int is the only key with its word.
            return match d.get(entry_words(i)) {
                Some([k, v]) if *k == key.bits() => Near::Found(Value::from_bits(*v)),
                Some(_) => Near::Missing,
                None => Near::Other,
            };
        }
        if used.children & b == 0 {
            return Near::Missing;
        }
        let Some(child) = word(d, used.child_at(b)).as_cell() else {
            return Near::Other;
        };
        found = heap.short_of(child, Kind::MapNode);
        shift = deeper(shift);
    }
    Near::Other
}

/// What is in a key's slot, in a map that nothing else holds any of the way down to. Each says where
/// that is, and can be used once, to set the key there.
pub(crate) enum Reached {
    Own(Own),
    Free(Free),
    Crowded(Crowded),
}

/// The slot has the key's entry.
pub(crate) struct Own {
    node: Cell,
    /// Which of the node's entries it is.
    i: usize,
}

/// The slot has nothing, and its node has room for an entry.
pub(crate) struct Free {
    map: Cell,
    node: Cell,
    used: Used,
    bit: u32,
}

/// The slot has another key's entry, or it has nothing and its node has no room.
pub(crate) struct Crowded {
    map: Cell,
    node: Cell,
    /// What places keys in the node.
    shift: u32,
}

/// The slot of `key`, which is a small Int, in the map `given`, with no calls. It is `None` when
/// something else holds a cell on the way.
#[inline(always)]
pub(crate) fn reach(heap: &Heap, given: &Given, key: Value) -> Option<Reached> {
    let h = hash::number(key.small_int()?);
    let map = given.value().as_cell()?;
    let mut d = heap.alone_of(map, Kind::Map)?;
    let (mut node, mut shift) = (map, 0);
    loop {
        let (used, bit) = (Used::of_word(*d.first()?), bit(h, shift));
        let crowded = Crowded { map, node, shift };
        if used.entries & bit != 0 {
            let i = index(used.entries, bit);
            // A small Int is the only key with its word.
            return Some(match *d.get(key_at(i))? == key.bits() {
                true => Reached::Own(Own { node, i }),
                false => Reached::Crowded(crowded),
            });
        }
        if used.children & bit == 0 {
            let fits = used.len().wrapping_add(2) <= room(d.len(), shift == 0);
            return Some(match fits {
                true => Reached::Free(Free {
                    map,
                    node,
                    used,
                    bit,
                }),
                false => Reached::Crowded(crowded),
            });
        }
        node = word(d, used.child_at(bit)).as_cell()?;
        d = heap.alone_of(node, Kind::MapNode)?;
        shift = deeper(shift);
    }
}

impl Own {
    /// The word of the key's value.
    #[inline(always)]
    pub(crate) fn value(self, heap: &mut Heap) -> Option<&mut u64> {
        heap.word_mut(self.node, value_at(self.i))
    }
}

impl Free {
    /// Bind `key`, which is the one that was looked for, to `value`, whose reference passes to the map.
    /// This gives the map.
    #[inline(always)]
    pub(crate) fn fill(self, heap: &mut Heap, key: Value, value: Value) -> Cell {
        let Free {
            map,
            node,
            used,
            bit,
        } = self;
        let at = key_at(index(used.entries, bit));
        let edit = Edit {
            cut: at..at,
            at,
            put: [key.bits(), value.bits()],
        };
        reshape_to(heap.data_mut(node), used, used.with_entry(bit), &edit);
        resized(heap, map, 1)
    }
}

impl Crowded {
    /// Bind `key`, which is the one that was looked for, to `value`. This is [`Sole::set`] from where
    /// the search ended.
    #[inline(always)]
    pub(crate) fn fill(self, heap: &mut Heap, key: Value, value: Value) -> Result<Cell, Fault> {
        let hash = hash::hash(heap, key);
        let put = Put { key, value, hash };
        let mut spot = Spot {
            cell: self.node,
            above: self.map,
            word: 0,
            shift: self.shift,
        };
        let (used, here) = (Used::of(heap.data(self.node)), bit(hash, self.shift));
        if used.entries & here != 0 {
            let found = Found::Entry {
                used,
                bit: here,
                i: index(used.entries, here),
                same: false,
            };
            return set_in_place(heap, Sole(self.map), spot, found, &put, hash::hash);
        }
        // The node will be another cell, and the one above has to name that.
        let mut shift = 0;
        while shift < self.shift {
            let d = heap.data(spot.above);
            spot.word = Used::of(d).child_at(bit(hash, shift));
            shift = deeper(shift);
            if shift < self.shift {
                spot.above = word(d, spot.word).as_cell().ok_or(Fault::DeadCell)?;
            }
        }
        let found = Found::Free { used, bit: here };
        set_in_place(heap, Sole(self.map), spot, found, &put, hash::hash)
    }
}

/// The words of `map`, when it has an entry. One that has none is asked for no key's hash.
#[inline(always)]
fn any_in(heap: &Heap, map: Cell) -> Option<&[u64]> {
    let d = heap.data(map);
    (d.first() != Some(&0)).then_some(d)
}

/// [`get`] from the map whose words are `d`, of a key whose hash is `h`.
#[inline(always)]
fn find<'h>(heap: &'h Heap, mut d: &'h [u64], key: Value, h: u64) -> Option<Value> {
    let mut shift = 0;
    loop {
        let used = Used::of(d);
        let b = bit(h, shift);
        if used.entries & b != 0 {
            let i = index(used.entries, b);
            return same_key(heap, word(d, key_at(i)), key).then(|| word(d, value_at(i)));
        }
        if used.children & b == 0 {
            return None;
        }
        let at = word(d, used.child_at(b)).as_cell()?;
        let (collision, words) = heap.is_with_data(at, Kind::MapCollision);
        d = words;
        if collision {
            return (0..d.len() / 2)
                .find(|&i| same_key(heap, word(d, key_at(i)), key))
                .map(|i| word(d, value_at(i)));
        }
        shift = deeper(shift);
    }
}

/// What a set puts in a map. The references of the key and the value pass to it.
#[derive(Clone, Copy)]
struct Put {
    key: Value,
    value: Value,
    /// The key's.
    hash: u64,
}

impl Put {
    /// The entry, placed before word `at`.
    #[inline(always)]
    fn at(&self, at: usize) -> Edit<2> {
        Edit {
            cut: at..at,
            at,
            put: [self.key.bits(), self.value.bits()],
        }
    }

    /// A map with nothing else in it.
    fn alone(&self, heap: &mut Heap) -> Result<Cell, Fault> {
        let used = Used {
            entries: bit(self.hash, 0),
            children: 0,
        };
        let words = [
            used.word(),
            self.key.bits(),
            self.value.bits(),
            resized_word(&[], 1),
        ];
        made(heap, Kind::Map, &words)
    }
}

/// A map that an instruction was given the last reference to, so nothing else can see
/// what is done to it. Outside this file only [`sole`] makes one, and a map is edited in place
/// only through one, or through what [`reach`] found in such a map.
pub(crate) struct Sole(Cell);

/// `given`, when it is a map that nothing else holds.
#[inline(always)]
pub(crate) fn sole(heap: &Heap, given: &Given) -> Option<Sole> {
    Sole::of_cell(heap, given.value().as_cell()?)
}

impl Sole {
    #[inline(always)]
    fn of_cell(heap: &Heap, cell: Cell) -> Option<Sole> {
        heap.is_alone(cell, Kind::Map).then_some(Sole(cell))
    }

    /// Bind `key` to `value` in it. Their references pass to it. What this gives is the map,
    /// which may have moved to a bigger cell.
    #[inline(always)]
    pub(crate) fn set(self, heap: &mut Heap, key: Value, value: Value) -> Result<Cell, Fault> {
        self.set_by(heap, key, value, hash::hash)
    }

    #[inline(always)]
    fn set_by(
        self,
        heap: &mut Heap,
        key: Value,
        value: Value,
        hash: Hasher,
    ) -> Result<Cell, Fault> {
        let put = Put {
            hash: hash(heap, key),
            key,
            value,
        };
        match down_alone(heap, self.0, heap.data(self.0), key, put.hash) {
            Some((spot, end)) => set_in_place(heap, self, spot, end, &put, hash),
            None => set_copying(heap, Of::Sole(self), &put, hash),
        }
    }

    /// Take `key` out of it. What this gives is the map, which may have moved to another
    /// cell. An entry that comes up out of a child takes a word more than the child did, and a
    /// map that nothing is left in does not keep a wide cell.
    #[inline(always)]
    pub(crate) fn delete(self, heap: &mut Heap, key: Value) -> Result<Cell, Fault> {
        self.delete_by(heap, key, hash::hash)
    }

    #[inline(always)]
    fn delete_by(self, heap: &mut Heap, key: Value, hash: Hasher) -> Result<Cell, Fault> {
        let map = self.0;
        let Some(d) = any_in(heap, map) else {
            return Ok(map);
        };
        let h = hash(heap, key);
        let found = down_alone(heap, map, d, key, h);
        let known = found.is_some();
        if let Some((spot, end)) = found {
            match end {
                Found::Free { .. } | Found::Entry { same: false, .. } | Found::Collision(None) => {
                    return Ok(map);
                }
                Found::Entry {
                    used,
                    bit,
                    i,
                    same: true,
                } => {
                    let after = used.without_entry(bit);
                    // It stays a node. Only a map is one with an entry or nothing.
                    let is_map = spot.shift == 0;
                    if is_map || after.children != 0 || after.entries.count_ones() > 1 {
                        let cell = spot.cell;
                        let entry = entry_of(heap.data(cell), i);
                        reshape_to(heap.data_mut(cell), used, after, &Edit::cut_entry(i));
                        resized(heap, map, -1);
                        release_entry(heap, entry)?;
                        return match after.word() {
                            0 => emptied(heap, map),
                            _ => Ok(map),
                        };
                    }
                }
                Found::Collision(Some(_)) => {}
            }
        }
        Ok(delete_on(heap, Of::Sole(self), (key, known), h)?.unwrap_or(map))
    }
}

/// `map` with `key` bound to `value`, whose references pass to it. The map is borrowed,
/// and the new one shares every node off the path to `key` with it.
pub(crate) fn set(heap: &mut Heap, map: Cell, key: Value, value: Value) -> Result<Cell, Fault> {
    set_by(heap, map, key, value, hash::hash)
}

fn set_by(
    heap: &mut Heap,
    map: Cell,
    key: Value,
    value: Value,
    hash: Hasher,
) -> Result<Cell, Fault> {
    let put = Put {
        hash: hash(heap, key),
        key,
        value,
    };
    if any_in(heap, map).is_none() {
        return put.alone(heap);
    }
    set_copying(heap, Of::Held(map), &put, hash)
}

/// `map` without `key`, or `None` when that is not in it. Both are borrowed, as the map
/// is in [`set`].
pub(crate) fn delete(heap: &mut Heap, map: Cell, key: Value) -> Result<Option<Cell>, Fault> {
    delete_by(heap, map, key, hash::hash)
}

fn delete_by(heap: &mut Heap, map: Cell, key: Value, hash: Hasher) -> Result<Option<Cell>, Fault> {
    let Some(d) = any_in(heap, map) else {
        return Ok(None);
    };
    let h = hash(heap, key);
    // A key that is not there is told without a path.
    if find(heap, d, key, h).is_none() {
        return Ok(None);
    }
    delete_on(heap, Of::Held(map), (key, true), h)
}

/// What a path starts at. One from a map that is the edit's alone goes on below it, because an
/// edit that ends in the map itself is done in place.
enum Of {
    Sole(Sole),
    Held(Cell),
}

/// How many nodes a path has before a collision cell: one for each five bits of a hash.
const DEEPEST: usize = 13;

/// The cells from a map down to where a key is, or would be.
struct Path {
    cells: [Cell; DEEPEST + 1],
    /// Which word of the cell above names each.
    words: [u8; DEEPEST + 1],
    len: usize,
    /// How many of them, from the map on, are the edit's alone. Each of those has one
    /// holder, which is the one above it, and the map is the instruction's. So nothing
    /// else can see what is done to them.
    alone: usize,
}

impl Path {
    #[inline(always)]
    fn of(of: Of) -> Path {
        let (map, alone) = match of {
            Of::Sole(Sole(map)) => (map, 1),
            Of::Held(map) => (map, 0),
        };
        Path {
            cells: [map; DEEPEST + 1],
            words: [0; DEEPEST + 1],
            len: 1,
            alone,
        }
    }

    /// Cell `i` of it is `cell`, which word `word` of the one above names.
    #[inline(always)]
    fn put(&mut self, i: usize, cell: Cell, word: u8) {
        if let (Some(c), Some(w)) = (self.cells.get_mut(i), self.words.get_mut(i)) {
            (*c, *w) = (cell, word);
        }
    }

    fn map(&self) -> Cell {
        let [map, ..] = self.cells;
        map
    }

    /// Cell `i` of it, and the word of the cell above that names it.
    #[inline(always)]
    fn step(&self, i: usize) -> Result<(Cell, usize), DeadCell> {
        match (self.cells.get(i), self.words.get(i)) {
            (Some(cell), Some(word)) => Ok((*cell, usize::from(*word))),
            _ => Err(DeadCell),
        }
    }

    /// Which cell is the last.
    fn last(&self) -> usize {
        self.len.wrapping_sub(1)
    }

    fn is_alone(&self, i: usize) -> bool {
        i < self.alone
    }

    /// What a copy of cell `i` of it is, when the map gets `more` entries.
    fn like(&self, heap: &Heap, i: usize, more: i64) -> New {
        match i {
            0 => New::Map(resized_word(heap.data(self.map()), more)),
            DEEPEST.. => New::Collision,
            _ => New::Node,
        }
    }
}

/// What is where a key is, or would be.
enum Found {
    /// The key's slot in the node holds nothing.
    Free { used: Used, bit: u32 },
    /// Entry `i` of the node is in the key's slot, and `same` is whether it is the key's.
    Entry {
        used: Used,
        bit: u32,
        i: usize,
        same: bool,
    },
    /// A collision cell, and which of its entries is the key's.
    Collision(Option<usize>),
}

/// Go from the map of `path` down to where `key` is, or would be. A key that is `known` to be
/// there is not asked for where only it can be.
#[inline(always)]
fn down(
    heap: &Heap,
    path: &mut Path,
    (key, known): (Value, bool),
    hash: u64,
) -> Result<Found, DeadCell> {
    // The path's two numbers are kept out of it on the way, where they cost nothing. Its map
    // has been counted among those that are the edit's alone, or never is.
    let mut cell = path.map();
    let mut d = heap.data(cell);
    let (mut len, mut alone) = (path.len, path.alone);
    let mut shift = 0;
    loop {
        // A freed cell has no words.
        let Some(masks) = d.first() else {
            return Err(DeadCell);
        };
        let used = Used::of_word(*masks);
        let bit = bit(hash, shift);
        if used.entries & bit != 0 {
            let i = index(used.entries, bit);
            let same = known || same_key(heap, word(d, key_at(i)), key);
            (path.len, path.alone) = (len, alone);
            return Ok(Found::Entry { used, bit, i, same });
        }
        if used.children & bit == 0 {
            (path.len, path.alone) = (len, alone);
            return Ok(Found::Free { used, bit });
        }
        let child = used.child_at(bit);
        cell = word(d, child).as_cell().ok_or(DeadCell)?;
        path.put(len, cell, low_byte(child as u64));
        shift = deeper(shift);
        if shift >= END {
            break;
        }
        let (one_holder, words) = heap.is_alone_with_data(cell, Kind::MapNode);
        d = words;
        if one_holder && alone == len {
            alone = alone.wrapping_add(1);
        }
        len = len.wrapping_add(1);
    }
    if heap.unique(cell)? && alone == len {
        alone = alone.wrapping_add(1);
    }
    (path.len, path.alone) = (len.wrapping_add(1), alone);
    Ok(Found::Collision(entry_in(heap, cell, key)))
}

/// Where a key is, or would be, in a map that nothing else holds any of the way down to.
struct Spot {
    cell: Cell,
    /// The cell above, and which word of it names `cell`, when `cell` is no map.
    above: Cell,
    word: usize,
    /// What places keys in `cell`. It is 0 in a map and in nothing else.
    shift: u32,
}

/// Go from `map`, which is the edit's alone and whose words are `d`, down to where `key` is, or
/// would be. It is `None` when something else holds a cell on the way.
#[inline(always)]
fn down_alone<'h>(
    heap: &'h Heap,
    map: Cell,
    mut d: &'h [u64],
    key: Value,
    hash: u64,
) -> Option<(Spot, Found)> {
    let mut spot = Spot {
        cell: map,
        above: map,
        word: 0,
        shift: 0,
    };
    loop {
        let used = Used::of_word(*d.first()?);
        let bit = bit(hash, spot.shift);
        if used.entries & bit != 0 {
            let i = index(used.entries, bit);
            let same = same_key(heap, word(d, key_at(i)), key);
            return Some((spot, Found::Entry { used, bit, i, same }));
        }
        if used.children & bit == 0 {
            return Some((spot, Found::Free { used, bit }));
        }
        let child = used.child_at(bit);
        spot = Spot {
            cell: word(d, child).as_cell()?,
            above: spot.cell,
            word: child,
            shift: deeper(spot.shift),
        };
        if spot.shift >= END {
            break;
        }
        let (alone, words) = heap.is_alone_with_data(spot.cell, Kind::MapNode);
        if !alone {
            return None;
        }
        d = words;
    }
    if !heap.is_alone(spot.cell, Kind::MapCollision) {
        return None;
    }
    let found = entry_in(heap, spot.cell, key);
    Some((spot, Found::Collision(found)))
}

/// Put `put` at `spot` of `map`, all of which is the edit's alone. The map may move.
#[inline(always)]
fn set_in_place(
    heap: &mut Heap,
    map: Sole,
    spot: Spot,
    end: Found,
    put: &Put,
    hash: Hasher,
) -> Result<Cell, Fault> {
    let (map, cell) = (map.0, spot.cell);
    let made = match end {
        Found::Entry { i, same: true, .. } | Found::Collision(Some(i)) => {
            // The map keeps the key that it has.
            release(heap, put.key.bits())?;
            put_in(heap, cell, value_at(i), put.value)?;
            return Ok(map);
        }
        Found::Free { used, bit } => {
            let after = used.with_entry(bit);
            let edit = put.at(key_at(index(used.entries, bit)));
            if after.len() <= room(heap.data(cell).len(), spot.shift == 0) {
                reshape_to(heap.data_mut(cell), used, after, &edit);
                return Ok(resized(heap, map, 1));
            }
            if spot.shift == 0 {
                let what = New::Map(resized_word(heap.data(map), 1));
                return grown(heap, what, cell, (used, after), &edit);
            }
            grown(heap, New::Node, cell, (used, after), &edit)?
        }
        Found::Entry { used, bit, i, .. } => {
            let (k, v) = entry_of(heap.data(cell), i);
            let theirs = Put {
                key: k,
                value: v,
                hash: hash(heap, k),
            };
            // The entry that is here goes down into a new child with ours, and its references
            // with it. The node needs a word fewer.
            match pair(heap, &theirs, put, deeper(spot.shift)) {
                Ok(child) => {
                    let (after, edit) = used.entry_down(bit, i, child);
                    reshape_to(heap.data_mut(cell), used, after, &edit);
                    return Ok(resized(heap, map, 1));
                }
                Err(why) => {
                    vacate(heap, cell, entry_words(i));
                    return Err(why);
                }
            }
        }
        Found::Collision(None) => {
            let n = heap.data(cell).len();
            let len = (n, n.saturating_add(2));
            moved(heap, New::Collision, cell, len, put.hash, &put.at(n))?
        }
    };
    if let Some(slot) = heap.data_mut(spot.above).get_mut(spot.word) {
        *slot = Value::cell(made).bits();
    }
    Ok(resized(heap, map, 1))
}

/// The map, or a new one when it is held, with what is `put` in it.
/// Something else holds the last cell of the path or one above it, so that is copied.
#[inline(never)]
fn set_copying(heap: &mut Heap, of: Of, put: &Put, hash: Hasher) -> Result<Cell, Fault> {
    let path = &mut Path::of(of);
    let end = down(heap, path, (put.key, false), put.hash)?;
    let at = path.last();
    let (cell, _) = path.step(at)?;
    let made = match end {
        Found::Entry { i, same: true, .. } | Found::Collision(Some(i)) => {
            // The map keeps the key that it has.
            release(heap, put.key.bits())?;
            let what = path.like(heap, at, 0);
            let made = with_word(heap, what, cell, value_at(i), put.value)?;
            return rise(heap, path, at, made, 0);
        }
        Found::Free { used, bit } => {
            let after = used.with_entry(bit);
            let edit = put.at(key_at(index(used.entries, bit)));
            let what = path.like(heap, at, 1);
            copied_node(heap, what, cell, (used, after), &edit)?
        }
        Found::Entry { used, bit, i, .. } => {
            let (k, v) = entry_of(heap.data(cell), i);
            let theirs = Put {
                key: heap.own(k)?,
                value: heap.own(v)?,
                hash: hash(heap, k),
            };
            let child = pair(heap, &theirs, put, deeper(shift_at(at)))?;
            let (after, edit) = used.entry_down(bit, i, child);
            let what = path.like(heap, at, 1);
            copied_node(heap, what, cell, (used, after), &edit)?
        }
        Found::Collision(None) => {
            let size = heap.data(cell).len();
            let len = (size, size.saturating_add(2));
            let edit = put.at(size);
            copied(heap, New::Collision, cell, len, put.hash, &edit)?
        }
    };
    rise(heap, path, at, made, 1)
}

/// The shift that places keys in cell `at` of a path.
fn shift_at(at: usize) -> u32 {
    u32::from(low_byte(at as u64)).saturating_mul(BITS)
}

/// The map, or a new one when it is held, without `key`, whose hash is `h`. It is `None` when
/// `key` is not there. The key comes with whether it is known to be.
#[inline(never)]
fn delete_on(heap: &mut Heap, of: Of, key: (Value, bool), h: u64) -> Result<Option<Cell>, Fault> {
    let path = &mut Path::of(of);
    let end = down(heap, path, key, h)?;
    let at = path.last();
    let (cell, _) = path.step(at)?;
    let made = match end {
        Found::Free { .. } | Found::Entry { same: false, .. } | Found::Collision(None) => {
            return Ok(None);
        }
        Found::Entry { used, bit, i, .. } => {
            let after = used.without_entry(bit);
            if after.word() == 0 {
                // It is a map that something else holds.
                return empty(heap).map(Some);
            }
            if at > 0 && after.children == 0 && after.entries.count_ones() == 1 {
                return lone_left(heap, path, h, i).map(Some);
            }
            // Something else holds it or a cell above, so it is no map that is the edit's alone:
            // one with nothing held on the way is cut in place.
            let what = path.like(heap, at, -1);
            copied_node(heap, what, cell, (used, after), &Edit::cut_entry(i))?
        }
        Found::Collision(Some(i)) => {
            let d = heap.data(cell);
            // Its hash and two entries.
            if d.len() <= 5 {
                return lone_left(heap, path, h, i).map(Some);
            }
            let len = (d.len(), d.len().saturating_sub(2));
            let edit = Edit::cut_entry(i);
            if path.is_alone(at) {
                let gone = entry_of(d, i);
                let made = moved(heap, New::Collision, cell, len, h, &edit)?;
                release_entry(heap, gone)?;
                made
            } else {
                copied(heap, New::Collision, cell, len, h, &edit)?
            }
        }
    };
    rise(heap, path, at, made, -1).map(Some)
}

/// The map of `path` when the last cell of it had two entries, and entry `i` goes and the other is
/// left. That moves up into the node above, which holds it where an insert would have put it.
/// A node above that held the cell alone is gone too.
#[inline(never)]
fn lone_left(heap: &mut Heap, path: &Path, hash: u64, i: usize) -> Result<Cell, Fault> {
    let mut at = path.last();
    let (cell, _) = path.step(at)?;
    let d = heap.data(cell);
    let (gone, lone) = (entry_of(d, i), entry_of(d, 1usize.saturating_sub(i)));
    if path.is_alone(at) {
        heap.discard(cell)?;
        release_entry(heap, gone)?;
    } else {
        heap.own(lone.0)?;
        heap.own(lone.1)?;
    }
    loop {
        let (child, j) = path.step(at)?;
        let holder = at.wrapping_sub(1);
        let (node, _) = path.step(holder)?;
        let alone = path.is_alone(holder);
        let used = Used::of(heap.data(node));
        let bit = bit(hash, shift_at(holder));
        if holder > 0 && used.entries == 0 && used.children & !bit == 0 {
            if alone {
                heap.discard(node)?;
                if !path.is_alone(at) {
                    heap.release(child)?;
                }
            }
            at = holder;
            continue;
        }
        let edit = Edit {
            cut: j..j.saturating_add(1),
            at: key_at(index(used.entries, bit)),
            put: [lone.0.bits(), lone.1.bits()],
        };
        let after = Used {
            entries: used.entries | bit,
            children: used.children & !bit,
        };
        let what = path.like(heap, holder, -1);
        if !alone {
            let made = copied_node(heap, what, node, (used, after), &edit)?;
            return rise(heap, path, holder, made, -1);
        }
        let kept = if after.len() <= room(heap.data(node).len(), holder == 0) {
            reshape_to(heap.data_mut(node), used, after, &edit);
            None
        } else {
            match grown(heap, what, node, (used, after), &edit) {
                Ok(made) => Some(made),
                // The entry takes a word more than the child did. When there is no room for
                // that the child may be gone all the same, and the entry is with it.
                Err(why) => {
                    if path.is_alone(at) {
                        vacate(heap, node, j..j.saturating_add(1));
                    }
                    return Err(why);
                }
            }
        };
        if !path.is_alone(at) {
            heap.release(child)?;
        }
        return match kept {
            Some(made) => rise(heap, path, holder, made, -1),
            None => Ok(resized(heap, path.map(), -1)),
        };
    }
}

/// `map`, which is the edit's alone and has no entry left, in a small cell. It keeps the one that
/// it has when that has no more to spare than a new node is given, or there is no room for another.
#[inline(never)]
fn emptied(heap: &mut Heap, map: Cell) -> Result<Cell, Fault> {
    if heap.data(map).len() <= ROOM.saturating_add(2) {
        return Ok(map);
    }
    match empty(heap) {
        Ok(made) => {
            heap.discard(map)?;
            Ok(made)
        }
        Err(Fault::Full) => Ok(map),
        Err(why) => Err(why),
    }
}

/// `map`, which is the edit's alone, with `more` entries.
#[inline(always)]
fn resized(heap: &mut Heap, map: Cell, more: i64) -> Cell {
    let d = heap.data_mut(map);
    let word = resized_word(d, more);
    if let Some(size) = d.last_mut() {
        *size = word;
    }
    map
}

/// The map of `path` with `made`, whose reference passes to it, in place of cell `at` of the
/// path, and `more` entries. In place of its first that is `made` itself, which has them. A cell
/// above that is the edit's alone holds it and is the last to change. One that something else
/// holds is copied with it, and the copy goes up in turn.
#[inline(never)]
fn rise(heap: &mut Heap, path: &Path, at: usize, made: Cell, more: i64) -> Result<Cell, Fault> {
    let (mut at, mut made) = (at, made);
    while at > 0 {
        let (old, word) = path.step(at)?;
        at = at.wrapping_sub(1);
        let (cell, _) = path.step(at)?;
        let held = Value::cell(made);
        if path.is_alone(at) {
            if let Some(slot) = heap.data_mut(cell).get_mut(word) {
                *slot = held.bits();
            }
            // One that was the edit's alone is in what was made of it.
            if !path.is_alone(at.wrapping_add(1)) {
                heap.release(old)?;
            }
            return Ok(resized(heap, path.map(), more));
        }
        made = with_word(heap, path.like(heap, at, more), cell, word, held)?;
    }
    Ok(made)
}

/// A copy of `cell` with `w` at word `i`, whose reference passes to it and is given up when there
/// is no room for it.
fn with_word(heap: &mut Heap, what: New, cell: Cell, i: usize, w: Value) -> Result<Cell, Fault> {
    let d = heap.data(cell);
    let len = match what {
        New::Collision => d.len(),
        New::Map(_) | New::Node => {
            let used = Used::of(d);
            copy_len(d, what, used, used).1
        }
    };
    let mut words = Words::from_slice(d.get(..len).unwrap_or(d));
    if let Some(old) = words.get_mut(i) {
        *old = Value::NIL.bits();
    }
    // This comes before there is a cell, so that the space of a freed value is not the one
    // it gets.
    if let Err(dead) = heap.own_all(words.get(1..).unwrap_or_default()) {
        return Err(refused(heap, &[w.bits()], dead.into()));
    }
    if let Some(new) = words.get_mut(i) {
        *new = w.bits();
    }
    what.finish(&mut words);
    made(heap, what.kind(), &words)
}

/// A copy of `cell` as `what`, with `len` words: the first `n` of `cell` with `edit` made to them
/// and the first of all now `first`, and `Nil`. Each value that is kept has one more reference.
/// Those in what `edit` puts pass to the copy, and are given up when there is no room for it.
fn copied<const N: usize>(
    heap: &mut Heap,
    what: New,
    cell: Cell,
    (n, len): (usize, usize),
    first: u64,
    edit: &Edit<N>,
) -> Result<Cell, Fault> {
    let d = heap.data(cell);
    let mut words = Words::from_slice(d.get(..n).unwrap_or(d));
    if let Some(cut) = words.get_mut(edit.cut.clone()) {
        cut.fill(Value::NIL.bits());
    }
    if let Err(dead) = heap.own_all(words.get(1..).unwrap_or_default()) {
        return Err(refused(heap, &edit.put, dead.into()));
    }
    edited(&mut words, what, (n, len), first, edit);
    made(heap, what.kind(), &words)
}

/// [`copied`] of a node.
#[inline(always)]
fn copied_node<const N: usize>(
    heap: &mut Heap,
    what: New,
    cell: Cell,
    (before, after): (Used, Used),
    edit: &Edit<N>,
) -> Result<Cell, Fault> {
    let len = copy_len(heap.data(cell), what, before, after);
    copied(heap, what, cell, len, after.word(), edit)
}

/// How many of the node words `d`, which use the slots `before`, are in use, and how many words a
/// copy has that is to use `after`. It has as many to spare as `d`, up to what a new node may
/// have. With no bound, a node would get two words bigger each time that a map is set while
/// something holds it and what that gives is edited back.
#[inline(always)]
fn copy_len(d: &[u64], what: New, before: Used, after: Used) -> (usize, usize) {
    let n = before.len();
    let room = room(d.len(), what.is_map());
    (n, after.len_with(room.saturating_sub(n)))
}

/// [`copied`] of a cell that is the edit's alone and is freed, so that what it holds moves. With
/// no room it is as it was.
fn moved<const N: usize>(
    heap: &mut Heap,
    what: New,
    cell: Cell,
    (n, len): (usize, usize),
    first: u64,
    edit: &Edit<N>,
) -> Result<Cell, Fault> {
    let d = heap.data(cell);
    let mut words = Words::from_slice(d.get(..n).unwrap_or(d));
    edited(&mut words, what, (n, len), first, edit);
    match heap.make(what.kind(), &words) {
        Ok(made) => {
            heap.discard(cell)?;
            Ok(made)
        }
        Err(why) => Err(refused(heap, &edit.put, why)),
    }
}

/// [`moved`] of a node that has too few words for `edit`, to one with some to spare.
fn grown<const N: usize>(
    heap: &mut Heap,
    what: New,
    cell: Cell,
    (before, after): (Used, Used),
    edit: &Edit<N>,
) -> Result<Cell, Fault> {
    let len = (before.len(), after.len_with(ROOM));
    moved(heap, what, cell, len, after.word(), edit)
}

/// Make `edit` to `words`, which are `n`, make them `len`, the first of them `first`, and put
/// behind them what `what` has there.
fn edited<const N: usize>(
    words: &mut Words,
    what: New,
    (n, len): (usize, usize),
    first: u64,
    edit: &Edit<N>,
) {
    words.resize(len.max(n), Value::NIL.bits());
    reshape(words, n, edit);
    words.truncate(len);
    if let Some(w) = words.first_mut() {
        *w = first;
    }
    what.finish(words);
}

/// A change to the words of a cell: `cut` taken out, and `put` placed before word `at`, which
/// is a word of the cell as it was and none that is cut but the first.
struct Edit<const N: usize> {
    cut: std::ops::Range<usize>,
    at: usize,
    put: [u64; N],
}

impl Edit<0> {
    /// Entry `i` taken out.
    fn cut_entry(i: usize) -> Edit<0> {
        Edit {
            cut: entry_words(i),
            at: key_at(i),
            put: [],
        }
    }
}

/// Make `edit` to the node words `d`, which the edit has alone, so that they use the slots
/// `after` instead of `before` and have the words for it. No count changes.
#[inline(always)]
fn reshape_to<const N: usize>(d: &mut [u64], before: Used, after: Used, edit: &Edit<N>) {
    reshape(d, before.len(), edit);
    if let Some(w) = d.first_mut() {
        *w = after.word();
    }
}

/// Make `edit` to the first `n` words of `d`, which has as many as that comes to. Those it no
/// longer needs go back to `Nil`.
#[inline(always)]
fn reshape<const N: usize>(d: &mut [u64], n: usize, edit: &Edit<N>) {
    let Edit { cut, at, put } = edit;
    let (at, c) = (*at, cut.len());
    let to = n.saturating_sub(c).saturating_add(N);
    if cut.end > n || at > n || to > d.len() {
        return;
    }
    // Which words move, and where to. What goes right goes first, from the far end.
    let (near, near_to, far, far_to) = if at <= cut.start {
        (at..cut.start, at.saturating_add(N), cut.end..n, cut.end)
    } else {
        (cut.end..at, cut.start, at..n, at)
    };
    let far_to = far_to.saturating_sub(c).saturating_add(N);
    if N > c {
        shift(d, far, far_to);
        shift(d, near, near_to);
    } else {
        shift(d, near, near_to);
        shift(d, far, far_to);
    }
    let put_at = if at <= cut.start {
        at
    } else {
        at.saturating_sub(c)
    };
    if let Some(slots) = d.get_mut(put_at..put_at.saturating_add(N)) {
        slots.copy_from_slice(put);
    }
    if let Some(spare) = d.get_mut(to..n) {
        spare.fill(Value::NIL.bits());
    }
}

/// Move the words `from` of `d` to those from `to` on.
#[inline(always)]
fn shift(d: &mut [u64], from: std::ops::Range<usize>, to: usize) {
    let end = to.saturating_add(from.len());
    if !from.is_empty() && from.end <= d.len() && end <= d.len() {
        d.copy_within(from, to);
    }
}

/// A node at `top` with two entries whose keys differ and whose hashes agree below it, as deep
/// down as they agree. Their references pass to it.
fn pair(heap: &mut Heap, a: &Put, b: &Put, top: u32) -> Result<Cell, Fault> {
    let differ = a.hash ^ b.hash;
    let mut shift;
    let mut child = if differ == 0 {
        shift = LAST;
        let words = [
            a.hash,
            a.key.bits(),
            a.value.bits(),
            b.key.bits(),
            b.value.bits(),
        ];
        made(heap, Kind::MapCollision, &words)?
    } else {
        shift = (differ.trailing_zeros() / BITS).saturating_mul(BITS);
        let (sa, sb) = (bit(a.hash, shift), bit(b.hash, shift));
        let (x, y) = if sa < sb { (a, b) } else { (b, a) };
        let used = Used {
            entries: sa | sb,
            children: 0,
        };
        let words = [
            used.word(),
            x.key.bits(),
            x.value.bits(),
            y.key.bits(),
            y.value.bits(),
        ];
        made(heap, Kind::MapNode, &words)?
    };
    // One node a level for the bits that are the same.
    while shift > top {
        shift = shift.saturating_sub(BITS);
        let used = Used {
            entries: 0,
            children: bit(a.hash, shift),
        };
        let words = [used.word(), Value::cell(child).bits()];
        child = made(heap, Kind::MapNode, &words)?;
    }
    Ok(child)
}

/// Put `Nil` in `words` of `cell`, which the caller alone holds, because what they held
/// has been given up.
#[cold]
#[inline(never)]
fn vacate(heap: &mut Heap, cell: Cell, words: std::ops::Range<usize>) {
    if let Some(words) = heap.data_mut(cell).get_mut(words) {
        words.fill(Value::NIL.bits());
    }
}

/// Put `w` at word `i` of `cell`, which the caller alone holds, giving back
/// the reference the word there held.
fn put_in(heap: &mut Heap, cell: Cell, i: usize, w: Value) -> Result<(), DeadCell> {
    let old = heap
        .data_mut(cell)
        .get_mut(i)
        .map(|slot| std::mem::replace(slot, w.bits()));
    match old {
        Some(old) => release(heap, old),
        None => Ok(()),
    }
}

/// A piece of a map, in the map's order.
pub(crate) enum Piece {
    Entry(Value, Value),
    /// The entries of keys whose whole hashes are equal, in the order they
    /// went in. That order is the only thing about a map its history decides.
    Collision(Vec<(Value, Value)>),
}

/// `map`'s pieces in its order, which is each node's entries, then each
/// child's pieces, in slot order. Two equal maps give the same pieces, apart
/// from the order inside a collision. Reading them adds no reference.
pub(crate) fn pieces(heap: &Heap, map: Cell) -> Vec<Piece> {
    let mut out = Vec::new();
    let mut todo: Vec<Cell> = any_in(heap, map).map(|_| map).into_iter().collect();
    while let Some(at) = todo.pop() {
        if is_collision(heap, at) {
            out.push(Piece::Collision(collision(heap, at).1));
            continue;
        }
        let n = node(heap, at);
        out.extend(n.entries.into_iter().map(|(k, v)| Piece::Entry(k, v)));
        todo.extend(n.children.iter().rev().filter_map(|c| c.as_cell()));
    }
    out
}

/// Every entry of `map`, in its order. Reading them adds no reference.
pub(crate) fn entries(heap: &Heap, map: Cell) -> Vec<(Value, Value)> {
    let mut out = Vec::new();
    for piece in pieces(heap, map) {
        match piece {
            Piece::Entry(k, v) => out.push((k, v)),
            Piece::Collision(entries) => out.extend(entries),
        }
    }
    out
}

/// What decides whether two map cells of the same kind are `==`. It is `None`
/// when they differ in shape, and otherwise the pairs of values that have to
/// be equal.
///
/// Equal maps have the same nodes, so two nodes compare slot by slot. A
/// collision's entries can be in either order, so its keys are matched up
/// one by one.
pub(crate) fn equal_parts(heap: &Heap, x: Cell, y: Cell) -> Option<Vec<(Value, Value)>> {
    let (dx, dy) = (heap.data(x), heap.data(y));
    match heap.kind(x)? {
        Kind::Map if size_in(dx) != size_in(dy) => None,
        // Equal masks mean equal lengths, whatever room either cell has.
        Kind::Map | Kind::MapNode => (dx.first() == dy.first()).then(|| {
            (1..Used::of(dx).len())
                .map(|i| (word(dx, i), word(dy, i)))
                .collect()
        }),
        Kind::MapCollision => {
            let ((hx, ex), (hy, mut ey)) = (collision(heap, x), collision(heap, y));
            if hx != hy || ex.len() != ey.len() {
                return None;
            }
            let mut pairs = Vec::with_capacity(ex.len());
            for (k, v) in ex {
                let at = ey.iter().position(|&(ky, _)| eq::equal(heap, k, ky))?;
                let (_, vy) = ey.swap_remove(at);
                pairs.push((v, vy));
            }
            Some(pairs)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests;
