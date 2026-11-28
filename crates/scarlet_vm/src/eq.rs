//! `==`, which is structural equality. It works as the old VM's
//! `values_equal` did (that lived in `bytecode/value.rs`, which is now gone).
//!
//! Two values are equal when they hold the same thing: the same number,
//! string, Bool or `Nil`; the same constructor with equal fields; tuples or
//! arrays with equal elements, in order; the same function over equal
//! captures; maps with the same keys, each bound to equal values. A range is
//! an array of its Ints, so `0..3 == [0, 1, 2]`.
//!
//! The walk keeps a list of pairs still to compare instead of recursing, so
//! two very long lists compare without overflowing the stack. It stops at the
//! first pair that differs.

use crate::array::{self, Seq};
use crate::binary;
use crate::frozen::LitKind;
use crate::heap::{Cell, Heap, Kind};
use crate::map;
use crate::text;
use crate::value::{Value, View};

/// Whether `a == b`.
pub(crate) fn equal(heap: &Heap, a: Value, b: Value) -> bool {
    match start(heap, a, b) {
        Pair::Decided(same) => same,
        Pair::Cells(x, y) => walk(heap, x, y),
    }
}

/// What a look at two values says of them.
enum Pair {
    Decided(bool),
    /// They are two cells, and the first is no string.
    Cells(Cell, Cell),
}

#[inline(always)]
fn start(heap: &Heap, a: Value, b: Value) -> Pair {
    // Every value but a Float has only one form, so the same word means the
    // same value. A Float compares as a number, so its two zeros are equal.
    if a.bits() == b.bits() {
        return Pair::Decided(true);
    }
    match (a.as_cell(), b.as_cell()) {
        (Some(x), Some(y)) => match text::of_cell(heap, x) {
            Some(x) => Pair::Decided(match text::of_cell(heap, y) {
                Some(y) => x == y,
                None => false,
            }),
            None => Pair::Cells(x, y),
        },
        // No cell equals a word that is none, but a string's or a binary's equals
        // a literal.
        (Some(_), None) | (None, Some(_)) => Pair::Decided(literal(heap, a, b)),
        (None, None) => Pair::Decided(words(heap, a, b)),
    }
}

// Out of line, so that a pair decided without it stays short.
#[inline(never)]
fn walk(heap: &Heap, x: Cell, y: Cell) -> bool {
    let mut todo = Vec::new();
    if !cells(heap, x, y, &mut todo) {
        return false;
    }
    while let Some((a, b)) = todo.pop() {
        let same = match start(heap, a, b) {
            Pair::Decided(same) => same,
            Pair::Cells(x, y) => cells(heap, x, y, &mut todo),
        };
        if !same {
            return false;
        }
    }
    true
}

/// Two values that are no cells, and not the same word.
#[inline(never)]
fn words(heap: &Heap, a: Value, b: Value) -> bool {
    match (a.view(), b.view()) {
        (View::Float(x), View::Float(y)) => x == y,
        // A string is one literal, so two words for strings are two strings.
        (View::Frozen(x), View::Frozen(y)) => {
            x.kind() == LitKind::Binary && y.kind() == LitKind::Binary && literal(heap, a, b)
        }
        // Immediates, small Ints and functions with no captures are equal only
        // when they are the same word. A small Int never equals a big one: a
        // number has one form. Neither does the empty array equal a cell, because
        // no array's cell is empty.
        (
            View::Float(_)
            | View::Int(_)
            | View::Nil
            | View::Bool(_)
            | View::EmptyArray
            | View::Func(_)
            | View::Nullary(_)
            | View::Cell(_)
            | View::Frozen(_),
            _,
        ) => false,
    }
}

/// Two strings or two binaries, one of which is a literal. Two values that are
/// not both one or the other differ.
#[inline(never)]
fn literal(heap: &Heap, a: Value, b: Value) -> bool {
    if let (Some(a), Some(b)) = (text::of(heap, a), text::of(heap, b)) {
        return a == b;
    }
    binaries(heap, a, b)
}

/// Two binaries. Two values that are not both binaries differ.
fn binaries(heap: &Heap, a: Value, b: Value) -> bool {
    match (binary::open(heap, a), binary::open(heap, b)) {
        (Some(a), Some(b)) => a.same(b),
        (None, _) | (_, None) => false,
    }
}

/// Two cells, the first no string: decide it now, or queue the values they hold.
#[inline(never)]
fn cells(heap: &Heap, x: Cell, y: Cell, todo: &mut Vec<(Value, Value)>) -> bool {
    let Some(kind) = heap.kind(x) else {
        return false;
    };
    let same = heap.is(y, kind);
    match kind {
        // Two cells of different kinds may be one array, or one binary.
        Kind::ArrayFlat | Kind::ArrayRoot | Kind::Range => {
            arrays(heap, Value::cell(x), Value::cell(y), todo)
        }
        Kind::Binary | Kind::BinarySlice => binaries(heap, Value::cell(x), Value::cell(y)),
        // A number has one form, and so its cells have the same words.
        Kind::BigInt => same && heap.big_int_words(x) == heap.big_int_words(y),
        Kind::Ctor => {
            heap.ctor_of(x) == heap.ctor_of(y)
                && queue(todo, heap.values(x).collect(), heap.values(y).collect())
        }
        // A closure's first value is its function.
        Kind::Closure | Kind::Tuple => {
            same && queue(todo, heap.values(x).collect(), heap.values(y).collect())
        }
        // A handle is the same one only when the host's number is.
        Kind::Handle => same && heap.data(x) == heap.data(y),
        Kind::Map | Kind::MapNode | Kind::MapCollision => {
            match same.then(|| map::equal_parts(heap, x, y)).flatten() {
                Some(pairs) => {
                    todo.extend(pairs.into_iter().rev());
                    true
                }
                None => false,
            }
        }
        // `start` has compared a string, and a branch is never a value.
        Kind::String | Kind::ArrayBranch => false,
    }
}

/// Two arrays, each in any form. Two values that are not both arrays differ.
fn arrays(heap: &Heap, a: Value, b: Value, todo: &mut Vec<(Value, Value)>) -> bool {
    let (Some(a), Some(b)) = (array::seq(heap, a), array::seq(heap, b)) else {
        return false;
    };
    if a.len(heap) != b.len(heap) {
        return false;
    }
    match (a, b) {
        // They are the same length, so both are empty.
        (Seq::Empty, _) | (_, Seq::Empty) => true,
        (Seq::Range { start: x, .. }, Seq::Range { start: y, .. }) => x == y,
        (Seq::Flat(f), Seq::Range { start, end }) | (Seq::Range { start, end }, Seq::Flat(f)) => {
            are_ints(heap, f.items(heap), start..end)
        }
        (Seq::Tree(t), Seq::Range { start, end }) | (Seq::Range { start, end }, Seq::Tree(t)) => {
            are_ints(heap, array::elements_of_tree(heap, t), start..end)
        }
        (Seq::Flat(x), Seq::Flat(y)) => {
            todo.extend(x.items(heap).zip(y.items(heap)).rev());
            true
        }
        (Seq::Flat(f), Seq::Tree(t)) => {
            let all = f.items(heap).collect();
            queue(todo, all, array::elements_of_tree(heap, t))
        }
        (Seq::Tree(t), Seq::Flat(f)) => {
            let all = f.items(heap).collect();
            queue(todo, array::elements_of_tree(heap, t), all)
        }
        (Seq::Tree(x), Seq::Tree(y)) => {
            let (x, y) = (
                array::elements_of_tree(heap, x),
                array::elements_of_tree(heap, y),
            );
            queue(todo, x, y)
        }
    }
}

/// Whether `items`, of which there are as many, are `ints`.
fn are_ints(
    heap: &Heap,
    items: impl IntoIterator<Item = Value>,
    ints: std::ops::Range<i64>,
) -> bool {
    let mut pairs = items.into_iter().zip(ints);
    pairs.all(|(v, n)| is_int(heap, v, i128::from(n)))
}

/// Whether `v` is the Int `n`, small or big.
fn is_int(heap: &Heap, v: Value, n: i128) -> bool {
    match v.view() {
        View::Int(m) => i128::from(m) == n,
        View::Cell(cell) if heap.is(cell, Kind::BigInt) => heap.read_big_int(cell) == n.into(),
        View::Float(_)
        | View::Nil
        | View::Bool(_)
        | View::EmptyArray
        | View::Func(_)
        | View::Cell(_)
        | View::Nullary(_)
        | View::Frozen(_) => false,
    }
}

/// Queue `a` and `b` in pairs with the first pair on top. Returns false if
/// they differ in length.
fn queue(todo: &mut Vec<(Value, Value)>, a: Vec<Value>, b: Vec<Value>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    todo.extend(a.into_iter().zip(b).rev());
    true
}

#[cfg(test)]
mod tests;
