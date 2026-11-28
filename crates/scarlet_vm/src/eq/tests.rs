use super::*;
use scarlet_ir::TypeId;
use scarlet_ir::core_ir::{FuncIdx, VariantRef};

fn name(type_id: i32, variant_idx: u16) -> VariantRef {
    VariantRef {
        type_id: TypeId(type_id),
        variant_idx,
    }
}

/// Two cells are equal when they are the same constructor with equal fields.
/// The variant in their words is not enough to say so, in the arena or in a
/// box, and neither is what they hold.
#[test]
fn only_the_same_constructor_is_equal() {
    let names = [
        (name(1, 0), 2),
        (name(1, 4), 2),
        (name(2, 4), 2),
        (name(1, 5), 300),
        (name(2, 5), 300),
    ];
    let (mut heap, ctors) = Heap::knowing(&names);
    let mut cells = Vec::new();
    for ((_, fields), ctor) in names.into_iter().zip(ctors) {
        let text = Value::cell(heap.string(b"held").expect("room"));
        let mut values = vec![Value::NIL; fields];
        values[fields - 1] = text;
        let same = [(); 2].map(|()| Value::cell(heap.ctor(ctor, &values).expect("room")));
        values[fields - 1] = Value::bool(true);
        let other = heap.ctor(ctor, &values).expect("room");
        cells.extend(same.into_iter().chain([Value::cell(other)]));
    }
    let text = Value::cell(heap.string(b"held").expect("room"));
    let pair = heap.tuple(&[Value::NIL, text]).expect("room");
    cells.push(Value::cell(pair));
    for (i, a) in cells.iter().enumerate() {
        for (j, b) in cells.iter().enumerate() {
            let same = i / 3 == j / 3 && (i % 3 == 2) == (j % 3 == 2);
            assert_eq!(equal(&heap, *a, *b), same, "{i} {j}");
        }
    }
}

/// Closures are equal when they run the same function over equal captures.
#[test]
fn closures_compare_by_their_function_and_captures() {
    let mut heap = Heap::default();
    let one = Value::bool(true);
    let mut made =
        |f, captures: &[Value]| Value::cell(heap.closure(FuncIdx(f), captures).expect("room"));
    let first = made(3, &[one, Value::NIL]);
    let same = made(3, &[one, Value::NIL]);
    let others = [
        made(4, &[one, Value::NIL]),
        made(3, &[Value::NIL, one]),
        made(3, &[one]),
        made(3, &[one, Value::NIL, Value::NIL]),
    ];
    let like = heap
        .tuple(&[Value::func(FuncIdx(3)), one, Value::NIL])
        .expect("room");
    assert!(equal(&heap, first, same));
    for other in others.into_iter().chain([Value::cell(like)]) {
        assert!(!equal(&heap, first, other));
    }
}

/// The empty array is equal to itself and to no other value, an array with elements
/// among them.
#[test]
fn the_empty_array_equals_only_itself() {
    let mut heap = Heap::default();
    let empty = Value::EMPTY_ARRAY;
    assert!(equal(&heap, empty, empty));
    let held = [(); 2].map(|()| Value::cell(heap.tuple(&[empty, Value::NIL]).expect("room")));
    assert!(equal(&heap, held[0], held[1]));
    let others = [
        Value::NIL,
        Value::bool(false),
        Value::bool(true),
        Value::int(0).expect("small"),
        Value::int(3).expect("small"),
        Value::float(0.0),
        Value::func(FuncIdx(0)),
        Value::nullary(name(0, 0)),
        Value::cell(heap.string(b"").expect("room")),
        Value::cell(heap.make(Kind::Binary, &[0]).expect("room")),
        Value::cell(heap.tuple(&[]).expect("room")),
        Value::cell(map::empty(&mut heap).expect("room")),
        array::from_values(&mut heap, &[Value::NIL]).expect("room"),
        array::from_values(&mut heap, &[empty]).expect("room"),
        array::range(&mut heap, 0, 1).expect("room"),
        held[0],
    ];
    for other in others {
        assert!(!equal(&heap, empty, other), "{other:?}");
        assert!(!equal(&heap, other, empty), "{other:?}");
        let pairs = [(empty, other), (other, empty)]
            .map(|(a, b)| [a, b].map(|v| Value::cell(heap.tuple(&[v]).expect("room"))));
        for [a, b] in pairs {
            assert!(!equal(&heap, a, b), "{other:?}");
        }
    }
}

/// Two arrays are equal when they have equal elements, in whichever form each is, and an
/// array equals nothing that is not one.
#[test]
fn arrays_compare_in_every_form() {
    let mut heap = Heap::default();
    let ints: Vec<Value> = (3..6).map(|n| Value::int(n).expect("small")).collect();
    let equals = heap.three_in_every_form(&ints);
    for a in equals {
        for b in equals {
            assert!(equal(&heap, a, b));
        }
    }
    let shorter = array::from_values(&mut heap, &ints[..2]).expect("room");
    let others = [
        shorter,
        array::range(&mut heap, 3, 5).expect("room"),
        array::range(&mut heap, 4, 7).expect("room"),
        array::from_values(&mut heap, &[ints[0], ints[2], ints[1]]).expect("room"),
        array::from_values(&mut heap, &[ints[2], ints[1], ints[2]]).expect("room"),
        array::from_values(&mut heap, &[ints[0], ints[1], ints[0]]).expect("room"),
        Value::cell(heap.tuple(&ints).expect("room")),
        Value::cell(heap.make(Kind::Binary, &[3, 4]).expect("room")),
        Value::NIL,
    ];
    for a in equals {
        for b in others {
            assert!(!equal(&heap, a, b) && !equal(&heap, b, a), "{a:?} {b:?}");
        }
    }
    // Nor one that differs in one element alone, in whichever form that is.
    for i in 0..3 {
        let mut differs = ints.clone();
        differs[i] = Value::int(9).expect("small");
        let [differ @ .., _] = heap.three_in_every_form(&differs);
        for a in equals {
            for b in differ {
                assert!(
                    !equal(&heap, a, b) && !equal(&heap, b, a),
                    "{i} {a:?} {b:?}"
                );
            }
        }
    }
}

/// A literal equals whatever has its bytes, a literal or a cell, by itself and inside
/// another value, and nothing else. A string is never a binary.
#[test]
fn a_literal_equals_what_has_its_bytes() {
    let texts = ["", "a", "a\0", "abcdefgh", "abcdefghi", "漢字"];
    let long = "x".repeat(3000);
    let texts = texts.map(String::from).into_iter().chain([long]);
    let texts: Vec<String> = texts.collect();
    // Bytes, and how many bits of them.
    let binaries: [(&[u8], u64); 6] = [
        (b"", 0),
        (b"a", 8),
        (&[0x10], 4),
        (&[0x10], 8),
        // The same two bits as each other, in two literals.
        (&[0x40], 2),
        (&[0x7F], 2),
    ];
    let mut freezing = crate::frozen::Freezing::default();
    let mut lits = Vec::new();
    for t in &texts {
        lits.push(Value::frozen(freezing.string(t).expect("room")));
    }
    for (b, len) in binaries {
        lits.push(Value::frozen(freezing.binary(b, len).expect("room")));
    }
    let mut heap = Heap::with_literals(freezing.finish());
    let mut cells = Vec::new();
    for t in &texts {
        cells.push(Value::cell(heap.string(t.as_bytes()).expect("room")));
    }
    for (b, len) in binaries {
        cells.push(Value::cell(binary::make(&mut heap, b, len).expect("room")));
    }
    let last = lits.len() - 1;
    let is_same = |i: usize, j: usize| i == j || (i.min(j) == last - 1 && i.max(j) == last);
    for (i, pair) in lits.iter().zip(&cells).enumerate() {
        for (j, other) in lits.iter().zip(&cells).enumerate() {
            for a in [*pair.0, *pair.1] {
                for b in [*other.0, *other.1] {
                    assert_eq!(equal(&heap, a, b), is_same(i, j), "{a:?} {b:?}");
                    let [x, y] = [a, b].map(|v| {
                        let held = heap.tuple(&[Value::NIL, v]).expect("room");
                        array::from_values(&mut heap, &[Value::cell(held), v]).expect("room")
                    });
                    assert_eq!(equal(&heap, x, y), is_same(i, j), "{a:?} {b:?}");
                }
            }
        }
    }
    // Nor anything of another kind.
    let odd = [
        Value::NIL,
        Value::EMPTY_ARRAY,
        Value::bool(false),
        Value::float(0.0),
        Value::int(0).expect("small"),
        Value::func(FuncIdx(0)),
        Value::nullary(name(0, 0)),
        Value::cell(heap.tuple(&[]).expect("room")),
        Value::frozen(crate::frozen::Lit::from_bits(1 << 31)),
    ];
    for lit in lits {
        for v in odd {
            assert!(!equal(&heap, lit, v) && !equal(&heap, v, lit), "{v:?}");
        }
    }
}

/// Two cells of different kinds are two values, whatever words they have. Only
/// arrays and binaries have more than one kind each.
#[test]
fn cells_of_two_kinds_differ() {
    let mut heap = Heap::default();
    let kinds = [
        Kind::String,
        Kind::BigInt,
        Kind::Handle,
        Kind::Tuple,
        Kind::Closure,
        Kind::Map,
        Kind::MapNode,
        Kind::MapCollision,
        Kind::Binary,
    ];
    let mut cells = Vec::new();
    for kind in kinds {
        let mut make = || heap.make(kind, &[0, Value::NIL.bits()]).expect("room");
        cells.push([make(), make()].map(Value::cell));
    }
    for (i, [a, _]) in cells.iter().enumerate() {
        for (j, [_, b]) in cells.iter().enumerate() {
            assert_eq!(
                equal(&heap, *a, *b),
                i == j,
                "{:?} {:?}",
                kinds[i],
                kinds[j]
            );
        }
    }
    let handles = [7, 7, 8].map(|n| Value::cell(heap.make(Kind::Handle, &[n]).expect("room")));
    let [a, same, other] = handles;
    assert!(equal(&heap, a, same) && !equal(&heap, a, other));
}

/// Two cells that say they are strings and have not the words of one are not equal
/// for that.
#[test]
fn what_is_no_string_equals_none() {
    let mut heap = Heap::default();
    let mut make = |words: &[u64]| Value::cell(heap.make(Kind::String, words).expect("room"));
    let (short, other, text) = (make(&[9, 1]), make(&[9, 1]), make(&[8, 1]));
    for (a, b) in [(short, other), (short, text), (text, short)] {
        assert!(!equal(&heap, a, b));
    }
}
