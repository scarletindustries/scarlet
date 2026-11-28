//! How `println` and `${x}` show a value, which is the way you would write it.
//!
//! A constructor shows as `Some(1)`. A record, which is a constructor named
//! after its own type, shows as `Point{ x: 1, y: 2 }`. One whose fields are
//! all small stays on one line. Any other is laid out one field per line,
//! indented:
//!
//! ```text
//! Seg {
//!   a: Point{ x: 1, y: 2 },
//!   b: Point{ x: 3, y: 4 }
//! }
//! ```
//!
//! The layout is the old VM's (`inspect.rs`), so a program prints what it
//! always printed. The walk keeps a list of pieces still to write instead of
//! recursing, so a very deeply nested value shows without overflowing the
//! stack.

use std::collections::BTreeMap;

use scarlet_ir::TypeId;
use scarlet_ir::core_ir::{FuncIdx, TypeNames, VariantNames, VariantRef};

use crate::Stop;
use crate::array::{self, Seq};
use crate::code::Code;
use crate::digits::Digits;
use crate::frozen::LitKind;
use crate::heap::{Cell, Heap, Kind};
use crate::stop::{Broken, Missing};
use crate::text;
use crate::value::{Value, View};

/// Every type's names, by its id, from [`scarlet_ir::core_ir::Program::types`].
pub(crate) type Types = BTreeMap<TypeId, TypeNames>;

/// A string this long or longer is not small, so a constructor holding it
/// takes a line per field.
const SMALL_STRING: usize = 20;

/// The widest a tuple of small values may be and still stay on one line.
const LINE: usize = 80;

const NIL: &[u8] = b"Nil";
const TRUE: &[u8] = b"True";
const FALSE: &[u8] = b"False";

enum Piece<'t> {
    Value(Value, Layout),
    Text(&'t str),
    /// A line break, then this many levels of indent.
    Line(usize),
}

#[derive(Clone, Copy)]
enum Layout {
    /// All on one line.
    Flat,
    /// Its fields may take a line each, one level past this indent.
    Open(usize),
}

/// What `v` shows as, when it is no number and shows as one word.
pub(crate) fn name(types: &Types, v: Value) -> Result<Option<&[u8]>, Stop> {
    Ok(match v.view() {
        View::Nil => Some(NIL),
        View::Bool(true) => Some(TRUE),
        View::Bool(false) => Some(FALSE),
        View::Nullary(variant) => Some(names(types, variant)?.1.name.as_bytes()),
        View::Int(_)
        | View::Float(_)
        | View::EmptyArray
        | View::Func(_)
        | View::Cell(_)
        | View::Frozen(_) => None,
    })
}

/// Append `v`, shown, to `out`.
pub(crate) fn show(heap: &Heap, code: &Code, v: Value, out: &mut Vec<u8>) -> Result<(), Stop> {
    let mut todo = Vec::new();
    value(heap, code, v, Layout::Open(0), out, &mut todo)?;
    while let Some(piece) = todo.pop() {
        match piece {
            Piece::Text(s) => out.extend_from_slice(s.as_bytes()),
            Piece::Line(n) => line(out, n),
            Piece::Value(v, layout) => value(heap, code, v, layout, out, &mut todo)?,
        }
    }
    Ok(())
}

fn value<'t>(
    heap: &Heap,
    code: &'t Code,
    v: Value,
    layout: Layout,
    out: &mut Vec<u8>,
    todo: &mut Vec<Piece<'t>>,
) -> Result<(), Stop> {
    match v.view() {
        View::Int(_) => crate::int::write(heap, v, out)?,
        View::Nil => out.extend_from_slice(NIL),
        View::Bool(true) => out.extend_from_slice(TRUE),
        View::Bool(false) => out.extend_from_slice(FALSE),
        View::EmptyArray => out.extend_from_slice(b"[]"),
        View::Nullary(variant) => {
            let (_, names) = names(&code.types, variant)?;
            out.extend_from_slice(names.name.as_bytes());
        }
        View::Cell(cell) => match heap.kind(cell) {
            Some(Kind::String) => string(heap, v, out)?,
            Some(Kind::BigInt) => crate::int::write(heap, v, out)?,
            // A `Doc` holds a whole document's tape and strings, and shows
            // as what it points at instead.
            Some(Kind::Ctor)
                if code
                    .abi
                    .json
                    .is_some_and(|j| heap.ctor_of(cell) == Some(j.doc.ctor())) =>
            {
                out.extend_from_slice(crate::json::doc_image(heap, cell).as_bytes());
            }
            Some(Kind::Ctor) => ctor(heap, &code.types, cell, layout, out, todo)?,
            Some(Kind::Closure) => match heap.closure_func(cell) {
                Some(func) => function(code, func, out),
                None => return Err(Stop::broken(Broken::ClosureCell)),
            },
            Some(Kind::Tuple) => tuple(heap, code, cell, layout, out, todo)?,
            Some(Kind::ArrayFlat | Kind::ArrayRoot | Kind::Range) => match array::seq(heap, v) {
                Some(Seq::Flat(f)) => {
                    let elements: Vec<Value> = f.items(heap).collect();
                    array(heap, code, &elements, layout, out, todo)?;
                }
                Some(Seq::Tree(t)) => {
                    let elements = array::elements_of_tree(heap, t);
                    array(heap, code, &elements, layout, out, todo)?;
                }
                Some(Seq::Range { start, end }) => range(start, end, layout, out)?,
                Some(Seq::Empty) | None => return Err(Stop::broken(Broken::ArrayCell)),
            },
            Some(Kind::Binary | Kind::BinarySlice) => binary(heap, v, out)?,
            Some(Kind::Map) => map(heap, cell, todo),
            // A socket or a listener shows as the host's number for it.
            Some(Kind::Handle) => {
                out.extend_from_slice(b"<handle#");
                let n = heap.data(cell).first().copied().unwrap_or(0);
                out.extend_from_slice(n.to_string().as_bytes());
                out.push(b'>');
            }
            Some(Kind::ArrayBranch | Kind::MapNode | Kind::MapCollision) => {
                return Err(Stop::broken(Broken::TreePiece));
            }
            None => return Err(Stop::missing(Missing::Printing)),
        },
        View::Frozen(lit) => match lit.kind() {
            LitKind::String => string(heap, v, out)?,
            LitKind::Binary => binary(heap, v, out)?,
        },
        View::Func(f) => function(code, f, out),
        View::Float(f) => out.extend_from_slice(&crate::float::text(f)),
    }
    Ok(())
}

fn string(heap: &Heap, v: Value, out: &mut Vec<u8>) -> Result<(), Stop> {
    match text::of(heap, v) {
        Some(text) => text.read(out),
        None => return Err(Stop::broken(Broken::NotString(v.view()))),
    }
    Ok(())
}

fn binary(heap: &Heap, v: Value, out: &mut Vec<u8>) -> Result<(), Stop> {
    match crate::binary::bits(heap, v) {
        Some(b) => out.extend_from_slice(crate::binary::text(heap, b).as_bytes()),
        None => return Err(Stop::broken(Broken::NotBinary(v.view()))),
    }
    Ok(())
}

/// A map shows as `{k: v, k: v}`, in the map's order, all on one line, as
/// the old VM showed it.
fn map(heap: &Heap, cell: Cell, todo: &mut Vec<Piece<'_>>) {
    todo.push(Piece::Text("}"));
    for (i, (k, v)) in crate::map::entries(heap, cell)
        .into_iter()
        .enumerate()
        .rev()
    {
        todo.push(Piece::Value(v, Layout::Flat));
        todo.push(Piece::Text(": "));
        todo.push(Piece::Value(k, Layout::Flat));
        if i > 0 {
            todo.push(Piece::Text(", "));
        }
    }
    todo.push(Piece::Text("{"));
}

/// A function shows as its name, like `<fn#serve>`, whatever it captured.
fn function(code: &Code, f: FuncIdx, out: &mut Vec<u8>) {
    out.extend_from_slice(b"<fn#");
    match code.names.get(f) {
        Some(name) => out.extend_from_slice(name.as_bytes()),
        None => out.extend_from_slice(f.0.to_string().as_bytes()),
    }
    out.push(b'>');
}

/// Write the constructor's name and opening bracket now, and queue the rest,
/// which is each field, the separators between them and the closing bracket.
/// The queue is a stack, so we push the last piece first.
fn ctor<'t>(
    heap: &Heap,
    types: &'t Types,
    cell: Cell,
    layout: Layout,
    out: &mut Vec<u8>,
    todo: &mut Vec<Piece<'t>>,
) -> Result<(), Stop> {
    let Some(variant) = heap.variant(cell) else {
        return Err(Stop::broken(Broken::CtorCell));
    };
    let (ty, names) = names(types, variant)?;
    let fields: Vec<Value> = heap.values(cell).collect();
    let record = ty.name == names.name;
    let label = |i: usize| names.fields.get(i).map_or("", String::as_str);
    out.extend_from_slice(names.name.as_bytes());
    match layout {
        Layout::Open(n) if !fields.iter().all(|f| small(heap, *f)) => {
            let (open, close) = if record { (" {", "}") } else { ("(", ")") };
            out.extend_from_slice(open.as_bytes());
            todo.push(Piece::Text(close));
            todo.push(Piece::Line(n));
            for (i, f) in fields.iter().enumerate().rev() {
                todo.push(Piece::Value(*f, Layout::Open(n.saturating_add(1))));
                if record {
                    todo.push(Piece::Text(": "));
                    todo.push(Piece::Text(label(i)));
                }
                todo.push(Piece::Line(n.saturating_add(1)));
                if i > 0 {
                    todo.push(Piece::Text(","));
                }
            }
        }
        Layout::Open(_) | Layout::Flat => {
            let (open, close) = if record { ("{ ", " }") } else { ("(", ")") };
            out.extend_from_slice(open.as_bytes());
            todo.push(Piece::Text(close));
            for (i, f) in fields.iter().enumerate().rev() {
                todo.push(Piece::Value(*f, Layout::Flat));
                if record {
                    todo.push(Piece::Text(": "));
                    todo.push(Piece::Text(label(i)));
                }
                if i > 0 {
                    todo.push(Piece::Text(", "));
                }
            }
        }
    }
    Ok(())
}

/// A tuple shows as `(1, a)` on one line when every element is small and
/// the line fits, and with one element per line otherwise.
fn tuple<'t>(
    heap: &Heap,
    code: &'t Code,
    cell: Cell,
    layout: Layout,
    out: &mut Vec<u8>,
    todo: &mut Vec<Piece<'t>>,
) -> Result<(), Stop> {
    let elements: Vec<Value> = heap.values(cell).collect();
    let n = match layout {
        Layout::Flat => None,
        Layout::Open(_) if elements.is_empty() => None,
        Layout::Open(n) if elements.iter().all(|e| small(heap, *e)) => {
            // A small value holds no other value, so showing it here takes a
            // bounded amount of work and no recursion.
            let start = out.len();
            out.push(b'(');
            for (i, e) in elements.iter().enumerate() {
                if i > 0 {
                    out.extend_from_slice(b", ");
                }
                show(heap, code, *e, out)?;
            }
            out.push(b')');
            if out.len().saturating_sub(start) <= LINE {
                return Ok(());
            }
            out.truncate(start);
            Some(n)
        }
        Layout::Open(n) => Some(n),
    };
    out.push(b'(');
    todo.push(Piece::Text(")"));
    match n {
        Some(n) => {
            todo.push(Piece::Line(n));
            for (i, e) in elements.iter().enumerate().rev() {
                todo.push(Piece::Value(*e, Layout::Open(n.saturating_add(1))));
                todo.push(Piece::Line(n.saturating_add(1)));
                if i > 0 {
                    todo.push(Piece::Text(","));
                }
            }
        }
        None => {
            for (i, e) in elements.iter().enumerate().rev() {
                todo.push(Piece::Value(*e, Layout::Flat));
                if i > 0 {
                    todo.push(Piece::Text(", "));
                }
            }
        }
    }
    Ok(())
}

/// An array shows as `[1, 2, 3]` when it fits on a line. When it holds only
/// small values and does not fit, it shows six to a line, and otherwise one
/// element per line.
fn array<'t>(
    heap: &Heap,
    code: &'t Code,
    elements: &[Value],
    layout: Layout,
    out: &mut Vec<u8>,
    todo: &mut Vec<Piece<'t>>,
) -> Result<(), Stop> {
    match layout {
        Layout::Open(n) if elements.iter().all(|e| small(heap, *e)) => {
            six_to_a_line(elements.len(), n, out, |i, out| match elements.get(i) {
                Some(e) => show(heap, code, *e, out),
                None => Ok(()),
            })?;
        }
        Layout::Open(n) => {
            out.push(b'[');
            todo.push(Piece::Text("]"));
            todo.push(Piece::Line(n));
            for (i, e) in elements.iter().enumerate().rev() {
                todo.push(Piece::Value(*e, Layout::Open(n.saturating_add(1))));
                todo.push(Piece::Line(n.saturating_add(1)));
                if i > 0 {
                    todo.push(Piece::Text(","));
                }
            }
        }
        Layout::Flat => {
            out.push(b'[');
            todo.push(Piece::Text("]"));
            for (i, e) in elements.iter().enumerate().rev() {
                todo.push(Piece::Value(*e, Layout::Flat));
                if i > 0 {
                    todo.push(Piece::Text(", "));
                }
            }
        }
    }
    Ok(())
}

/// A range like `0..3` shows as the array of its elements, `[0, 1, 2]`. Each
/// element is worked out from the range's start, so none is built.
fn range(start: i64, end: i64, layout: Layout, out: &mut Vec<u8>) -> Result<(), Stop> {
    let count = array::range_len(start, end);
    let item = |i: usize, out: &mut Vec<u8>| {
        // Before the range's end, so this is exact.
        let n = start.saturating_add_unsigned(i as u64);
        out.extend_from_slice(Digits::of(n.into()).bytes());
        Ok(())
    };
    let count = usize::try_from(count).unwrap_or(usize::MAX);
    match layout {
        Layout::Open(n) => six_to_a_line(count, n, out, item),
        Layout::Flat => {
            out.push(b'[');
            let r = (0..count).try_for_each(|i| {
                if i > 0 {
                    out.extend_from_slice(b", ");
                }
                item(i, out)
            });
            out.push(b']');
            r
        }
    }
}

/// Write `count` small elements, each written by `item`. They go on one line
/// when they fit in `LINE` columns, and otherwise six to a line, indented one
/// level past `n`. The one-line try stops as soon as it is too wide, so no
/// element is written more than twice.
fn six_to_a_line(
    count: usize,
    n: usize,
    out: &mut Vec<u8>,
    mut item: impl FnMut(usize, &mut Vec<u8>) -> Result<(), Stop>,
) -> Result<(), Stop> {
    let start = out.len();
    out.push(b'[');
    let mut fits = true;
    for i in 0..count {
        if i > 0 {
            out.extend_from_slice(b", ");
        }
        item(i, out)?;
        if out.len().saturating_sub(start) > LINE {
            fits = false;
            break;
        }
    }
    if fits {
        out.push(b']');
        if out.len().saturating_sub(start) <= LINE {
            return Ok(());
        }
    }
    out.truncate(start);
    out.push(b'[');
    line(out, n.saturating_add(1));
    for i in 0..count {
        if i > 0 {
            out.extend_from_slice(b", ");
            if i % 6 == 0 {
                line(out, n.saturating_add(1));
            }
        }
        item(i, out)?;
    }
    line(out, n);
    out.push(b']');
    Ok(())
}

/// A line break, then `n` levels of indent.
fn line(out: &mut Vec<u8>, n: usize) {
    out.push(b'\n');
    for _ in 0..n {
        out.extend_from_slice(b"  ");
    }
}

/// Whether `v` is small enough that a constructor holding only such values
/// stays on one line.
fn small(heap: &Heap, v: Value) -> bool {
    match v.view() {
        View::Int(_)
        | View::Float(_)
        | View::Nil
        | View::Bool(_)
        | View::Func(_)
        | View::Nullary(_) => true,
        View::Cell(cell) => match heap.kind(cell) {
            Some(Kind::String) => small_string(heap, v),
            Some(Kind::BigInt | Kind::Closure | Kind::Handle) => true,
            Some(Kind::Binary | Kind::BinarySlice) => small_binary(heap, v),
            Some(
                Kind::Ctor
                | Kind::Tuple
                | Kind::ArrayFlat
                | Kind::ArrayRoot
                | Kind::ArrayBranch
                | Kind::Range
                | Kind::Map
                | Kind::MapNode
                | Kind::MapCollision,
            )
            | None => false,
        },
        View::Frozen(lit) => match lit.kind() {
            LitKind::String => small_string(heap, v),
            LitKind::Binary => small_binary(heap, v),
        },
        // As every other array is, so that what holds one is laid out alike.
        View::EmptyArray => false,
    }
}

fn small_string(heap: &Heap, v: Value) -> bool {
    text::of(heap, v).is_some_and(|text| text.len() < SMALL_STRING)
}

/// Up to 8 bytes, as the old VM had it.
fn small_binary(heap: &Heap, v: Value) -> bool {
    crate::binary::bits(heap, v).is_some_and(|b| b.len.div_ceil(8) <= 8)
}

/// The names of constructor `v` and its type. The loader refuses a program that
/// does not list one it builds, so every value has them.
fn names(types: &Types, v: VariantRef) -> Result<(&TypeNames, &VariantNames), Stop> {
    let ty = types.get(&v.type_id);
    let variant = ty.and_then(|ty| ty.variants.get(usize::from(v.variant_idx)));
    ty.zip(variant)
        .ok_or_else(|| Stop::broken(Broken::NoCtor(v)))
}
