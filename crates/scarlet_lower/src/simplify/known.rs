//! What is known of a function's locals at the point a walk forward has reached.

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::hash::{BuildHasherDefault, Hasher};

use super::{Around, Each, R};
use crate::program::InternalLinkError;
use crate::typed_ir::RTy;
use crate::{CaptureIdx, ConstId, FuncIdx, GlobalSlot, LocalId, PrimOp, VariantRef};

/// A part of a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum At {
    /// A field of a constructor.
    Field(u16),
    /// An element of a tuple.
    Elem(u16),
}

impl At {
    /// The part that `op` reads, when it reads one.
    pub(super) fn of(op: PrimOp) -> Option<At> {
        if let PrimOp::Field(i) = op {
            Some(At::Field(i))
        } else if let PrimOp::TupleField(i) = op {
            Some(At::Elem(i))
        } else {
            None
        }
    }

    pub(super) fn op(self) -> PrimOp {
        match self {
            At::Field(i) => PrimOp::Field(i),
            At::Elem(i) => PrimOp::TupleField(i),
        }
    }
}

/// What a value is made as.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Ctor(VariantRef),
    Tuple,
}

/// What a local is, by what it is bound to. It holds wherever the local is in scope.
#[derive(Clone)]
pub(super) enum Made {
    Bool(bool),
    /// The other Bool than this.
    Not(LocalId),
    Const(ConstId),
    /// A constructor or a tuple of these.
    Built(Kind, Vec<LocalId>),
    /// An array of these.
    Listed(Vec<LocalId>),
    Update {
        base: LocalId,
        variant: VariantRef,
        sets: Vec<(u16, LocalId)>,
        /// The stretch it was made in ([`super::forward`]).
        stretch: u32,
    },
    Closure {
        func: FuncIdx,
        captures: Vec<LocalId>,
    },
    Part {
        of: LocalId,
        at: At,
        /// The branch it was read in.
        branch: u32,
    },
}

/// What is known of a local in the branch that a walk is in.
#[derive(Clone)]
pub(super) enum Said {
    Bool(bool),
    Variant(VariantRef),
    /// It is one of these constructors of its type.
    Among(Vec<u16>),
    /// It is this Int.
    Int(i64),
    /// It is an Int, and none of these.
    NoneOf(Vec<i64>),
    /// It is not there, and what is read of it is in these.
    Parts(Vec<(At, LocalId)>),
}

/// An operand of what is worked out.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Operand {
    Local(LocalId),
    Const(ConstId),
}

/// Something that is the same whenever it is worked out again.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Key {
    Capture(CaptureIdx),
    Global(GlobalSlot),
    One(PrimOp, Operand),
    Two(PrimOp, Operand, Operand),
    /// An Int that was worked out in this stretch ([`super::forward`]). A big one is a cell, so
    /// it is not kept for longer.
    Int(u32, PrimOp, Operand, Option<Operand>),
}

/// A hasher for keys that are a few small numbers, all the compiler's own. It mixes
/// them as FxHash does, and has its multiplier.
#[derive(Default)]
struct Mix(u64);

impl Mix {
    fn add(&mut self, n: u64) {
        let mixed = self.0.rotate_left(5) ^ n;
        self.0 = mixed.wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl Hasher for Mix {
    fn finish(&self) -> u64 {
        // What the table picks a place by is in the low bits.
        self.0 ^ (self.0 >> 32)
    }

    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|b| self.add(u64::from(*b)));
    }

    fn write_u16(&mut self, n: u16) {
        self.add(u64::from(n));
    }

    fn write_u32(&mut self, n: u32) {
        self.add(u64::from(n));
    }

    fn write_isize(&mut self, n: isize) {
        self.add(u64::from_ne_bytes(n.to_ne_bytes()));
    }
}

/// What to put back where a branch ends.
enum Undo {
    Said(LocalId, Option<Said>),
    Common(Key),
}

/// How far back a walk has gone to.
pub(super) struct Mark(usize);

/// How many updates in a row a part is looked for through.
const UPDATES: usize = 16;

pub(super) struct Known<'a> {
    around: Around<'a>,
    names: Each<Option<LocalId>>,
    made: Each<Option<Made>>,
    said: Each<Option<Said>>,
    common: HashMap<Key, LocalId, BuildHasherDefault<Mix>>,
    undo: Vec<Undo>,
}

impl<'a> Known<'a> {
    pub(super) fn new(around: Around<'a>) -> Self {
        Known {
            around,
            names: Each::new(),
            made: Each::new(),
            said: Each::new(),
            common: HashMap::default(),
            undo: Vec::new(),
        }
    }

    pub(super) fn mark(&self) -> Mark {
        Mark(self.undo.len())
    }

    /// Forget what was found since `mark`, but for what locals are bound to.
    pub(super) fn back_to(&mut self, mark: &Mark) {
        while self.undo.len() > mark.0 {
            match self.undo.pop() {
                Some(Undo::Said(l, was)) => {
                    self.said.set(l, was);
                }
                Some(Undo::Common(key)) => {
                    self.common.remove(&key);
                }
                None => {}
            }
        }
    }

    /// The local that `l` is a name for, or `l`.
    pub(super) fn name(&self, l: LocalId) -> LocalId {
        self.names.get(l).copied().flatten().unwrap_or(l)
    }

    /// Make `l` a name for `to` from here on.
    pub(super) fn call(&mut self, l: LocalId, to: LocalId) {
        self.names.set(l, Some(to));
    }

    pub(super) fn made(&self, l: LocalId) -> Option<&Made> {
        self.made.get(l)?.as_ref()
    }

    pub(super) fn make(&mut self, l: LocalId, made: Made) {
        self.made.set(l, Some(made));
    }

    /// Note `what` of `l`, until the branch ends.
    pub(super) fn say(&mut self, l: LocalId, what: Said) {
        let was = self.said.set(l, Some(what));
        self.undo.push(Undo::Said(l, was));
    }

    fn said(&self, l: LocalId) -> Option<&Said> {
        self.said.get(l)?.as_ref()
    }

    /// The constant that `l` is.
    pub(super) fn constant(&self, l: LocalId) -> Option<ConstId> {
        match self.made(l) {
            Some(Made::Const(c)) => Some(*c),
            Some(
                Made::Bool(_)
                | Made::Not(_)
                | Made::Built(..)
                | Made::Listed(_)
                | Made::Update { .. }
                | Made::Closure { .. }
                | Made::Part { .. },
            )
            | None => None,
        }
    }

    /// The Bool that `l` is.
    pub(super) fn bool(&self, l: LocalId) -> Option<bool> {
        if let Some(Said::Bool(b)) = self.said(l) {
            return Some(*b);
        }
        match self.made(l) {
            Some(Made::Bool(b)) => Some(*b),
            Some(
                Made::Not(_)
                | Made::Const(_)
                | Made::Built(..)
                | Made::Listed(_)
                | Made::Update { .. }
                | Made::Closure { .. }
                | Made::Part { .. },
            )
            | None => None,
        }
    }

    /// The constructor that `l` is.
    pub(super) fn variant(&self, l: LocalId) -> Option<VariantRef> {
        if let Some(Said::Variant(v)) = self.said(l) {
            return Some(*v);
        }
        match self.made(l) {
            Some(Made::Built(Kind::Ctor(v), _) | Made::Update { variant: v, .. }) => Some(*v),
            Some(
                Made::Built(Kind::Tuple, _)
                | Made::Listed(_)
                | Made::Bool(_)
                | Made::Not(_)
                | Made::Const(_)
                | Made::Closure { .. }
                | Made::Part { .. },
            )
            | None => None,
        }
    }

    /// The function and the captures of the closure that `l` is.
    pub(super) fn closure(&self, l: LocalId) -> Option<(FuncIdx, &[LocalId])> {
        match self.made(l) {
            Some(Made::Closure { func, captures }) => Some((*func, captures)),
            Some(
                Made::Bool(_)
                | Made::Not(_)
                | Made::Const(_)
                | Made::Built(..)
                | Made::Listed(_)
                | Made::Update { .. }
                | Made::Part { .. },
            )
            | None => None,
        }
    }

    /// The elements of the array that `l` is.
    pub(super) fn listed(&self, l: LocalId) -> Option<&[LocalId]> {
        match self.made(l) {
            Some(Made::Listed(elems)) => Some(elems),
            Some(
                Made::Bool(_)
                | Made::Not(_)
                | Made::Const(_)
                | Made::Built(..)
                | Made::Update { .. }
                | Made::Closure { .. }
                | Made::Part { .. },
            )
            | None => None,
        }
    }

    /// The constructors that `l` can be, when some of its type's are left out.
    pub(super) fn among(&self, l: LocalId) -> Option<&[u16]> {
        match self.said(l)? {
            Said::Among(all) => Some(all),
            Said::Bool(_) | Said::Variant(_) | Said::Parts(_) | Said::Int(_) | Said::NoneOf(_) => {
                None
            }
        }
    }

    /// The Int that a case says `l` is.
    pub(super) fn int(&self, l: LocalId) -> Option<i64> {
        match self.said(l)? {
            Said::Int(n) => Some(*n),
            Said::Bool(_)
            | Said::Variant(_)
            | Said::Among(_)
            | Said::Parts(_)
            | Said::NoneOf(_) => None,
        }
    }

    /// The Ints that a case says `l` is none of.
    pub(super) fn none_of(&self, l: LocalId) -> &[i64] {
        match self.said(l) {
            Some(Said::NoneOf(all)) => all,
            Some(
                Said::Bool(_) | Said::Variant(_) | Said::Among(_) | Said::Parts(_) | Said::Int(_),
            )
            | None => &[],
        }
    }

    /// Whether `l` is not there, and only its parts are.
    pub(super) fn is_apart(&self, l: LocalId) -> bool {
        matches!(self.said(l), Some(Said::Parts(_)))
    }

    /// Whether every part of `l` is in a local.
    pub(super) fn is_built(&self, l: LocalId) -> bool {
        matches!(self.made(l), Some(Made::Built(..)))
    }

    /// Whether `l`, whose type is `ty`, can be nothing but `v`.
    pub(super) fn can_only_be(&self, l: LocalId, ty: RTy, v: VariantRef) -> R<bool> {
        if let Some(is) = self.variant(l) {
            return Ok(is == v);
        }
        let only = self.around.shapes.only(self.around.pool, ty);
        Ok(only.map_err(InternalLinkError::from)? == Some(v))
    }

    /// The local that has the part `at` of `l`, without it being read.
    pub(super) fn part(&self, l: LocalId, at: At) -> Option<LocalId> {
        let mut l = l;
        for _ in 0..UPDATES {
            if let Some(Said::Parts(parts)) = self.said(l) {
                let found = parts.iter().find(|(of, _)| *of == at);
                return found.map(|(_, part)| *part);
            }
            match (self.made(l)?, at) {
                (Made::Built(Kind::Ctor(_), parts), At::Field(i))
                | (Made::Built(Kind::Tuple, parts), At::Elem(i)) => {
                    return parts.get(usize::from(i)).copied();
                }
                (Made::Update { base, sets, .. }, At::Field(i)) => {
                    if let Some((_, part)) = sets.iter().find(|(set, _)| *set == i) {
                        return Some(*part);
                    }
                    let base = *base;
                    // To read it of the base here would hold the base for longer.
                    if let Some(read) = self.common(self.part_key(base, at)) {
                        return Some(read);
                    }
                    l = base;
                }
                (
                    Made::Built(..)
                    | Made::Listed(_)
                    | Made::Update { .. }
                    | Made::Bool(_)
                    | Made::Not(_)
                    | Made::Const(_)
                    | Made::Closure { .. }
                    | Made::Part { .. },
                    At::Field(_) | At::Elem(_),
                ) => return None,
            }
        }
        None
    }

    fn operand(&self, l: LocalId) -> Operand {
        match self.constant(l) {
            Some(c) => Operand::Const(c),
            None => Operand::Local(l),
        }
    }

    fn part_key(&self, l: LocalId, at: At) -> Key {
        Key::One(at.op(), self.operand(l))
    }

    /// The key of `op` of `args`, which is in the stretch `here`, when it makes no cell or may
    /// make only a big Int, and is the same each time.
    pub(super) fn key(&self, op: PrimOp, args: &[LocalId], here: u32) -> Option<Key> {
        let int = matches!(
            op,
            PrimOp::IntAdd
                | PrimOp::IntSub
                | PrimOp::IntMul
                | PrimOp::IntDiv
                | PrimOp::IntRem
                | PrimOp::IntNeg
        );
        if int {
            let (a, rest) = args.split_first()?;
            let b = rest.first().map(|b| self.operand(*b));
            return Some(Key::Int(here, op, self.operand(*a), b));
        }
        let reads = matches!(
            op,
            PrimOp::IntEq
                | PrimOp::IntNe
                | PrimOp::IntLt
                | PrimOp::IntLe
                | PrimOp::IntGt
                | PrimOp::IntGe
                | PrimOp::FloatAdd
                | PrimOp::FloatSub
                | PrimOp::FloatMul
                | PrimOp::FloatDiv
                | PrimOp::FloatRem
                | PrimOp::FloatNeg
                | PrimOp::FloatLt
                | PrimOp::FloatLe
                | PrimOp::FloatGt
                | PrimOp::FloatGe
                | PrimOp::Not
                | PrimOp::TupleField(_)
                | PrimOp::Field(_)
                | PrimOp::ArrayLen
        );
        if !reads {
            return None;
        }
        match args {
            [a] => Some(Key::One(op, self.operand(*a))),
            [a, b] => Some(Key::Two(op, self.operand(*a), self.operand(*b))),
            _ => None,
        }
    }

    /// The local that has what `key` is for.
    pub(super) fn common(&self, key: Key) -> Option<LocalId> {
        self.common.get(&key).copied()
    }

    /// Note that `l` has what `key` is for, until the branch ends.
    pub(super) fn find(&mut self, key: Key, l: LocalId) {
        if let Entry::Vacant(place) = self.common.entry(key) {
            place.insert(l);
            self.undo.push(Undo::Common(key));
        }
    }
}
