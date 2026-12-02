//! Typed IR is what lowering builds from the checker's typed tree, and what
//! `lower` turns into Core IR.
//!
//! Every decision the checker made is stored as a field on the node: the type,
//! the resolved field index, the resolved variant and the resolved call target.
//! So `lower` never resolves anything again and needs no side table.
//!
//! What's missing matters just as much. There is no `ErrorNode`, because a
//! `TypedProgram` is only built for a module with no diagnostics, so `lower`
//! never has to fail. There is no unsolved type variable (see [`rty`]) and no
//! `Span`.
//!
//! This is a tree, not a spine of `Let`s. Turning it into ANF (A-normal form,
//! where every intermediate value gets a name) is still `lower`'s job, and
//! `Match` patterns keep their nesting for `matching` to make a decision tree of
//! (docs/core-ir-spec.md §IR).

pub use scarlet_ir::rty::{RSlice, RTy, ResolvedNode, ResolvedPool};

use std::collections::BTreeMap;

use scarlet_ir::TypeId;
use scarlet_ir::core_ir::{ConstId, FuncIdx, PrimOp, ProbeOp, VariantRef};
use scarlet_ir::intrinsic::Intrinsic;
use scarlet_ir::rty::ForeignRTy;

/// A binding introduced by a `TypedFn`'s parameter list, a `let`, or a
/// pattern. The ids in a function are dense: `BindingId(i)` exists for every
/// `i < TypedFn::binds`. It is not a `core_ir::LocalId`: `lower` mints those in
/// ANF evaluation order and maps each `BindingId` onto one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BindingId(pub(crate) usize);

impl std::fmt::Display for BindingId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "${}", self.0)
    }
}

pub use scarlet_ir::core_ir::{CaptureIdx, GlobalSlot};

/// A name bound to a value, with the type the checker gave it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TypedBind {
    pub(crate) id: BindingId,
    /// Whether the source names it, as opposed to a temporary lowering made.
    /// A named `let` on a function's outermost spine keeps a local of its own.
    pub(crate) named: bool,
    pub(crate) ty: RTy,
    /// `Some(slot)` when this binding is module-level and must land in that
    /// entry-frame slot, because fn bodies read it from there.
    pub(crate) global: Option<GlobalSlot>,
}

/// Where a value reference reads from at runtime. Names are already resolved,
/// so this holds no name, only where to load from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueRef {
    /// A [`TypedBind`] in the current function.
    Local(BindingId),
    /// An entry-frame slot. A top-level `fn` referenced as a *value* loads this
    /// way even inside itself; self-*calls* are [`TypedCallee::SelfRec`].
    Global(GlobalSlot),
    /// A value captured from the enclosing frame.
    Capture(CaptureIdx),
    /// The current closure itself.
    SelfClosure,
}

/// A resolved call target.
#[derive(Debug, Clone, PartialEq)]
pub enum TypedCallee {
    /// A top-level function, by index into [`TypedProgram::fns`].
    Known(FuncIdx),
    /// The function currently being lowered.
    SelfRec,
    /// A `@vm` builtin: the call *is* the intrinsic.
    Builtin { intrinsic: Intrinsic },
    /// A closure value computed at runtime.
    Dynamic(Box<TypedExpr>),
}

/// One element of an array literal.
#[derive(Debug, Clone, PartialEq)]
pub enum TypedArrayElem {
    Elem(TypedExpr),
    Spread(TypedExpr),
}

/// One piece of a `"a${b}c"` interpolation. Literal pieces are already pooled.
#[derive(Debug, Clone, PartialEq)]
pub enum TypedInterpPart {
    Str(ConstId),
    Expr(TypedExpr),
}

/// One `<<..>>` segment in *value* position. Each yields a `Binary`.
#[derive(Debug, Clone, PartialEq)]
pub enum TypedBinSeg {
    /// `v:size` encodes an integer into `bits` bits. The elaborator has
    /// already folded the `unit` multiplier and the default width into `bits`.
    Int { value: TypedExpr, bits: TypedExpr },
    /// `v:binary` passes the value through, or takes its leading `bits` bits.
    Binary {
        value: TypedExpr,
        bits: Option<TypedExpr>,
    },
    /// `v:utf8` encodes a string.
    Utf8 { value: TypedExpr },
}

/// The `..` tail of an array or binary pattern.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PatRest {
    /// With no `..`, the length must match exactly.
    None,
    /// A `..` with no binding makes the length a lower bound.
    Discard,
    /// `..rest` binds the remainder.
    Bind(TypedBind),
}

/// One `<<..>>` segment in *pattern* position.
#[derive(Debug, Clone, PartialEq)]
pub enum TypedBinPatSeg {
    /// `<<"lit">>` matches the literal's UTF-8 bytes as a prefix. `bits` is its
    /// width, pooled at elaboration time because `lower` has no pool.
    Utf8Literal { bytes: ConstId, bits: ConstId },
    /// `v:utf8` reads one variable-width codepoint.
    Utf8 { value: TypedPat },
    /// `v:size` reads `bits` bits as an integer.
    Int { bits: TypedExpr, value: TypedPat },
    /// `v:binary` reads `bits` bits as a binary, or the whole remainder when
    /// `bits` is `None`.
    Binary {
        bits: Option<TypedExpr>,
        value: TypedPat,
    },
}

/// A match pattern with every constructor and literal resolved. It keeps its
/// nesting, and `lower` flattens it.
#[derive(Debug, Clone, PartialEq)]
pub enum TypedPat {
    Wild {
        ty: RTy,
    },
    Bind(TypedBind),
    /// A number or string literal, already pooled.
    Lit {
        ty: RTy,
        value: ConstId,
    },
    /// `fields` has exactly the constructor's arity, in declared-field order.
    /// A slot no source argument filled is a [`TypedPat::Wild`].
    Ctor {
        ty: RTy,
        variant: VariantRef,
        fields: Vec<TypedPat>,
    },
    Tuple {
        ty: RTy,
        elems: Vec<TypedPat>,
    },
    Array {
        ty: RTy,
        /// The element type, projected out of `ty` by the elaborator so
        /// `lower` never asks the pool for `Array(T)`'s `T`.
        elem_ty: RTy,
        prefix: Vec<TypedPat>,
        rest: PatRest,
    },
    Bin {
        ty: RTy,
        /// The pooled `Int` `0`, where `lower`'s `<<>>` walk starts its bit
        /// cursor.
        zero: ConstId,
        segs: Vec<TypedBinPatSeg>,
        rest: PatRest,
    },
    Or {
        ty: RTy,
        alts: Vec<TypedPat>,
    },
    /// `lo..hi`, both already pooled as `Int` constants.
    Range {
        ty: RTy,
        lo: ConstId,
        hi: ConstId,
    },
}

impl TypedPat {
    pub(crate) fn ty(&self) -> RTy {
        match self {
            TypedPat::Wild { ty }
            | TypedPat::Lit { ty, .. }
            | TypedPat::Ctor { ty, .. }
            | TypedPat::Tuple { ty, .. }
            | TypedPat::Array { ty, .. }
            | TypedPat::Bin { ty, .. }
            | TypedPat::Or { ty, .. }
            | TypedPat::Range { ty, .. } => *ty,
            TypedPat::Bind(b) => b.ty,
        }
    }
}

/// One arm of a `match`. The checker has already proven the match exhaustive.
#[derive(Debug, Clone, PartialEq)]
pub struct TypedArm {
    pub(crate) pat: TypedPat,
    pub(crate) guard: Option<TypedExpr>,
    pub(crate) body: TypedExpr,
}

/// A typechecked expression. Every node carries its resolved type.
///
/// There is deliberately no `ErrorNode` and no unresolved name. There is no
/// `Or` expression either: the elaborator knows the `Option`/`Result` shape, so
/// it builds the `Match` instead.
#[derive(Debug, Clone, PartialEq)]
pub enum TypedExpr {
    /// A pooled literal: number, string, or binary.
    Const {
        ty: RTy,
        value: ConstId,
    },
    /// `Nil`, the value of an empty block or of one that ends in a statement.
    Nil {
        ty: RTy,
    },
    Var {
        ty: RTy,
        place: ValueRef,
    },
    /// `bind = init; body`. Blocks are right-nested `Let`s, so `ty` (always
    /// `body`'s type) is stored instead of found by recursion. That keeps
    /// [`TypedExpr::ty`] O(1) on a spine thousands of bindings long.
    Let {
        ty: RTy,
        bind: TypedBind,
        init: Box<TypedExpr>,
        body: Box<TypedExpr>,
    },
    /// `effect; body`, where `effect` is a non-tail expression run for its
    /// side effect.
    Seq {
        ty: RTy,
        effect: Box<TypedExpr>,
        body: Box<TypedExpr>,
    },
    /// A binary operator, already specialised against the operand's resolved
    /// primitive (`IntAdd` rather than `Add`). Never `&&`/`||`.
    Binary {
        ty: RTy,
        op: PrimOp,
        lhs: Box<TypedExpr>,
        rhs: Box<TypedExpr>,
    },
    /// `!x` or `-x`, specialised the same way (`IntNeg`/`FloatNeg`/`Neg`).
    Unary {
        ty: RTy,
        op: PrimOp,
        operand: Box<TypedExpr>,
    },
    /// `a && b`. This is control flow rather than an operator, because `b` is
    /// not evaluated when `a` is false.
    And {
        ty: RTy,
        lhs: Box<TypedExpr>,
        rhs: Box<TypedExpr>,
    },
    /// `a || b`.
    Or {
        ty: RTy,
        lhs: Box<TypedExpr>,
        rhs: Box<TypedExpr>,
    },
    Tuple {
        ty: RTy,
        elems: Vec<TypedExpr>,
    },
    TupleIndex {
        ty: RTy,
        recv: Box<TypedExpr>,
        idx: usize,
    },
    /// Field `idx` of `recv`, where every variant `recv` could be holds it.
    /// A `.field` whose variants hold it in different slots is a
    /// [`TypedExpr::Match`] instead, which reads each variant's own.
    Field {
        ty: RTy,
        recv: Box<TypedExpr>,
        idx: usize,
    },
    /// `args` is exactly the variant's arity, in declared-field order. The
    /// elaborator has reordered labels, and expanded a `..base` spread that is
    /// no [`TypedExpr::Update`] into [`TypedExpr::Field`] projections.
    Ctor {
        ty: RTy,
        variant: VariantRef,
        args: Vec<TypedExpr>,
    },
    /// `base`, which is a `variant`, with some of its fields set to others.
    /// The lowering may hold `base` until the fields in `sets` are computed
    /// (`update.rs`).
    Update {
        ty: RTy,
        variant: VariantRef,
        base: Box<TypedExpr>,
        /// Each field that is set, by its index, in the order they are written.
        /// There is at least one.
        sets: Vec<(u16, TypedExpr)>,
    },
    Array {
        ty: RTy,
        elems: Vec<TypedArrayElem>,
    },
    /// What may not be there: `xs[i]`, `xs[a..b]`, and a call of a built-in that asks
    /// a [`ProbeOp`]. A value of type `found` is what it finds.
    Probe {
        ty: RTy,
        op: ProbeOp,
        args: Vec<TypedExpr>,
        found: RTy,
        gives: Gives,
    },
    /// `start..end` as a value.
    Range {
        ty: RTy,
        start: Box<TypedExpr>,
        end: Box<TypedExpr>,
    },
    Interp {
        ty: RTy,
        parts: Vec<TypedInterpPart>,
    },
    /// `<<..>>`. It is never empty, because an empty binary literal elaborates
    /// to a [`TypedExpr::Const`].
    BinLit {
        ty: RTy,
        segs: Vec<TypedBinSeg>,
    },
    /// A closure over `func_idx` and the captured values. A constructor or
    /// builtin wrapped by eta expansion, as in `map(Some, xs)`, is this node
    /// with no captures.
    Closure {
        ty: RTy,
        func_idx: FuncIdx,
        captures: Vec<TypedExpr>,
    },
    Call {
        ty: RTy,
        callee: TypedCallee,
        args: Vec<TypedExpr>,
    },
    If {
        ty: RTy,
        cond: Box<TypedExpr>,
        then: Box<TypedExpr>,
        els: Box<TypedExpr>,
    },
    Match {
        ty: RTy,
        scrut: Box<TypedExpr>,
        arms: Vec<TypedArm>,
    },
}

/// What the value of a [`TypedExpr::Probe`] is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Gives {
    /// `Some` of what it finds, or `None`.
    Option,
    /// `Ok` of what it finds, or `Err` of a `Nil`, which is of type `nil`.
    Result { nil: RTy },
    /// What it finds, or else its first operand.
    OrFirst,
}

impl TypedExpr {
    /// The resolved type of this expression. Every arm is a field read, so this
    /// never recurses and never walks a `Let` spine.
    pub(crate) fn ty(&self) -> RTy {
        match self {
            TypedExpr::Const { ty, .. }
            | TypedExpr::Nil { ty }
            | TypedExpr::Var { ty, .. }
            | TypedExpr::Let { ty, .. }
            | TypedExpr::Seq { ty, .. }
            | TypedExpr::Binary { ty, .. }
            | TypedExpr::Unary { ty, .. }
            | TypedExpr::And { ty, .. }
            | TypedExpr::Or { ty, .. }
            | TypedExpr::Tuple { ty, .. }
            | TypedExpr::TupleIndex { ty, .. }
            | TypedExpr::Field { ty, .. }
            | TypedExpr::Ctor { ty, .. }
            | TypedExpr::Update { ty, .. }
            | TypedExpr::Array { ty, .. }
            | TypedExpr::Probe { ty, .. }
            | TypedExpr::Range { ty, .. }
            | TypedExpr::Interp { ty, .. }
            | TypedExpr::BinLit { ty, .. }
            | TypedExpr::Closure { ty, .. }
            | TypedExpr::Call { ty, .. }
            | TypedExpr::If { ty, .. }
            | TypedExpr::Match { ty, .. } => *ty,
        }
    }
}

/// One typechecked function.
///
/// Nested closures and eta wrappers are ordinary entries in
/// [`TypedProgram::fns`], so a `TypedFn` never contains another.
#[derive(Debug, Clone, PartialEq)]
pub struct TypedFn {
    pub(crate) params: Vec<TypedBind>,
    pub(crate) ret: RTy,
    pub(crate) body: TypedExpr,
    /// How many [`BindingId`]s this function minted, params included, so a
    /// consumer can hold a dense `BindingId → LocalId` map in a `Vec`.
    ///
    /// Each function has its own counter. A nested closure is a separate
    /// [`TypedFn`] whose ids start again at zero, and it reaches an enclosing
    /// binding through [`ValueRef::Capture`].
    pub(crate) binds: usize,
}

/// The few [`RTy`]s `lower` needs for the temporaries it introduces, such as a
/// `<<>>` walk's bit cursor or an interpolation's stringified parts.
///
/// Those locals have no [`TypedExpr`] to read a type from, and the pool can't
/// change by the time `lower` runs, so the elaborator interns them up front.
/// They must be the *real* prelude nodes, because what is dropped is decided by
/// what the pool says of them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TempTys {
    pub(crate) int: RTy,
    pub(crate) bool: RTy,
    pub(crate) string: RTy,
    pub(crate) binary: RTy,
    /// `(Int, Int)`, the `(codepoint, bits)` result of `PrimOp::BinaryReadUtf8`.
    pub(crate) int_pair: RTy,
}

/// The constructors of each named type.
#[derive(Debug, Default)]
pub(crate) struct Shapes(BTreeMap<TypeId, Shape>);

#[derive(Debug, Default)]
pub(crate) struct Shape {
    /// How many fields each constructor has, in order.
    fields: Vec<usize>,
    /// How many of them have any.
    with_fields: usize,
}

impl Shapes {
    /// The shapes of types that have constructors with so many fields each.
    pub(crate) fn new(of: impl IntoIterator<Item = (TypeId, Vec<usize>)>) -> Self {
        let shape = |fields: Vec<usize>| Shape {
            with_fields: fields.iter().filter(|n| **n > 0).count(),
            fields,
        };
        Shapes(of.into_iter().map(|(ty, f)| (ty, shape(f))).collect())
    }

    /// The shape of `ty`, when it is a type with constructors.
    pub(crate) fn of(&self, ty: TypeId) -> Option<&Shape> {
        self.0.get(&ty).filter(|shape| !shape.fields.is_empty())
    }

    /// The constructor that each value of type `ty` is, when it is a type with no other.
    pub(crate) fn only(
        &self,
        pool: &ResolvedPool,
        ty: RTy,
    ) -> Result<Option<VariantRef>, ForeignRTy> {
        let shape = pool.con_id(ty)?.and_then(|id| Some((id, self.of(id)?)));
        let only = shape.filter(|(_, shape)| shape.variants() == 1);
        Ok(only.map(|(type_id, _)| VariantRef {
            type_id,
            variant_idx: 0,
        }))
    }
}

impl Shape {
    /// How many constructors there are.
    pub(crate) fn variants(&self) -> usize {
        self.fields.len()
    }

    /// How many constructors have fields.
    pub(crate) fn with_fields(&self) -> usize {
        self.with_fields
    }

    /// How many fields constructor `variant` has.
    pub(crate) fn fields(&self, variant: u16) -> Option<usize> {
        self.fields.get(usize::from(variant)).copied()
    }
}

/// Call `f` with `e` and every expression in it, those in patterns among them, in
/// no set order.
pub(crate) fn each_expr<'e>(e: &'e TypedExpr, mut f: impl FnMut(&'e TypedExpr)) {
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        f(e);
        match e {
            TypedExpr::Const { .. } | TypedExpr::Nil { .. } | TypedExpr::Var { .. } => {}
            TypedExpr::Let { init, body, .. } => work.extend([&**init, &**body]),
            TypedExpr::Seq { effect, body, .. } => work.extend([&**effect, &**body]),
            TypedExpr::Binary { lhs, rhs, .. }
            | TypedExpr::And { lhs, rhs, .. }
            | TypedExpr::Or { lhs, rhs, .. } => work.extend([&**lhs, &**rhs]),
            TypedExpr::Unary { operand: of, .. }
            | TypedExpr::TupleIndex { recv: of, .. }
            | TypedExpr::Field { recv: of, .. } => work.push(of),
            TypedExpr::Tuple { elems: all, .. }
            | TypedExpr::Ctor { args: all, .. }
            | TypedExpr::Probe { args: all, .. }
            | TypedExpr::Closure { captures: all, .. } => work.extend(all),
            TypedExpr::Update { base, sets, .. } => {
                work.push(base);
                work.extend(sets.iter().map(|(_, value)| value));
            }
            TypedExpr::Array { elems, .. } => work.extend(elems.iter().map(|e| match e {
                TypedArrayElem::Elem(e) | TypedArrayElem::Spread(e) => e,
            })),
            TypedExpr::Range { start, end, .. } => work.extend([&**start, &**end]),
            TypedExpr::Interp { parts, .. } => work.extend(parts.iter().filter_map(|p| match p {
                TypedInterpPart::Str(_) => None,
                TypedInterpPart::Expr(e) => Some(e),
            })),
            TypedExpr::BinLit { segs, .. } => {
                for seg in segs {
                    match seg {
                        TypedBinSeg::Int { value, bits } => work.extend([value, bits]),
                        TypedBinSeg::Binary { value, bits } => {
                            work.push(value);
                            work.extend(bits);
                        }
                        TypedBinSeg::Utf8 { value } => work.push(value),
                    }
                }
            }
            TypedExpr::Call { callee, args, .. } => {
                match callee {
                    TypedCallee::Dynamic(callee) => work.push(callee),
                    TypedCallee::Known(_) | TypedCallee::SelfRec | TypedCallee::Builtin { .. } => {}
                }
                work.extend(args);
            }
            TypedExpr::If {
                cond, then, els, ..
            } => work.extend([&**cond, &**then, &**els]),
            TypedExpr::Match { scrut, arms, .. } => {
                work.push(scrut);
                for arm in arms {
                    each_size(&arm.pat, &mut |size| work.push(size));
                    work.extend(&arm.guard);
                    work.push(&arm.body);
                }
            }
        }
    }
}

/// Call `f` with every size that a segment of a `<<>>` pattern in `p` gives.
pub(crate) fn each_size<'p>(p: &'p TypedPat, f: &mut impl FnMut(&'p TypedExpr)) {
    match p {
        TypedPat::Wild { .. }
        | TypedPat::Bind(_)
        | TypedPat::Lit { .. }
        | TypedPat::Range { .. } => {}
        TypedPat::Ctor { fields: ps, .. }
        | TypedPat::Tuple { elems: ps, .. }
        | TypedPat::Or { alts: ps, .. }
        | TypedPat::Array { prefix: ps, .. } => ps.iter().for_each(|p| each_size(p, f)),
        TypedPat::Bin { segs, .. } => {
            for seg in segs {
                match seg {
                    TypedBinPatSeg::Utf8Literal { .. } => {}
                    TypedBinPatSeg::Utf8 { value } => each_size(value, f),
                    TypedBinPatSeg::Int { bits, value } => {
                        f(bits);
                        each_size(value, f);
                    }
                    TypedBinPatSeg::Binary { bits, value } => {
                        bits.iter().for_each(&mut *f);
                        each_size(value, f);
                    }
                }
            }
        }
    }
}

/// Call `add` with each binding that `e` reads, once for each time it does.
pub(crate) fn each_read(e: &TypedExpr, mut add: impl FnMut(BindingId)) {
    each_expr(e, |e| {
        if let TypedExpr::Var {
            place: ValueRef::Local(b),
            ..
        } = e
        {
            add(*b);
        }
    });
}

/// Every [`TypedBind`] `p` introduces, in left-to-right order, each listed
/// once however many or-alternatives mention it.
pub(crate) fn pat_binds(p: &TypedPat) -> Vec<TypedBind> {
    let mut out = Vec::new();
    collect_binds(p, &mut out);
    out
}

fn push_bind(out: &mut Vec<TypedBind>, b: TypedBind) {
    if !out.iter().any(|x| x.id == b.id) {
        out.push(b);
    }
}

fn collect_binds(p: &TypedPat, out: &mut Vec<TypedBind>) {
    match p {
        TypedPat::Wild { .. } | TypedPat::Lit { .. } | TypedPat::Range { .. } => {}
        TypedPat::Bind(b) => push_bind(out, *b),
        TypedPat::Ctor { fields: ps, .. }
        | TypedPat::Tuple { elems: ps, .. }
        | TypedPat::Or { alts: ps, .. } => ps.iter().for_each(|q| collect_binds(q, out)),
        TypedPat::Array { prefix, rest, .. } => {
            prefix.iter().for_each(|q| collect_binds(q, out));
            collect_rest(rest, out);
        }
        TypedPat::Bin { segs, rest, .. } => {
            for s in segs {
                match s {
                    TypedBinPatSeg::Utf8Literal { .. } => {}
                    TypedBinPatSeg::Utf8 { value }
                    | TypedBinPatSeg::Int { value, .. }
                    | TypedBinPatSeg::Binary { value, .. } => collect_binds(value, out),
                }
            }
            collect_rest(rest, out);
        }
    }
}

fn collect_rest(rest: &PatRest, out: &mut Vec<TypedBind>) {
    if let PatRest::Bind(b) = rest {
        push_bind(out, *b);
    }
}
