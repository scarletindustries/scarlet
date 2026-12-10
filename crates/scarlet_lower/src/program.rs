//! Lowering a whole program: every module's typed tree, in dependency order,
//! turned into one [`Program`]. It runs in steps, each making a value the
//! later ones read:
//!
//! 1. [`Ids`] hands out a [`TypeId`] for every nominal type, an [`RTy`] for
//!    every type, and a [`ConstId`] for every constant, as translation asks.
//! 2. [`Prelude`] finds the types and constructors lowering builds itself,
//!    before anything else, so none of them is ever a placeholder.
//! 3. [`Symbols`] gives every module function its [`FuncIdx`] and every
//!    module-level value its [`GlobalSlot`], before any body is made, so a
//!    body can name anything.
//! 4. Each body is translated. A lambda or wrapper it makes is [`Minted`]
//!    when it is finished, and takes the index that gives it.
//! 5. The pool is frozen, and every body is lowered against it.
//! 6. Each function is simplified, with the bodies of others in the places of calls
//!    ([`inline`]), and given its counts.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::sync::Arc;

use scarlet_check::CleanModule;
use scarlet_check::typed::{BinderId, Expr, ExprKind, FnBody, Function, TypedModule, Var};
use scarlet_ir::TypeId;
use scarlet_ir::core_ir::{
    Abi, AddressTypes, Borrows, CaptureIdx, CloneName, CloneOf, Const, ConstId, CoreFn, FuncIdx,
    GlobalSlot, HttpTypes, IoErrors, JoinId, JsonTypes, Level, LocalId, LoweredFn, NetTypes,
    Origin, ParseReasons, ProbeOp, Program, Radix, Rule, Simplified, TlsTypes, TypeNames,
    VariantNames, VariantRef, Within,
};
use scarlet_ir::rty::{ForeignRTy, PrimIds, RTy, Repr, ResolvedPool};
use scarlet_ir::tivec::{Idx, TiVec};
use scarlet_types::def::{TypeBody, TypeDef, VariantDef};
use scarlet_types::engine::NotInEngine;
use scarlet_types::known::Known;
use scarlet_types::name::{CtorName, ModuleKey, Name, TypeName, ValueName};
use scarlet_types::ty::Type;

use crate::borrow::{Lending, Version};
use crate::immediates::Immediates;
use crate::inline::{Cloned, Code, Host, Parts, Passes};
use crate::lower::{Around, Lowered};
use crate::matching::Allowance;
use crate::quiet::Quiet;
use crate::reach::Reach;
use crate::simplify::{Body, Done, Outcome};
use crate::specialise::{Key, Shape};
use crate::split::{self, Split};
use crate::typed_ir::{BindingId, Shapes, TempTys, TypedFn};
use crate::{
    append, handed, immediates, inline, lower, rc, simplify, sink, tail_args, told, unbox,
};

/// Where lowering reads a type's definition.
pub trait TypeDefs {
    fn type_def(&self, name: &TypeName) -> Option<&TypeDef>;
}

/// Why a program can't be built.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinkError {
    /// The prelude has no constructor `ctor` of `ty`, which lowering builds
    /// values of itself.
    MissingPreludeCtor { ty: TypeName, ctor: &'static str },
    /// The program has more of something than a Core IR id can name.
    TooMany(Table),
    /// Lowering met something a checked program can't hold. It is a bug in
    /// the compiler, never in the program.
    Internal(InternalLinkError),
}

/// A table whose ids are 32 bits wide in Core IR.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Table {
    /// Named types, by `TypeId`.
    TypeNames,
    /// Type nodes in the program's pool, by `RTy`.
    Types,
    /// Constants, by `ConstId`.
    Constants,
    /// One function's locals, by `LocalId`.
    Locals,
    /// Functions, by `FuncIdx`.
    Functions,
    /// One function's join points, by `JoinId`.
    Joins,
    /// Global slots, by `GlobalSlot`.
    Globals,
    /// One closure's captures, by `CaptureIdx`.
    Captures,
}

impl fmt::Display for Table {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Table::TypeNames => "named types",
            Table::Types => "types",
            Table::Constants => "constants",
            Table::Locals => "locals in one function",
            Table::Functions => "functions",
            Table::Joins => "join points in one function",
            Table::Globals => "globals",
            Table::Captures => "captures in one closure",
        })
    }
}

/// What lowering found that a checked program can't hold.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InternalLinkError {
    /// A body names a function that has no index.
    NoFunction(ValueName),
    /// A function that the program does not have is to be simplified.
    NoBody(FuncIdx),
    /// So is a toplevel.
    NoToplevel(usize),
    /// A body reads a const that has no slot.
    NoConst(ValueName),
    /// The program has no modules, so no entry.
    NoEntryModule,
    /// Something called or made as a function has a type that isn't a
    /// function's.
    NotAFunction(RTy),
    /// A binder is bound in a function that doesn't bind it.
    UnownedBinder(Name),
    /// A clean module holds a node the checker marked as an error.
    ErrorNode,
    /// A spread fills a field slot its constructor doesn't have.
    NoFieldSlot { ctor: CtorName, slot: usize },
    /// A spread sits after more arguments than its constructor was given.
    NoSpreadPlace { ctor: CtorName, at: usize },
    /// A named type that no module of the program defines, or that is only
    /// another name for a type. Nothing says what its values are.
    NoRepr(TypeName),
    /// A field is read from a value whose type isn't a named type.
    FieldOfUnnamed(Type),
    /// A named type has no variant at this index.
    NoVariant { ty: TypeName, variant: usize },
    /// An `or` on a `Result` whose type has no error argument.
    ResultWithoutError(RTy),
    /// An array pattern on a value whose type isn't an array.
    NotAnArray(RTy),
    /// What may not be there is asked for as a value of a type that does not say what
    /// it would be.
    ProbeType(ProbeOp, RTy),
    /// A probe that gives back its first operand has none.
    ProbeOperands(ProbeOp),
    /// Core IR reads a local `lower` never gave a type.
    UntypedLocal(LocalId),
    /// Nothing says what becomes of the local where it is read.
    Unmarked(LocalId),
    /// A jump goes to a join that nothing around it declares.
    UnboundJoin(JoinId),
    /// A jump passes something else than the join that it goes to takes.
    JumpArgs(JoinId),
    /// A pattern asks for a constant that is no number and no text.
    OddLiteral(ConstId),
    /// A range pattern has an end that is no Int.
    OddBound(ConstId),
    /// The patterns that one part of a matched value has to fit are of different
    /// kinds.
    OddPattern,
    /// A row of a match is not what the tree that is made from it asks for.
    OddRow,
    /// A match reads this part of its value, and nothing made it.
    NoPlace(usize),
    /// A match goes on at these rows behind others, and they are nowhere.
    NoRest(usize),
    /// An alternative of this or-pattern goes on where none of them comes together.
    NoAny(usize),
    /// A match finds this arm, which it does not have.
    NoMatchArm(usize),
    /// The pass that states counts came out of a join's body that it had not gone into.
    NotAround(JoinId),
    /// A body that is put in the place of a call reads this capture, which the closure that
    /// is called does not hold.
    NoCapture(CaptureIdx),
    /// A body that calls itself was put in the place of a call.
    SelfCopied,
    /// A toplevel was put in the place of a call.
    ToplevelCopied,
    /// A pass that runs before functions give back parts met a body that does.
    PartsTooSoon,
    /// A worker returns this, which is no tuple that it builds.
    NotParts(LocalId),
    /// A body reads a binding where no binding of it is in scope.
    UnboundBinding(BindingId),
    /// A body names a binding past the end of its function's binder table.
    BindingOutOfRange(BindingId),
    /// A field or element index too wide for an instruction to carry.
    IndexTooWide(usize),
    /// A body names a binder its module never made.
    UnknownBinder(BinderId),
    /// A type that isn't in the pool lowering builds.
    ForeignRTy(ForeignRTy),
    /// A type that isn't in its module's frozen types.
    NotInEngine(NotInEngine),
}

impl From<ForeignRTy> for InternalLinkError {
    fn from(e: ForeignRTy) -> Self {
        InternalLinkError::ForeignRTy(e)
    }
}

impl From<NotInEngine> for InternalLinkError {
    fn from(e: NotInEngine) -> Self {
        InternalLinkError::NotInEngine(e)
    }
}

impl From<InternalLinkError> for LinkError {
    fn from(e: InternalLinkError) -> Self {
        LinkError::Internal(e)
    }
}

impl fmt::Display for LinkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LinkError::MissingPreludeCtor { ctor, .. } => {
                write!(f, "prelude: constructor '{ctor}' is required")
            }
            LinkError::TooMany(t) => {
                write!(f, "the program has more {t} than a 32-bit id can name")
            }
            LinkError::Internal(e) => write!(f, "internal compiler error: {e}"),
        }
    }
}

impl fmt::Display for InternalLinkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use InternalLinkError as E;
        match self {
            E::NoFunction(v) => write!(f, "no function `{}::{}`", v.module, v.name),
            E::NoBody(i) => write!(f, "{i}, which has no body"),
            E::NoToplevel(i) => write!(f, "toplevel {i}, which no module has"),
            E::NoConst(v) => write!(f, "no const `{}::{}`", v.module, v.name),
            E::NoEntryModule => write!(f, "a program with no entry module"),
            E::NotAFunction(t) => write!(f, "type :{} isn't a function's", t.0),
            E::UnownedBinder(n) => write!(f, "`{n}` is bound in a function that doesn't own it"),
            E::ErrorNode => write!(f, "a clean module holds an error node"),
            E::NoFieldSlot { ctor, slot } => write!(
                f,
                "a spread fills field {slot} of variant {} of `{}`, which has no such field",
                ctor.variant,
                ctor.type_name.name()
            ),
            E::NoSpreadPlace { ctor, at } => write!(
                f,
                "a spread sits after {at} arguments of variant {} of `{}`, which was given fewer",
                ctor.variant,
                ctor.type_name.name()
            ),
            E::NoRepr(t) => write!(f, "nothing says what a value of `{}` is", t.name()),
            E::FieldOfUnnamed(t) => write!(f, "a field read from a value of type `{t}`"),
            E::NoVariant { ty, variant } => {
                write!(f, "`{}` has no variant {variant}", ty.name())
            }
            E::ResultWithoutError(t) => {
                write!(f, "an `or` on a Result, type :{}, with no error type", t.0)
            }
            E::NotAnArray(t) => {
                write!(f, "an array pattern on type :{}, which isn't an array", t.0)
            }
            E::ProbeType(op, t) => {
                write!(f, "{op:?} as a value of type :{}, which holds none", t.0)
            }
            E::ProbeOperands(op) => write!(f, "{op:?} of nothing"),
            E::UntypedLocal(l) => write!(f, "local {l} has no type"),
            E::Unmarked(l) => write!(f, "nothing says what becomes of local {l} where it is read"),
            E::JumpArgs(j) => write!(f, "a jump to join {j} that passes what it does not take"),
            E::UnboundJoin(j) => write!(f, "a jump to join {j}, which nothing declares"),
            E::OddLiteral(c) => write!(f, "a pattern's literal, {c}, is no number and no text"),
            E::OddBound(c) => write!(f, "an end of a range pattern, {c}, is no Int"),
            E::OddPattern => write!(f, "a pattern of one kind of value among those of another"),
            E::OddRow => write!(f, "a row of a match is not what its tree asks for"),
            E::NoPlace(i) => write!(f, "a match reads part {i} of its value, which nothing made"),
            E::NoRest(i) => write!(f, "a match goes on at rows {i}, which are nowhere"),
            E::NoAny(i) => write!(f, "or-pattern {i} of a match does not come together"),
            E::NoMatchArm(i) => write!(f, "a match finds arm {i}, which it does not have"),
            E::NotAround(j) => write!(f, "the body of join {j} ended and never began"),
            E::NoCapture(i) => write!(f, "capture {} of a closure that has no such", i.0),
            E::SelfCopied => write!(f, "a body that calls itself, in the place of a call"),
            E::ToplevelCopied => write!(f, "a toplevel, in the place of a call"),
            E::PartsTooSoon => write!(f, "a body that gives back parts, before any is made"),
            E::NotParts(l) => write!(f, "a worker returns {l}, which is no tuple that it builds"),
            E::UnboundBinding(b) => write!(f, "{b} is read where it isn't bound"),
            E::BindingOutOfRange(b) => {
                write!(f, "{b} is past the end of its function's binder table")
            }
            E::IndexTooWide(i) => write!(f, "index {i} is too wide for an instruction"),
            E::UnknownBinder(b) => write!(f, "binder {} isn't in its module", b.0),
            E::ForeignRTy(e) => write!(f, "{e}"),
            E::NotInEngine(e) => write!(f, "{e}"),
        }
    }
}

/// The ids handed out for types and constants, and the pool of types.
pub(crate) struct Ids<'a> {
    pub defs: &'a dyn TypeDefs,
    pool: ResolvedPool,
    /// Each named type's id, and what its values are.
    type_ids: HashMap<TypeName, (TypeId, Repr)>,
    /// Each type's name, by `TypeId`, from 1.
    type_names: Vec<TypeName>,
    rtys: Rtys,
    consts: Consts,
}

/// The types in the pool.
#[derive(Default)]
struct Rtys {
    /// Those that hold no variable, which are the same in every module.
    closed: HashMap<Type, RTy>,
    /// Those that do. A variable's id is its own within a module and no further.
    open: HashMap<ModuleKey, HashMap<Type, RTy>>,
    /// How many variables there are.
    vars: u32,
}

/// A type in the pool, and whether a variable is in it.
#[derive(Clone, Copy)]
struct Pooled {
    rty: RTy,
    open: bool,
}

impl Rtys {
    fn get(&self, m: &ModuleKey, t: &Type) -> Option<Pooled> {
        if let Some(&rty) = self.closed.get(t) {
            return Some(Pooled { rty, open: false });
        }
        let rty = *self.open.get(m)?.get(t)?;
        Some(Pooled { rty, open: true })
    }

    fn add(&mut self, m: &ModuleKey, t: &Type, of: Pooled) {
        if !of.open {
            self.closed.insert(t.clone(), of.rty);
        } else if let Some(own) = self.open.get_mut(m) {
            own.insert(t.clone(), of.rty);
        } else {
            let own = HashMap::from([(t.clone(), of.rty)]);
            self.open.insert(m.clone(), own);
        }
    }
}

/// The constants handed out. Each is there once.
#[derive(Default)]
pub(crate) struct Consts {
    all: Vec<Const>,
    ids: HashMap<Const, ConstId>,
}

impl Consts {
    pub fn all(&self) -> &[Const] {
        &self.all
    }

    pub fn get(&self, c: ConstId) -> Option<&Const> {
        self.all.get(c.index())
    }

    pub fn add(&mut self, c: Const) -> Result<ConstId, LinkError> {
        if let Some(&id) = self.ids.get(&c) {
            return Ok(id);
        }
        let id = u32::try_from(self.all.len())
            .map(ConstId)
            .map_err(|_| LinkError::TooMany(Table::Constants))?;
        self.all.push(c.clone());
        self.ids.insert(c, id);
        Ok(id)
    }
}

impl<'a> Ids<'a> {
    fn new(defs: &'a dyn TypeDefs) -> Self {
        let known = Known::new();
        let mut type_ids = HashMap::new();
        let mut type_names = Vec::new();
        // The four primitives get ids 1 to 4.
        let prims = PrimIds {
            int: TypeId(1),
            float: TypeId(2),
            string: TypeId(3),
            array: TypeId(4),
        };
        for (n, id, repr) in [
            (&known.int, prims.int, Repr::Counted),
            (&known.float, prims.float, Repr::Word),
            (&known.string, prims.string, Repr::Counted),
            (&known.array, prims.array, Repr::Counted),
        ] {
            type_names.push(n.clone());
            type_ids.insert(n.clone(), (id, repr));
        }
        Ids {
            defs,
            pool: ResolvedPool::new(prims),
            type_ids,
            type_names,
            rtys: Rtys::default(),
            consts: Consts::default(),
        }
    }

    /// The pool as it stands, to read a type already made.
    pub fn pool(&self) -> &ResolvedPool {
        &self.pool
    }

    pub fn type_id(&mut self, n: &TypeName) -> Result<TypeId, LinkError> {
        Ok(self.named(n)?.0)
    }

    /// Ids count from 1, so the next one is the table's length plus one.
    fn named(&mut self, n: &TypeName) -> Result<(TypeId, Repr), LinkError> {
        if let Some(&named) = self.type_ids.get(n) {
            return Ok(named);
        }
        let id = i32::try_from(self.type_names.len())
            .ok()
            .and_then(|len| len.checked_add(1))
            .map(TypeId)
            .ok_or(LinkError::TooMany(Table::TypeNames))?;
        let def = self.defs.type_def(n);
        let repr = def
            .and_then(repr_of)
            .ok_or_else(|| InternalLinkError::NoRepr(n.clone()))?;
        self.type_names.push(n.clone());
        self.type_ids.insert(n.clone(), (id, repr));
        Ok((id, repr))
    }

    /// The constructor of `t` named `variant`, or `None` when `t` has none.
    pub fn variant(
        &mut self,
        t: &TypeName,
        variant: &str,
    ) -> Result<Option<VariantRef>, LinkError> {
        let Some(idx) = self
            .defs
            .type_def(t)
            .and_then(TypeDef::variants)
            .and_then(|vs| vs.iter().position(|v| &*v.name == variant))
        else {
            return Ok(None);
        };
        let variant_idx = u16::try_from(idx).map_err(|_| InternalLinkError::IndexTooWide(idx))?;
        Ok(Some(VariantRef {
            type_id: self.type_id(t)?,
            variant_idx,
        }))
    }

    pub fn ctor_ref(&mut self, t: &TypeName, variant: u16) -> Result<VariantRef, LinkError> {
        Ok(VariantRef {
            type_id: self.type_id(t)?,
            variant_idx: variant,
        })
    }

    /// A finished type of module `m` in the program's pool. A variable that is left open
    /// is one of the program's own there, a type nothing knows the representation of.
    pub fn rty(&mut self, m: &ModuleKey, t: &Type) -> Result<RTy, LinkError> {
        Ok(self.pooled(m, t)?.rty)
    }

    fn pooled(&mut self, m: &ModuleKey, t: &Type) -> Result<Pooled, LinkError> {
        if let Some(of) = self.rtys.get(m, t) {
            return Ok(of);
        }
        let mut open = false;
        let rty = match t {
            Type::Var(_) => {
                open = true;
                let own = self.rtys.vars;
                let next = own.checked_add(1);
                self.rtys.vars = next.ok_or(LinkError::TooMany(Table::Types))?;
                self.pool.mk_bound(own)
            }
            Type::Named { name, args } => {
                let args = self.all_pooled(m, args, &mut open)?;
                let (id, repr) = self.named(name)?;
                self.pool.mk_con(id, repr, &args)
            }
            Type::Fn { params, ret } => {
                let params = self.all_pooled(m, params, &mut open)?;
                let ret = self.pooled(m, ret)?;
                open |= ret.open;
                self.pool.mk_fun(&params, ret.rty)
            }
            Type::Tuple(elems) => {
                let elems = self.all_pooled(m, elems, &mut open)?;
                self.pool.mk_tuple(&elems)
            }
        };
        let rty = rty.map_err(|_| LinkError::TooMany(Table::Types))?;
        let of = Pooled { rty, open };
        self.rtys.add(m, t, of);
        Ok(of)
    }

    /// All of `ts`, and note in `open` when there is a variable in one.
    fn all_pooled(
        &mut self,
        m: &ModuleKey,
        ts: &[Type],
        open: &mut bool,
    ) -> Result<Vec<RTy>, LinkError> {
        let one = |t: &Type| {
            let of = self.pooled(m, t)?;
            *open |= of.open;
            Ok(of.rty)
        };
        ts.iter().map(one).collect()
    }

    pub fn tuple(&mut self, elems: &[RTy]) -> Result<RTy, LinkError> {
        self.pool
            .mk_tuple(elems)
            .map_err(|_| LinkError::TooMany(Table::Types))
    }

    pub fn constant(&mut self, c: Const) -> Result<ConstId, LinkError> {
        self.consts.add(c)
    }

    /// Everything handed out, once no more types will be.
    fn freeze(mut self) -> Result<Frozen<'a>, LinkError> {
        let any = self.pool.mk_bound(self.rtys.vars);
        Ok(Frozen {
            defs: self.defs,
            pool: self.pool,
            any: any.map_err(|_| LinkError::TooMany(Table::Types))?,
            type_names: self.type_names,
            consts: self.consts,
        })
    }
}

/// What a value of `def` is. A constructor with no fields is a word and one
/// with any is a cell. The host's values may be cells. An alias has no values.
fn repr_of(def: &TypeDef) -> Option<Repr> {
    match &def.body {
        TypeBody::Variants { variants, .. } => {
            let plain = !variants.is_empty() && variants.iter().all(|v| v.fields.is_empty());
            Some(if plain { Repr::Word } else { Repr::Counted })
        }
        TypeBody::External { .. } => Some(Repr::Counted),
        TypeBody::Alias(_) => None,
    }
}

/// The ids once no more types are handed out.
struct Frozen<'a> {
    defs: &'a dyn TypeDefs,
    pool: ResolvedPool,
    /// A type that nothing is known of.
    any: RTy,
    type_names: Vec<TypeName>,
    consts: Consts,
}

/// The one of `names` that the type `id` is called.
fn type_name(names: &[TypeName], id: TypeId) -> Option<&TypeName> {
    // Ids count from 1.
    let at = id.0.checked_sub(1).and_then(|i| usize::try_from(i).ok())?;
    names.get(at)
}

impl Frozen<'_> {
    fn name(&self, id: TypeId) -> Option<&TypeName> {
        type_name(&self.type_names, id)
    }

    /// `f` of what functions are simplified with, and of the constants.
    fn simplify<T>(
        &mut self,
        shapes: &Shapes,
        f: impl FnOnce(simplify::Around<'_>, &mut Consts) -> T,
    ) -> T {
        let (defs, pool, names) = (self.defs, &self.pool, &self.type_names);
        let name = |id| type_name(names, id);
        let quiet = |ty| Ok(Quiet::new(pool, defs, &name).is(ty)?);
        let around = simplify::Around {
            pool,
            shapes,
            quiet: &quiet,
        };
        f(around, &mut self.consts)
    }

    /// The constructors of the type `id`.
    fn variants(&self, id: TypeId) -> Option<&[VariantDef]> {
        self.defs.type_def(self.name(id)?)?.variants()
    }

    fn names_of(&self, id: TypeId) -> TypeNames {
        TypeNames {
            name: self
                .name(id)
                .map_or_else(String::new, |n| n.name().to_string()),
            variants: self
                .variants(id)
                .unwrap_or_default()
                .iter()
                .map(|v| VariantNames {
                    name: v.name.to_string(),
                    fields: v.fields.iter().map(|f| f.label.to_string()).collect(),
                })
                .collect(),
        }
    }

    /// The constructors of every named type.
    fn shapes(&self) -> Shapes {
        let ids = (1..).map(TypeId).take(self.type_names.len());
        Shapes::new(ids.filter_map(|id| {
            let fields = self.variants(id)?.iter().map(|v| v.fields.len());
            Some((id, fields.collect()))
        }))
    }
}

/// The prelude constructors lowering builds itself.
#[derive(Debug, Clone, Copy)]
pub(crate) struct PreludeCtors {
    pub some: VariantRef,
    pub none: VariantRef,
    pub ok: VariantRef,
    pub err: VariantRef,
    pub true_: VariantRef,
    pub false_: VariantRef,
    pub nil: VariantRef,
}

impl PreludeCtors {
    pub(crate) fn immediates(&self) -> Immediates {
        Immediates {
            true_: self.true_,
            false_: self.false_,
            nil: self.nil,
        }
    }
}

/// The prelude's types and constructors that lowering builds values of
/// itself, each found once, before any body is translated.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Prelude {
    pub temps: TempTys,
    pub ctors: PreludeCtors,
    pub nil: RTy,
}

impl Prelude {
    fn resolve(ids: &mut Ids<'_>) -> Result<Self, LinkError> {
        let known = Known::new();
        let named =
            |ids: &mut Ids<'_>, n: &TypeName| ids.rty(n.module(), &Type::named(n.clone(), vec![]));
        let int = named(ids, &known.int)?;
        let temps = TempTys {
            int,
            bool: named(ids, &known.bool)?,
            string: named(ids, &known.string)?,
            binary: named(ids, &known.binary)?,
            int_pair: ids.tuple(&[int, int])?,
        };
        let mut variant = |t: &TypeName, v: &'static str| {
            ids.variant(t, v)?
                .ok_or_else(|| LinkError::MissingPreludeCtor {
                    ty: t.clone(),
                    ctor: v,
                })
        };
        let ctors = PreludeCtors {
            some: variant(&known.option, "Some")?,
            none: variant(&known.option, "None")?,
            ok: variant(&known.result, "Ok")?,
            err: variant(&known.result, "Err")?,
            true_: variant(&known.bool, "True")?,
            false_: variant(&known.bool, "False")?,
            nil: variant(&known.nil, "Nil")?,
        };
        let nil = named(ids, &known.nil)?;
        Ok(Prelude { temps, ctors, nil })
    }
}

/// Where one module function's body is: its module, and its place in the
/// module's functions.
pub(crate) struct Site<'m> {
    pub module: &'m TypedModule,
    pub function: &'m Function,
    /// The function's Scarlet body. Only a function with one gets a site.
    pub body: &'m Expr,
    pub runs: Runs,
}

/// Whether the program can run a function ([`Reach`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Runs {
    Yes,
    /// It is translated for the types that it asks for, and thrown away.
    No,
}

/// Every module function's index and every module-level value's slot, all
/// known before any body is translated.
pub(crate) struct Symbols<'m> {
    /// The index of each module function, for those that run.
    fns: HashMap<ValueName, Option<FuncIdx>>,
    /// Each const's slot, and what it is.
    consts: HashMap<ValueName, (GlobalSlot, &'m Expr)>,
    binders: HashMap<(ModuleKey, BinderId), GlobalSlot>,
    /// Each module function that is translated. Those that run are in `FuncIdx` order.
    sites: Vec<Site<'m>>,
    /// How many of them run. Every minted function comes after those.
    count: u32,
    globals: u32,
}

impl<'m> Symbols<'m> {
    fn of(modules: &[&'m TypedModule]) -> Result<Self, LinkError> {
        let mut s = Symbols {
            fns: HashMap::new(),
            consts: HashMap::new(),
            binders: HashMap::new(),
            sites: Vec::new(),
            count: 0,
            globals: 0,
        };
        // A slot is an `i32`, and the count of them a `u32`, so both must fit.
        let global = |n: &mut u32| {
            let g = i32::try_from(*n)
                .map(GlobalSlot)
                .map_err(|_| LinkError::TooMany(Table::Globals))?;
            *n = n.checked_add(1).ok_or(LinkError::TooMany(Table::Globals))?;
            Ok::<_, LinkError>(g)
        };
        let reach = Reach::of(modules);
        for &m in modules {
            for f in &m.functions {
                if let FnBody::Expr(body) = &f.body {
                    let name = value_name(&m.key, &f.name);
                    let runs = reach.runs(&name);
                    let mut idx = None;
                    if runs == Runs::Yes {
                        idx = Some(FuncIdx(s.count));
                        let next = s.count.checked_add(1);
                        s.count = next.ok_or(LinkError::TooMany(Table::Functions))?;
                    }
                    s.fns.insert(name, idx);
                    // A type has its id by when it is first asked for, and a function that does not run
                    // asks for some too. The order of a map may go by them.
                    if runs == Runs::No && !reach.sets_maps() {
                        continue;
                    }
                    s.sites.push(Site {
                        module: m,
                        function: f,
                        body,
                        runs,
                    });
                }
            }
            for c in &m.consts {
                let slot = global(&mut s.globals)?;
                s.consts
                    .insert(value_name(&m.key, &c.name), (slot, &c.value));
            }
            for (i, b) in m.binders.iter().enumerate() {
                if b.module_scope {
                    s.binders
                        .insert((m.key.clone(), BinderId(i)), global(&mut s.globals)?);
                }
            }
        }
        Ok(s)
    }

    /// The function `name`, for code that runs or not. In code that does not, one that does not run
    /// either has the index that comes after all of them.
    pub fn func(&self, name: &ValueName, by: Runs) -> Result<FuncIdx, LinkError> {
        let found = match (self.fns.get(name).copied(), by) {
            (Some(Some(idx)), Runs::Yes | Runs::No) => Some(idx),
            (Some(None), Runs::No) => Some(FuncIdx(self.count)),
            (Some(None), Runs::Yes) | (None, Runs::Yes | Runs::No) => None,
        };
        found.ok_or_else(|| InternalLinkError::NoFunction(name.clone()).into())
    }

    pub fn const_slot(&self, name: &ValueName) -> Result<GlobalSlot, LinkError> {
        self.consts
            .get(name)
            .map(|(slot, _)| *slot)
            .ok_or_else(|| InternalLinkError::NoConst(name.clone()).into())
    }

    /// What const `name` is, for code of `module`. One that is another const is what that is.
    /// `None` when it is another module's, which can be replaced while `module` is not.
    pub fn const_value<'n>(
        &'n self,
        module: &ModuleKey,
        mut name: &'n ValueName,
    ) -> Option<&'m Expr> {
        // A const that is itself comes to nothing.
        for _ in 0..self.consts.len() {
            let (_, value) = self.consts.get(name)?;
            if !inline::same_unit(module, &name.module) {
                return None;
            }
            let ExprKind::Var(Var::Const(other)) = &value.kind else {
                return Some(value);
            };
            name = other;
        }
        None
    }

    /// The global slot of a module-scope binder. Any other binder is a local
    /// and has none.
    pub fn binder_slot(&self, module: &ModuleKey, b: BinderId) -> Option<GlobalSlot> {
        self.binders.get(&(module.clone(), b)).copied()
    }
}

fn value_name(module: &ModuleKey, name: &scarlet_types::name::Name) -> ValueName {
    ValueName {
        module: module.clone(),
        name: name.clone(),
    }
}

/// A function body with the names a person reads it by.
pub(crate) struct Named {
    pub module: ModuleKey,
    pub name: String,
    pub body: TypedFn,
}

/// The functions translation makes that the source doesn't declare: lambdas
/// and the wrappers around constructors and builtins used as values. Each is
/// added once its body is finished, and its index is where it went.
pub(crate) struct Minted {
    /// The first index a minted function takes: one past the module
    /// functions.
    base: u32,
    fns: Vec<Named>,
}

impl Minted {
    fn new(base: u32) -> Minted {
        Minted {
            base,
            fns: Vec::new(),
        }
    }

    /// Every function index, minted or declared, fits in a `FuncIdx`, so the
    /// program's function table can name all of them.
    pub fn push(&mut self, f: Named) -> Result<FuncIdx, LinkError> {
        let idx = u32::try_from(self.fns.len())
            .ok()
            .and_then(|n| self.base.checked_add(n))
            .ok_or(LinkError::TooMany(Table::Functions))?;
        self.fns.push(f);
        Ok(FuncIdx(idx))
    }
}

/// Every body of a program as typed IR, and what their ids mean.
pub(crate) struct Typed<'a> {
    /// Every function, in `FuncIdx` order.
    pub fns: Vec<Named>,
    /// Each module's top level.
    pub tops: Vec<TypedFn>,
    pub prelude: Prelude,
    abi: Abi,
    pub main: Option<FuncIdx>,
    globals: u32,
    frozen: Frozen<'a>,
}

impl Typed<'_> {
    pub(crate) fn pool(&self) -> &ResolvedPool {
        &self.frozen.pool
    }

    /// What the bodies are lowered with, with the constructors of every type.
    pub(crate) fn around<'t>(&'t self, shapes: &'t Shapes) -> Around<'t> {
        Around {
            pool: self.pool(),
            temps: self.prelude.temps,
            ctors: self.prelude.ctors,
            shapes,
            consts: self.frozen.consts.all(),
            allowance: Allowance::USUAL,
        }
    }

    pub(crate) fn shapes(&self) -> Shapes {
        self.frozen.shapes()
    }

    /// `lowered` from `f`, simplified, with what `host` gives in the places of calls. Where
    /// that may hold too much it is with less, or without, or is left as it was lowered.
    fn simple(
        &mut self,
        shapes: &Shapes,
        f: &TypedFn,
        mut lowered: Lowered,
        body: Body,
        host: Option<Host<'_>>,
    ) -> Result<(Lowered, Done), LinkError> {
        let sparing = host.clone().map(Host::sparing);
        let mut plain = host.clone().map(Host::plain);
        let mut hosts = vec![None];
        hosts.extend([sparing, host].into_iter().flatten().map(Some));
        while let Some(host) = hosts.pop() {
            let simple = self.frozen.simplify(shapes, |around, consts| {
                simplify::simplify(around, consts, &mut lowered, body, host)
            });
            match simple? {
                Outcome::Done(done) => return Ok((lowered, done)),
                Outcome::Full { went_ahead } => {
                    // It may be no more than that.
                    let plain = plain.take().filter(|_| went_ahead);
                    hosts.extend(plain.map(Some));
                    lowered = self.lowered(shapes, f)?;
                }
            }
        }
        Ok((lowered, Done::default()))
    }

    /// `tail_args` of what was simplified.
    fn finish(
        &self,
        name: String,
        module: &ModuleKey,
        lowered: Lowered,
        within: Within,
        done: Done,
    ) -> Result<Finished, LinkError> {
        let Lowered { core, locals, .. } = lowered;
        let Done { rules, has } = done;
        let reached = core.body.always_reached();
        let core = tail_args::schedule(self.pool(), &reached, core)?;
        Ok(Finished {
            module: module.as_str().to_string(),
            name,
            core,
            locals,
            reached,
            simplified: rules,
            holds: has.holds,
            origin: Origin::Source,
            within,
        })
    }

    pub(crate) fn lowered(&self, shapes: &Shapes, f: &TypedFn) -> Result<Lowered, LinkError> {
        let mut lowered = lower::lower_fn(self.around(shapes), f)?;
        immediates::rewrite(&mut lowered.core, &self.prelude.ctors.immediates());
        Ok(lowered)
    }
}

/// A function that has been through every pass but `rc`.
#[derive(Clone)]
struct Finished {
    module: String,
    name: String,
    core: CoreFn,
    locals: TiVec<LocalId, RTy>,
    /// [`CoreExpr::always_reached`](crate::CoreExpr::always_reached) of its body.
    reached: BTreeSet<JoinId>,
    simplified: Simplified,
    holds: BTreeSet<FuncIdx>,
    origin: Origin,
    within: Within,
}

impl Finished {
    /// `rc` of it.
    fn counted(self, types: rc::Types<'_>, calls: rc::Calls<'_>) -> Result<LoweredFn, LinkError> {
        let version = calls.this.filter(|this| !this.lent.none());
        let borrows = version.map(|Version { of, lent }| Borrows { of, lent });
        let core = rc::count(types, self.locals, &self.reached, self.core, calls)?;
        Ok(LoweredFn {
            module: self.module,
            name: self.name,
            core,
            simplified: self.simplified,
            holds: self.holds,
            origin: self.origin,
            within: self.within,
            borrows,
        })
    }
}

/// A function that nothing more is put in.
struct Settled {
    name: String,
    module: ModuleKey,
    simple: Lowered,
    done: Done,
    origin: Origin,
}

/// The passes over a program's functions.
struct Middle<'t, 'a> {
    typed: &'t mut Typed<'a>,
    shapes: &'t Shapes,
    fns: &'t [Named],
    modules: &'t [&'t TypedModule],
    tops: &'t [TypedFn],
    settled: BTreeMap<FuncIdx, Settled>,
    finished_tops: Vec<Finished>,
    /// What [`Quiet`] says of the types that it was asked of.
    quiet: BTreeMap<RTy, bool>,
}

impl<'t> Middle<'t, '_> {
    fn named(&self, f: FuncIdx) -> Result<&'t Named, LinkError> {
        let named = self.fns.get(f.index());
        Ok(named.ok_or(InternalLinkError::NoBody(f))?)
    }

    fn top(&self, i: usize) -> Result<(&'t ModuleKey, &'t TypedFn), LinkError> {
        let top = self.modules.get(i).zip(self.tops.get(i));
        let (module, top) = top.ok_or(InternalLinkError::NoToplevel(i))?;
        Ok((&module.key, top))
    }

    fn body(&self, code: Code) -> Result<(&'t TypedFn, Body), LinkError> {
        Ok(match code {
            Code::Function(f) => (&self.named(f)?.body, Body::Function),
            Code::Top(i) => (self.top(i)?.1, Body::Toplevel),
        })
    }

    /// Keep `f`, which came to be `simple`, until every function is settled.
    fn settle(
        &mut self,
        f: FuncIdx,
        name: String,
        module: &ModuleKey,
        origin: Origin,
        (simple, done): (Lowered, Done),
    ) -> Result<(), LinkError> {
        let (simple, done) = self.settled(simple, done)?;
        let module = module.clone();
        let settled = Settled {
            name,
            module,
            simple,
            done,
            origin,
        };
        self.settled.insert(f, settled);
        Ok(())
    }

    /// Hand functions the fields of a record in its place ([`handed`]). The workers for that are numbered from
    /// `first` on.
    fn hand_over(&mut self, first: usize) -> Result<(), LinkError> {
        let all = std::mem::take(&mut self.settled);
        let funcs: handed::Funcs<'_> = all
            .iter()
            .map(|(f, of)| {
                let (module, body) = (&of.module, &of.simple);
                (*f, handed::Func { module, body })
            })
            .collect();
        let frozen = &self.typed.frozen;
        let name = |id| frozen.name(id);
        let mut quiet = Quiet::new(&frozen.pool, frozen.defs, &name);
        let types = handed::Types {
            pool: &frozen.pool,
            shapes: self.shapes,
            quiet: &mut |ty| Ok(quiet.is(ty).map_err(InternalLinkError::from)?),
        };
        let plan = handed::Plan::new(types, &funcs, first)?;
        let mut changed = Vec::new();
        for (f, own) in &funcs {
            changed.extend(plan.calls(*f, own.body)?.map(|body| (*f, *f, body)));
        }
        for (f, at) in plan.workers() {
            let own = funcs.get(&f).ok_or(InternalLinkError::NoBody(f))?;
            changed.push((at, f, plan.worker(f, own.body)?));
        }
        self.settled = all;
        for (at, of, body) in changed {
            let own = self.settled.get(&of);
            let own = own.ok_or(InternalLinkError::NoBody(of))?;
            let (name, module) = (own.name.clone(), own.module.clone());
            let mut done = Done::default();
            done.has.holds.clone_from(&own.done.has.holds);
            let origin = match at == of {
                true => {
                    done.rules.add(&own.done.rules);
                    own.origin.clone()
                }
                false => Origin::Handed(of),
            };
            let (simple, done) = self.simplified_again(body, done)?;
            let (simple, done) = match at == of {
                // There is more to lose in `rc`, which moves nothing in a function of so many locals.
                true if rc::is_wide(&simple.locals) => continue,
                true => (simple, done),
                false => self.settled(simple, done)?,
            };
            let settled = Settled {
                name,
                module,
                simple,
                done,
                origin,
            };
            self.settled.insert(at, settled);
        }
        Ok(())
    }

    /// `body` simplified, when nothing more is put in it.
    fn simplified_again(
        &mut self,
        body: Lowered,
        mut done: Done,
    ) -> Result<(Lowered, Done), LinkError> {
        let mut simple = body.clone();
        let again = self.typed.frozen.simplify(self.shapes, |around, consts| {
            simplify::simplify(around, consts, &mut simple, Body::Settled, None)
        });
        Ok(match again? {
            Outcome::Done(again) => {
                done.rules.add(&again.rules);
                (simple, done)
            }
            Outcome::Full { .. } => (body, done),
        })
    }

    /// [`Self::told`] of `simple`, with each cell made where it is read and what makes a binary of an Int to
    /// put it behind another left out.
    fn settled(&mut self, simple: Lowered, done: Done) -> Result<(Lowered, Done), LinkError> {
        let (simple, done) = self.made_in_each_way(simple, done)?;
        let (mut simple, done) = self.told(simple, done)?;
        append::ints(&mut simple.core.body);
        sink::sink(&mut simple, &mut |ty| self.ends_quietly(ty))?;
        Ok((simple, done))
    }

    /// `simple` with a cell that is updated made in each way on that reads it ([`sink::copy`]), when
    /// there is an update less for it.
    fn made_in_each_way(
        &mut self,
        simple: Lowered,
        mut done: Done,
    ) -> Result<(Lowered, Done), LinkError> {
        if !sink::may_copy(&simple.core.body) {
            return Ok((simple, done));
        }
        let mut copied = simple.clone();
        if !sink::copy(&mut copied, &mut |ty| self.ends_quietly(ty))? {
            return Ok((simple, done));
        }
        let again = self.typed.frozen.simplify(self.shapes, |around, consts| {
            simplify::simplify(around, consts, &mut copied, Body::Settled, None)
        });
        Ok(match again? {
            Outcome::Done(again) if again.rules.times(Rule::Merged) > 0 => {
                done.rules.add(&again.rules);
                (copied, done)
            }
            Outcome::Done(_) | Outcome::Full { .. } => (simple, done),
        })
    }

    /// `simple` with each question asked once ([`told`]), when that is for the better.
    fn told(&mut self, simple: Lowered, mut done: Done) -> Result<(Lowered, Done), LinkError> {
        let bool = self.typed.prelude.ctors.true_.type_id;
        let is_bool = |ty| {
            let id = self.typed.pool().con_id(ty);
            Ok(id.map_err(InternalLinkError::from)? == Some(bool))
        };
        if !told::asks_again(&simple.core.body, &is_bool)? {
            return Ok((simple, done));
        }
        let mut copied = simple.clone();
        if !told::copy(&mut copied, &mut |ty| self.ends_quietly(ty))? {
            return Ok((simple, done));
        }
        let again = self.typed.frozen.simplify(self.shapes, |around, consts| {
            simplify::simplify(around, consts, &mut copied, Body::Settled, None)
        });
        Ok(match again? {
            Outcome::Done(again)
                if again.rules.times(Rule::KnownVariant) > 0
                    || again.rules.times(Rule::KnownBool) > 0 =>
            {
                done.rules.add(&again.rules);
                done.rules.count(Rule::Told);
                (copied, done)
            }
            Outcome::Done(_) | Outcome::Full { .. } => (simple, done),
        })
    }

    /// The rest of the passes over what was simplified.
    fn finished(
        &self,
        name: String,
        module: &ModuleKey,
        simple: Lowered,
        done: Done,
    ) -> Result<Finished, LinkError> {
        let level = |level: &Level<Arc<Key>>| -> Result<Level, LinkError> {
            Ok(match level {
                Level::Func(f) => Level::Func(*f),
                Level::Clone(key) => Level::Clone(CloneName {
                    module: key.module.as_str().to_string(),
                    name: self.clone_name(key)?,
                }),
            })
        };
        let levels = |(l, all): (&LocalId, &Vec<Level<Arc<Key>>>)| {
            let all = all.iter().map(level).collect::<Result<_, LinkError>>()?;
            Ok((*l, all))
        };
        let within = simple.within.iter().map(levels);
        let within = within.collect::<Result<Within, LinkError>>()?;
        self.typed.finish(name, module, simple, within, done)
    }

    /// Every function, with the rest of the passes over it.
    fn all_finished(&mut self) -> Result<BTreeMap<FuncIdx, Finished>, LinkError> {
        let settled = std::mem::take(&mut self.settled).into_iter();
        let finished = settled.map(|(f, of)| {
            let body = self.finished(of.name, &of.module, of.simple, of.done)?;
            let origin = of.origin;
            Ok((f, Finished { origin, ..body }))
        });
        finished.collect()
    }

    fn clone_name(&self, key: &Key) -> Result<String, LinkError> {
        let shapes: Vec<&Shape> = key.with.iter().map(|(_, shape)| shape).collect();
        self.name_of(key.of, &shapes)
    }

    /// `fold[fn]`, and `fold[fn[double]]` where what the lambda captured is known too.
    fn name_of(&self, of: FuncIdx, with: &[&Shape]) -> Result<String, LinkError> {
        let name = self.named(of)?.name.clone();
        let with = with.iter().map(|shape| {
            let captured: Vec<&Shape> = shape.captures.iter().flatten().collect();
            self.name_of(shape.func, &captured)
        });
        let with = with.collect::<Result<Vec<String>, _>>()?;
        Ok(match with.is_empty() {
            true => name,
            false => format!("{name}[{}]", with.join(", ")),
        })
    }
}

impl Passes for Middle<'_, '_> {
    type Error = LinkError;

    fn lower(&mut self, code: Code) -> Result<Lowered, LinkError> {
        self.typed.lowered(self.shapes, self.body(code)?.0)
    }

    fn walk_back(&mut self, lowered: Lowered) -> Result<Lowered, LinkError> {
        self.typed.frozen.simplify(self.shapes, |around, consts| {
            simplify::walked_back(around, consts, lowered, Body::Function)
        })
    }

    fn simplify(
        &mut self,
        code: Code,
        lowered: Lowered,
        host: Option<Host<'_>>,
    ) -> Result<(Lowered, Done), LinkError> {
        let (f, body) = self.body(code)?;
        self.typed.simple(self.shapes, f, lowered, body, host)
    }

    fn simplify_clone(
        &mut self,
        mut lowered: Lowered,
        host: Host<'_>,
    ) -> Result<Option<(Lowered, Done)>, LinkError> {
        let simple = self.typed.frozen.simplify(self.shapes, |around, consts| {
            simplify::simplify(around, consts, &mut lowered, Body::Function, Some(host))
        });
        Ok(match simple? {
            Outcome::Done(done) => Some((lowered, done)),
            Outcome::Full { .. } => None,
        })
    }

    fn finish(&mut self, code: Code, simple: Lowered, done: Done) -> Result<(), LinkError> {
        match code {
            Code::Function(f) => {
                let Named { name, module, .. } = self.named(f)?;
                self.settle(f, name.clone(), module, Origin::Source, (simple, done))?;
            }
            Code::Top(i) => {
                let (module, _) = self.top(i)?;
                // An import's top level is named for its module.
                let name = module.as_str().to_string();
                let body = self.finished(name, module, simple, done)?;
                self.finished_tops.push(body);
            }
        }
        Ok(())
    }

    fn finish_clone(
        &mut self,
        f: FuncIdx,
        of: &Cloned,
        simple: Lowered,
        done: Done,
    ) -> Result<(), LinkError> {
        let Cloned { key, .. } = of;
        let name = self.clone_name(key)?;
        let with = key.with.iter().flat_map(|(_, shape)| shape.funcs());
        let origin = Origin::Clone(CloneOf {
            of: key.of,
            with: with.collect(),
        });
        self.settle(f, name, &key.module, origin, (simple, done))
    }

    fn split(
        &mut self,
        f: FuncIdx,
        simple: &Lowered,
        first: usize,
    ) -> Result<Option<Split>, LinkError> {
        split::split(&self.typed.frozen.pool, simple, f, first)
    }

    fn ends_quietly(&mut self, ty: RTy) -> Result<bool, LinkError> {
        if let Some(quiet) = self.quiet.get(&ty) {
            return Ok(*quiet);
        }
        let frozen = &self.typed.frozen;
        let name = |id| frozen.name(id);
        let quiet = Quiet::new(&frozen.pool, frozen.defs, &name).is(ty);
        let quiet = quiet.map_err(InternalLinkError::from)?;
        self.quiet.insert(ty, quiet);
        Ok(quiet)
    }

    fn finish_rest(
        &mut self,
        f: FuncIdx,
        of: FuncIdx,
        simple: Lowered,
        done: Done,
    ) -> Result<(), LinkError> {
        let Named { name, module, .. } = self.named(of)?;
        self.settle(f, name.clone(), module, Origin::Rest(of), (simple, done))
    }
}

/// Translate every body of `modules`, imports first and the entry last. `main` is the
/// entry's function to start at, when it runs one.
pub(crate) fn typed<'a>(
    modules: &[&TypedModule],
    defs: &'a dyn TypeDefs,
    main: Option<&ValueName>,
) -> Result<Typed<'a>, LinkError> {
    let mut ids = Ids::new(defs);
    let prelude = Prelude::resolve(&mut ids)?;
    let symbols = Symbols::of(modules)?;
    let mut minted = Minted::new(symbols.count);
    let mut unused = Minted::new(symbols.count);
    let mut fns: Vec<Named> = Vec::new();
    for site in &symbols.sites {
        let mut cx = crate::translate::Cx {
            ids: &mut ids,
            prelude: &prelude,
            symbols: &symbols,
            minted: match site.runs {
                Runs::Yes => &mut minted,
                Runs::No => &mut unused,
            },
            runs: site.runs,
        };
        let function = crate::translate::function(&mut cx, site)?;
        if site.runs == Runs::Yes {
            fns.push(function);
        }
    }
    let mut cx = crate::translate::Cx {
        ids: &mut ids,
        prelude: &prelude,
        symbols: &symbols,
        minted: &mut minted,
        runs: Runs::Yes,
    };
    let tops: Vec<TypedFn> = modules
        .iter()
        .map(|m| crate::translate::toplevel(&mut cx, m))
        .collect::<Result<_, _>>()?;
    fns.extend(minted.fns);
    let main = main.map(|m| symbols.func(m, Runs::Yes)).transpose()?;
    let abi = Abi {
        some: prelude.ctors.some,
        none: prelude.ctors.none,
        ok: prelude.ctors.ok,
        err: prelude.ctors.err,
        radix: present(radix(&mut ids))?,
        io: present(io_errors(&mut ids))?,
        json: present(json_types(&mut ids))?,
        http: present(http_types(&mut ids))?,
        address: present(address_types(&mut ids))?,
        net: present(net_types(&mut ids))?,
        tls: present(tls_types(&mut ids))?,
    };
    Ok(Typed {
        fns,
        tops,
        prelude,
        abi,
        main,
        globals: symbols.globals,
        frozen: ids.freeze()?,
    })
}

/// Build the program whose modules are `modules`, imports first and the
/// entry last. `main` is the entry's function to start at, when it runs one.
pub fn build_program(
    modules: &[&CleanModule],
    defs: &dyn TypeDefs,
    main: Option<&ValueName>,
) -> Result<Program, LinkError> {
    let modules: Vec<&TypedModule> = modules.iter().map(|m| m.module()).collect();
    let mut typed = typed(&modules, defs, main)?;
    let shapes = typed.shapes();
    let fns = std::mem::take(&mut typed.fns);
    let tops = std::mem::take(&mut typed.tops);
    let lowered = modules
        .iter()
        .zip(&tops)
        .map(|(m, f)| Ok((m.key.clone(), typed.lowered(&shapes, f)?)))
        .collect::<Result<Vec<_>, LinkError>>()?;
    let bodies = fns
        .iter()
        .map(|f| Ok((f.module.clone(), typed.lowered(&shapes, &f.body)?)))
        .collect::<Result<Vec<_>, LinkError>>()?;
    let parts = Parts::new(bodies, &lowered, typed.main);
    let mut middle = Middle {
        typed: &mut typed,
        shapes: &shapes,
        fns: &fns,
        modules: &modules,
        tops: &tops,
        settled: BTreeMap::new(),
        finished_tops: Vec::new(),
        quiet: BTreeMap::new(),
    };
    inline::each(parts, lowered, &mut middle)?;
    middle.hand_over(fns.len().max(middle.settled.len()))?;
    let mut finished = middle.all_finished()?;
    let mut finished_tops = middle.finished_tops;
    let all = fns.len().max(finished.len());
    let all = workers(&typed.frozen.pool, &mut finished, &mut finished_tops, all)?;
    let frozen = &typed.frozen;
    let name = |id| frozen.name(id);
    let quiet = &mut Quiet::new(&frozen.pool, frozen.defs, &name);
    let (fns, mut inits) = counted(quiet, frozen.any, &shapes, all, finished, finished_tops)?;
    let mut toplevel = inits.pop().ok_or(InternalLinkError::NoEntryModule)?;
    toplevel.name = "__main__".to_string();

    let Typed {
        abi,
        main,
        globals,
        frozen,
        ..
    } = typed;
    let mut used: BTreeSet<TypeId> = abi.variants().iter().map(|v| v.type_id).collect();
    for f in (&fns).into_iter().chain(&inits).chain([&toplevel]) {
        f.core.body.for_each_variant(|v| {
            used.insert(v.type_id);
        });
    }
    let types: BTreeMap<TypeId, TypeNames> = used
        .into_iter()
        .map(|id| (id, frozen.names_of(id)))
        .collect();
    let Frozen { pool, consts, .. } = frozen;
    Ok(Program {
        fns,
        consts: consts.all,
        inits,
        toplevel,
        main,
        globals,
        types,
        abi,
        pool,
    })
}

/// `fns`, of which there are `all`, and `tops`, with a worker behind them for each function that
/// [`unbox`] gives one, and every call that takes a tuple apart going to the worker. Gives how
/// many functions there are then.
fn workers(
    pool: &ResolvedPool,
    fns: &mut BTreeMap<FuncIdx, Finished>,
    tops: &mut [Finished],
    all: usize,
) -> Result<usize, LinkError> {
    let plan = {
        let bodies = fns.iter().map(|(at, f)| (*at, &f.core)).collect();
        let top_bodies: Vec<&CoreFn> = tops.iter().map(|top| &top.core).collect();
        unbox::Plan::new(pool, &bodies, &top_bodies, all)?
    };
    let mut made = Vec::new();
    for (f, at) in plan.workers() {
        let own = fns.get(&f).ok_or(InternalLinkError::NoBody(f))?;
        let mut locals = own.locals.clone();
        let mut within = own.within.clone();
        let core = plan.worker(pool, f, &own.core, &mut locals, &mut within)?;
        let worker = Finished {
            core,
            locals,
            within,
            ..own.clone()
        };
        made.push((at, worker));
    }
    for (f, own) in fns.iter_mut() {
        let within = unbox::In::Own(*f);
        let (locals, is_in) = (&mut own.locals, &mut own.within);
        plan.calls(pool, &mut own.core.body, locals, is_in, within)?;
    }
    for top in tops.iter_mut() {
        let (locals, is_in) = (&mut top.locals, &mut top.within);
        plan.calls(pool, &mut top.core.body, locals, is_in, unbox::In::Top)?;
    }
    let all = all.saturating_add(made.len());
    for (at, worker) in made {
        fns.insert(at, worker);
    }
    Ok(all)
}

/// Every toplevel with its counts, and the first `all` functions, behind which are the versions of
/// them that calls lend to.
fn counted(
    quiet: &mut Quiet<'_>,
    any: RTy,
    shapes: &Shapes,
    all: usize,
    mut fns: BTreeMap<FuncIdx, Finished>,
    tops: Vec<Finished>,
) -> Result<(TiVec<FuncIdx, LoweredFn>, Vec<LoweredFn>), LinkError> {
    let no_body = |f| LinkError::from(InternalLinkError::NoBody(f));
    let cores = (0..).map(FuncIdx).take(all);
    let cores = cores.map(|f| fns.get(&f).map(|f| &f.core).ok_or(no_body(f)));
    let pool = quiet.pool;
    let head = |f: &Finished| match f.origin {
        Origin::Rest(of) | Origin::Handed(of) => Some(of),
        Origin::Source | Origin::Clone(_) => None,
    };
    let heads = fns.values().filter_map(head).collect();
    let lending = &mut Lending::new(pool, cores, &heads)?;
    let quiet = &mut |ty| Ok(quiet.is(ty)?);
    let tops = tops.into_iter().map(|top| {
        let this = None;
        let types = rc::Types {
            pool,
            any,
            shapes,
            quiet,
        };
        top.counted(types, rc::Calls { lending, this })
    });
    let tops = tops.collect::<Result<_, LinkError>>()?;
    let mut out = TiVec::new();
    for at in (0..).map(FuncIdx) {
        let Some(this) = lending.version(at) else {
            break;
        };
        let f = match lending.opens(this.of) {
            true => fns.get(&this.of).cloned(),
            false => fns.remove(&this.of),
        };
        let f = f.ok_or(no_body(this.of))?;
        let this = Some(this);
        let types = rc::Types {
            pool,
            any,
            shapes,
            quiet,
        };
        out.push(f.counted(types, rc::Calls { lending, this })?)
            .map_err(|_| LinkError::TooMany(Table::Functions))?;
    }
    Ok((out, tops))
}

/// Why a stdlib type's constructors can't be listed.
enum Absent {
    /// The program doesn't reach the type, or the type lacks a constructor.
    No,
    Link(LinkError),
}

impl From<LinkError> for Absent {
    fn from(e: LinkError) -> Self {
        Absent::Link(e)
    }
}

/// `r`, with a type the program doesn't reach as `None`.
fn present<T>(r: Result<T, Absent>) -> Result<Option<T>, LinkError> {
    match r {
        Ok(t) => Ok(Some(t)),
        Err(Absent::No) => Ok(None),
        Err(Absent::Link(e)) => Err(e),
    }
}

/// The constructors of the stdlib type `module.name`, by name, when the
/// program reaches that module.
fn stdlib_variants<'b, 'd>(
    b: &'b mut Ids<'d>,
    module: &[&str],
    name: &str,
) -> Result<impl FnMut(&str) -> Result<VariantRef, Absent> + use<'b, 'd>, Absent> {
    let path: Vec<String> = module.iter().map(|s| s.to_string()).collect();
    let t = TypeName::new(ModuleKey::for_stdlib(&path), name.into());
    b.defs.type_def(&t).ok_or(Absent::No)?;
    Ok(move |v: &str| b.variant(&t, v)?.ok_or(Absent::No))
}

fn radix(b: &mut Ids<'_>) -> Result<Radix, Absent> {
    let mut v = stdlib_variants(b, &["scarlet", "binary"], "Radix")?;
    Ok(Radix {
        dec: v("Dec")?,
        hex: v("Hex")?,
    })
}

fn io_errors(b: &mut Ids<'_>) -> Result<IoErrors, Absent> {
    let mut v = stdlib_variants(b, &["scarlet", "io"], "IoError")?;
    Ok(IoErrors {
        not_found: v("NotFound")?,
        permission_denied: v("PermissionDenied")?,
        already_exists: v("AlreadyExists")?,
        not_a_directory: v("NotADirectory")?,
        is_a_directory: v("IsADirectory")?,
        read_only_filesystem: v("ReadOnlyFilesystem")?,
        filesystem_loop: v("FilesystemLoop")?,
        file_too_large: v("FileTooLarge")?,
        storage_full: v("StorageFull")?,
        quota_exceeded: v("QuotaExceeded")?,
        unaligned_binary: v("UnalignedBinary")?,
        errno: v("Errno")?,
    })
}

fn address_types(b: &mut Ids<'_>) -> Result<AddressTypes, Absent> {
    let module = ["scarlet", "net", "address"];
    let (v4, v6) = {
        let mut ip = stdlib_variants(b, &module, "IpAddress")?;
        (ip("V4")?, ip("V6")?)
    };
    let socket_address = stdlib_variants(b, &module, "SocketAddress")?("SocketAddress")?;
    Ok(AddressTypes {
        v4,
        v6,
        socket_address,
    })
}

fn net_types(b: &mut Ids<'_>) -> Result<NetTypes, Absent> {
    let socket_module = ["scarlet", "net", "socket"];
    let socket = stdlib_variants(b, &socket_module, "Socket")?("Socket")?;
    let (data, closed) = {
        let mut r = stdlib_variants(b, &socket_module, "Read")?;
        (r("Data")?, r("Closed")?)
    };
    let mut e = stdlib_variants(b, &["scarlet", "net", "error"], "NetError")?;
    Ok(NetTypes {
        timed_out: e("TimedOut")?,
        connection_refused: e("ConnectionRefused")?,
        connection_reset: e("ConnectionReset")?,
        connection_aborted: e("ConnectionAborted")?,
        not_connected: e("NotConnected")?,
        broken_pipe: e("BrokenPipe")?,
        addr_in_use: e("AddrInUse")?,
        addr_not_available: e("AddrNotAvailable")?,
        network_down: e("NetworkDown")?,
        network_unreachable: e("NetworkUnreachable")?,
        host_unreachable: e("HostUnreachable")?,
        permission_denied: e("PermissionDenied")?,
        unexpected_eof: e("UnexpectedEof")?,
        unaligned_binary: e("UnalignedBinary")?,
        invalid_port: e("InvalidPort")?,
        errno: e("Errno")?,
        socket,
        data,
        closed,
    })
}

fn tls_types(b: &mut Ids<'_>) -> Result<TlsTypes, Absent> {
    let module = ["scarlet", "net", "tls"];
    let tls_socket = stdlib_variants(b, &module, "TlsSocket")?("TlsSocket")?;
    let mut e = stdlib_variants(b, &module, "TlsError")?;
    Ok(TlsTypes {
        tls_socket,
        certificate_unknown_issuer: e("CertificateUnknownIssuer")?,
        certificate_expired: e("CertificateExpired")?,
        certificate_not_yet_valid: e("CertificateNotYetValid")?,
        certificate_revoked: e("CertificateRevoked")?,
        hostname_mismatch: e("HostnameMismatch")?,
        bad_certificate: e("BadCertificate")?,
        protocol_error: e("ProtocolError")?,
        handshake_failed: e("HandshakeFailed")?,
        invalid_server_name: e("InvalidServerName")?,
        transport: e("Transport")?,
    })
}

fn json_types(b: &mut Ids<'_>) -> Result<JsonTypes, Absent> {
    let module = ["scarlet", "json"];
    let doc = stdlib_variants(b, &module, "Doc")?("Doc")?;
    let parse_error = stdlib_variants(b, &module, "ParseError")?("ParseError")?;
    let reasons = {
        let mut r = stdlib_variants(b, &module, "ParseReason")?;
        ParseReasons {
            unexpected_end: r("UnexpectedEnd")?,
            unexpected_byte: r("UnexpectedByte")?,
            trailing_data: r("TrailingData")?,
            unterminated_string: r("UnterminatedString")?,
            bad_escape: r("BadEscape")?,
            bad_unicode: r("BadUnicode")?,
            bad_number: r("BadNumber")?,
            not_utf8: r("NotUtf8")?,
            not_whole_bytes: r("NotWholeBytes")?,
            too_large: r("TooLarge")?,
        }
    };
    let mut j = stdlib_variants(b, &module, "Json")?;
    Ok(JsonTypes {
        doc,
        parse_error,
        reasons,
        null: j("Null")?,
        boolean: j("Boolean")?,
        integer: j("Integer")?,
        real: j("Real")?,
        str: j("Str")?,
        list: j("List")?,
        object: j("Object")?,
        number: j("Number")?,
    })
}

fn http_types(b: &mut Ids<'_>) -> Result<HttpTypes, Absent> {
    let h1 = ["scarlet", "http", "h1"];
    let header = stdlib_variants(b, &["scarlet", "http", "headers"], "Header")?("Header")?;
    let (http10, http11) = {
        let mut v = stdlib_variants(b, &h1, "Version")?;
        (v("Http10")?, v("Http11")?)
    };
    let head_flags = stdlib_variants(b, &h1, "HeadFlags")?("HeadFlags")?;
    let (conn_neither, conn_close, conn_keep_alive, conn_both) = {
        let mut c = stdlib_variants(b, &h1, "ConnTokens")?;
        (
            c("ConnNeither")?,
            c("ConnClose")?,
            c("ConnKeepAlive")?,
            c("ConnBoth")?,
        )
    };
    let (parsed_done, parsed_need_more, parsed_bad) = {
        let mut p = stdlib_variants(b, &h1, "Parsed")?;
        (p("Done")?, p("NeedMore")?, p("Bad")?)
    };
    let (response_done, response_need_more, response_bad) = {
        let mut r = stdlib_variants(b, &h1, "ParsedResponse")?;
        (
            r("ResponseDone")?,
            r("ResponseNeedMore")?,
            r("ResponseBad")?,
        )
    };
    let (bad_status_line, bad_version, bad_field, head_too_large, bad_framing) = {
        let mut x = stdlib_variants(b, &h1, "BadResponse")?;
        (
            x("BadStatusLine")?,
            x("BadVersion")?,
            x("BadField")?,
            x("HeadTooLarge")?,
            x("BadFraming")?,
        )
    };
    let (no_body, length, chunked, framing_invalid) = {
        let mut f = stdlib_variants(b, &h1, "Framing")?;
        (f("NoBody")?, f("Length")?, f("Chunked")?, f("Invalid")?)
    };
    let (chunked_done, chunked_need_more, chunked_bad) = {
        let mut c = stdlib_variants(b, &h1, "ChunkBody")?;
        (c("ChunkedDone")?, c("ChunkedNeedMore")?, c("ChunkedBad")?)
    };
    Ok(HttpTypes {
        header,
        http10,
        http11,
        head_flags,
        conn_neither,
        conn_close,
        conn_keep_alive,
        conn_both,
        parsed_done,
        parsed_need_more,
        parsed_bad,
        response_done,
        response_need_more,
        response_bad,
        bad_status_line,
        bad_version,
        bad_field,
        head_too_large,
        bad_framing,
        no_body,
        length,
        chunked,
        framing_invalid,
        chunked_done,
        chunked_need_more,
        chunked_bad,
    })
}

#[cfg(test)]
mod tests;
