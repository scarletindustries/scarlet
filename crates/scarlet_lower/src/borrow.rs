//! Which parameters a function can be lent, and the functions that are made for callers that
//! lend.
//!
//! A frame holds a reference to each of its parameters, so a caller that reads an argument again
//! behind the call copies it, and the callee gives the copy up. A function that only looks at a
//! parameter needs neither: what the caller holds lives until the caller gives it up, which is
//! behind the call. So where a call passes what its frame still holds, or what is lent to the
//! frame itself, it can be a call of another version of the function, which the argument is lent
//! to. A call that passes the last reference is never one of those, so nothing lives longer for
//! being lent, and what a walk over a list frees as it goes it still frees.
//!
//! A parameter can be lent when nothing in the body keeps it: it is not stored, returned, handed
//! to a function value, changed in place, or passed where another function holds it. What is read
//! out of it is lent with it where nothing keeps that either, and has a reference of its own
//! otherwise. An Int is never lent, because a small one has no reference to give up.
//!
//! A join keeps its first part so that the others may go behind that in its cell. What is lent is
//! held by someone else too, so nothing could go behind it there, and a join of it makes a new cell
//! whether it is lent or not. So a join only looks at its parts here.
//!
//! A walk that reads many parts of each cell at once is not lent the cells, because a cell that the
//! frame holds it takes apart with one instruction.
//!
//! What a version saves is a share and a drop for each call, and it is a function more to compile
//! and to load. So a frame that nothing is lent to lends only to a function that calls itself,
//! which may go down a list by it. A version is made where a call asks for it. A closure of a
//! function runs the function itself.

use std::collections::{BTreeMap, BTreeSet};

use scarlet_ir::intrinsic::Intrinsic;
use scarlet_ir::rty::{Prim, Repr, ResolvedPool};
use scarlet_ir::tivec::{Idx, TiVec};

use super::{
    Atom, Callee, CoreBind, CoreExpr, CoreFn, FuncIdx, Lent, Load, LocalId, PrimOp, Takes,
};
use crate::program::{InternalLinkError, LinkError, Table};

/// How many versions of a function are made beside itself.
const VERSIONS: usize = 2;

/// The most nodes of a body that something can be lent to. What a version saves is little beside a
/// longer one.
const NODES: usize = 80;

/// The most parts of a cell that a walk which is lent it reads at once. One [`CoreExpr::Open`] takes
/// them all out of a cell that the frame holds, and a lent part is read by itself, so a walk that
/// reads more of each cell is dearer lent.
const PARTS: usize = 3;

/// What a body does with its locals.
#[derive(Debug, Default)]
struct Outline {
    params: Vec<LocalId>,
    /// For each local, whether the body keeps it somewhere. One past the end is not kept.
    kept: Vec<bool>,
    /// Each local that is a part of another and that may be a cell and is no Int, with that other,
    /// in the order they are bound.
    parts: Vec<(LocalId, LocalId)>,
    /// Each local that is passed to a function by name, with the place. They are in order.
    passed: Vec<(LocalId, (FuncIdx, usize))>,
    /// Whether it reads the closure that it runs as.
    closure: bool,
    /// Whether it calls itself by name.
    walks: bool,
}

impl Outline {
    fn keep(&mut self, x: LocalId) {
        let at = x.index();
        if self.kept.len() <= at {
            self.kept.resize(at.saturating_add(1), false);
        }
        if let Some(kept) = self.kept.get_mut(at) {
            *kept = true;
        }
    }

    fn keeps(&self, x: LocalId) -> bool {
        self.kept.get(x.index()) == Some(&true)
    }

    /// Where `x` is passed to a function by name.
    fn passed(&self, x: LocalId) -> impl Iterator<Item = (FuncIdx, usize)> {
        let start = self.passed.partition_point(|(of, _)| *of < x);
        let from = self.passed.iter().skip(start);
        from.take_while(move |(of, _)| *of == x).map(|(_, to)| *to)
    }
}

/// Whether a value that is bound as `bind` may be lent, as far as its type says.
fn lent(pool: &ResolvedPool, bind: &CoreBind) -> Result<bool, InternalLinkError> {
    let counted = pool.repr(bind.ty)? == Repr::Counted;
    Ok(counted && pool.prim_of(bind.ty)? != Some(Prim::Int))
}

/// The walk that makes an [`Outline`] of each function.
struct Walk<'p, 'f> {
    pool: &'p ResolvedPool,
    this: FuncIdx,
    out: Outline,
    work: Vec<&'f CoreExpr>,
    /// Each local that a case has said which constructor it is of.
    known: Vec<LocalId>,
    /// The fields of those that are read one after another, up to here.
    run: Vec<(LocalId, u16)>,
}

impl<'f> Walk<'_, 'f> {
    /// What `f` does, when it is short enough for that to matter.
    fn outline(
        &mut self,
        this: FuncIdx,
        f: &'f CoreFn,
    ) -> Result<Option<Outline>, InternalLinkError> {
        self.this = this;
        self.out = Outline::default();
        self.out.params = f.params.iter().map(|p| p.id).collect();
        self.work.clear();
        self.known.clear();
        self.work.push(&f.body);
        let mut nodes = 0usize;
        while let Some(e) = self.work.pop() {
            nodes = nodes.saturating_add(1);
            if nodes > NODES {
                return Ok(None);
            }
            self.read(e);
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    self.line(bind, rhs)?;
                    self.work.push(body);
                }
                CoreExpr::LetParts {
                    callee, args, body, ..
                } => {
                    self.call(*callee, args);
                    self.work.push(body);
                }
                CoreExpr::SetGlobal { value, body, .. } => {
                    self.out.keep(*value);
                    self.work.push(body);
                }
                CoreExpr::Join { cont, body, .. } => {
                    self.work.push(cont);
                    self.work.push(body);
                }
                CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default,
                } => {
                    self.known.push(*scrut);
                    self.work.extend(cases.arms());
                    self.work.extend(default.as_deref());
                }
                CoreExpr::NoArm => {}
                CoreExpr::If { then, els, .. } => {
                    self.work.push(then);
                    self.work.push(els);
                }
                CoreExpr::Probe {
                    op,
                    args,
                    hit,
                    miss,
                    ..
                } => {
                    for (i, x) in args.iter().enumerate() {
                        self.use_of(*x, op.takes(i));
                    }
                    self.work.push(hit);
                    self.work.push(miss);
                }
                CoreExpr::Ret(x) => {
                    self.out.keep(*x);
                }
                CoreExpr::RetParts(xs) => xs.iter().for_each(|x| self.out.keep(*x)),
                CoreExpr::TailCall { callee, args } => self.call(*callee, args),
                CoreExpr::Jump { args, .. } => args.iter().for_each(|x| self.out.keep(*x)),
            }
        }
        let mut out = std::mem::take(&mut self.out);
        out.passed.sort_unstable();
        Ok(Some(out))
    }

    /// Keep a cell that too much is read of at once.
    fn read(&mut self, e: &CoreExpr) {
        if let CoreExpr::Let { rhs, .. } = e
            && let Atom::PrimOp { op, args } = rhs
            && let (PrimOp::Field(field), [cell]) = (op, args.as_slice())
            && self.known.contains(cell)
        {
            if !self.run.contains(&(*cell, *field)) {
                self.run.push((*cell, *field));
            }
            if self.run.iter().filter(|(of, _)| of == cell).count() > PARTS {
                self.out.keep(*cell);
            }
        } else {
            self.run.clear();
        }
    }

    fn line(&mut self, bind: &CoreBind, rhs: &Atom) -> Result<(), InternalLinkError> {
        match rhs {
            Atom::PrimOp {
                op: PrimOp::Field(_) | PrimOp::TupleField(_),
                args,
            } => {
                let parts = args.iter().map(|of| (bind.id, *of));
                if lent(self.pool, bind)? {
                    self.out.parts.extend(parts);
                }
            }
            Atom::Call { callee, args } => self.call(*callee, args),
            Atom::Load(Load::Capture(_) | Load::SelfClosure) => self.out.closure = true,
            // A join only looks at what is lent to it.
            Atom::PrimOp {
                op:
                    PrimOp::StringConcat
                    | PrimOp::StringConcatMany
                    | PrimOp::BinaryConcatMany
                    | PrimOp::BinaryAppendInt,
                ..
            }
            | Atom::Intrinsic {
                intrinsic: Intrinsic::BinaryAppend,
                ..
            } => {}
            Atom::Load(Load::Global(_))
            | Atom::Local(_)
            | Atom::Const(_)
            | Atom::Nil
            | Atom::Bool(_)
            | Atom::Ctor { .. }
            | Atom::Update { .. }
            | Atom::PrimOp { .. }
            | Atom::Intrinsic { .. }
            | Atom::Closure { .. } => rhs.for_each_use(|x, takes| self.use_of(x, takes)),
        }
        Ok(())
    }

    fn use_of(&mut self, x: LocalId, takes: Takes) {
        match takes {
            Takes::Keeps => {
                self.out.keep(x);
            }
            Takes::Looks | Takes::Shares => {}
        }
    }

    fn call(&mut self, callee: Callee, args: &[LocalId]) {
        let to = match callee {
            Callee::Known(f) => f,
            Callee::Self_ => self.this,
            Callee::Local(f) => {
                self.out.keep(f);
                args.iter().for_each(|x| self.out.keep(*x));
                return;
            }
        };
        self.out.walks |= to == self.this;
        for (i, x) in args.iter().enumerate() {
            self.out.passed.push((*x, (to, i)));
        }
    }
}

/// A function with what is lent to it: one of the program's own, to which nothing is, or a version
/// of one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Version {
    pub of: FuncIdx,
    pub lent: Lent,
}

/// What can be lent to each function of a program, and the versions that calls have asked for.
pub(crate) struct Lending {
    outlines: TiVec<FuncIdx, Outline>,
    lendable: TiVec<FuncIdx, Lent>,
    /// Those that a call may ask for a version of: each that calls itself, and each that one of
    /// these calls, where something can be lent to it.
    open: BTreeSet<FuncIdx>,
    /// Every function that there is to be: those of the program, and then the versions in the
    /// order in which they were asked for.
    fns: TiVec<FuncIdx, Version>,
    /// The versions of each function that has any.
    versions: BTreeMap<FuncIdx, Vec<(FuncIdx, Lent)>>,
}

impl Lending {
    /// What can be lent to each of `fns`, which start with the first function.
    pub(crate) fn new<'f>(
        pool: &ResolvedPool,
        fns: impl Iterator<Item = Result<&'f CoreFn, LinkError>>,
        heads: &BTreeSet<FuncIdx>,
    ) -> Result<Lending, LinkError> {
        let mut lending = Lending {
            outlines: TiVec::new(),
            lendable: TiVec::new(),
            open: BTreeSet::new(),
            fns: TiVec::new(),
            versions: BTreeMap::new(),
        };
        let full = |_| LinkError::TooMany(Table::Functions);
        let mut walk = Walk {
            pool,
            this: FuncIdx(0),
            out: Outline::default(),
            work: Vec::new(),
            known: Vec::new(),
            run: Vec::new(),
        };
        for f in fns {
            let f = f?;
            let this = lending.fns.next_idx().map_err(full)?;
            let mut lendable = Lent::NONE;
            for (i, p) in f.params.iter().enumerate() {
                if lent(pool, p)? {
                    lendable = lendable.with(i);
                }
            }
            let outline = match lendable.none() {
                true => None,
                false => walk.outline(this, f)?,
            };
            let outline = outline.filter(|outline| !outline.closure);
            for (i, p) in f.params.iter().enumerate() {
                if outline.as_ref().is_none_or(|outline| outline.keeps(p.id)) {
                    lendable = lendable.without(i);
                }
            }
            let mut outline = outline.unwrap_or_default();
            outline.walks |= heads.contains(&this);
            lending.outlines.push(outline).map_err(full)?;
            lending.lendable.push(lendable).map_err(full)?;
            let own = Version {
                of: this,
                lent: Lent::NONE,
            };
            lending.fns.push(own).map_err(full)?;
        }
        lending.settle();
        lending.find_open();
        Ok(lending)
    }

    /// Take out each parameter that is passed where one is held.
    fn settle(&mut self) {
        // Each place that a parameter is passed to, with the parameter.
        let mut passed_by: Vec<((FuncIdx, usize), (FuncIdx, usize))> = Vec::new();
        for (f, outline) in (0..).map(FuncIdx).zip(&self.outlines) {
            for (i, p) in outline.params.iter().enumerate() {
                passed_by.extend(outline.passed(*p).map(|to| (to, (f, i))));
            }
        }
        passed_by.sort_unstable();
        let places = passed_by.iter().map(|(to, _)| *to);
        let held = places.filter(|(f, i)| !self.lendable(*f).has(*i));
        let mut held: Vec<(FuncIdx, usize)> = held.collect();
        while let Some(to) = held.pop() {
            let start = passed_by.partition_point(|(place, _)| *place < to);
            let from = passed_by.iter().skip(start);
            for (_, (f, i)) in from.take_while(|(place, _)| *place == to) {
                if let Some(lent) = self.lendable.get_mut(*f)
                    && lent.has(*i)
                {
                    *lent = lent.without(*i);
                    held.push((*f, *i));
                }
            }
        }
    }

    /// Find which functions a call may ask for a version of.
    fn find_open(&mut self) {
        let all = (0..).map(FuncIdx).zip(&self.outlines);
        let walks = all.filter(|(_, outline)| outline.walks);
        let mut work: Vec<FuncIdx> = walks.map(|(f, _)| f).collect();
        while let Some(f) = work.pop() {
            if !self.lendable(f).none()
                && let Some(outline) = self.outlines.get(f)
                && self.open.insert(f)
            {
                work.extend(outline.passed.iter().map(|(_, (to, _))| *to));
            }
        }
    }

    /// Whether [`Self::lend`] may give a version of `f`.
    pub(crate) fn opens(&self, f: FuncIdx) -> bool {
        self.open.contains(&f)
    }

    /// The parameters that can be lent to `f`.
    pub(crate) fn lendable(&self, f: FuncIdx) -> Lent {
        self.lendable.get(f).copied().unwrap_or(Lent::NONE)
    }

    /// Whether `f` calls itself.
    pub(crate) fn walks(&self, f: FuncIdx) -> bool {
        self.outlines.get(f).is_some_and(|outline| outline.walks)
    }

    /// The locals of `version` that are lent to it: its lent parameters, and each part of one that
    /// nothing keeps.
    pub(crate) fn locals(&self, version: Version) -> BTreeSet<LocalId> {
        let mut all = BTreeSet::new();
        let lends = !version.lent.none();
        let Some(outline) = self.outlines.get(version.of).filter(|_| lends) else {
            return all;
        };
        let params = outline.params.iter().enumerate();
        let params = params.filter(|(i, _)| version.lent.has(*i));
        all.extend(params.map(|(_, p)| *p));
        for (part, of) in &outline.parts {
            let mut to = outline.passed(*part);
            let looks = !outline.keeps(*part);
            if all.contains(of) && looks && to.all(|(f, i)| self.lendable(f).has(i)) {
                all.insert(*part);
            }
        }
        all
    }

    /// What function `f` is.
    pub(crate) fn version(&self, f: FuncIdx) -> Option<Version> {
        self.fns.get(f).copied()
    }

    /// The version of `f` for a call that can lend it the parameters in `lent`. When there is no
    /// room for that one, it is the one that is lent most of them.
    pub(crate) fn lend(&mut self, f: FuncIdx, lent: Lent) -> (FuncIdx, Version) {
        let own = (
            f,
            Version {
                of: f,
                lent: Lent::NONE,
            },
        );
        if lent.none() || !self.opens(f) {
            return own;
        }
        let made = self.versions.entry(f).or_default();
        let fits = |(_, has): &&(FuncIdx, Lent)| has.within(lent);
        let best = made.iter().filter(fits).max_by_key(|(_, has)| has.count());
        let (best, has) = best.copied().unwrap_or((f, Lent::NONE));
        let version = Version { of: f, lent };
        if has != lent
            && made.len() < VERSIONS
            && let Ok(at) = self.fns.push(version)
        {
            made.push((at, lent));
            return (at, version);
        }
        (best, Version { of: f, lent: has })
    }
}

#[cfg(test)]
mod tests;
