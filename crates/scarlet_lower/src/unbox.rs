//! Functions that give back the parts of a tuple by themselves.
//!
//! A function whose every way out builds a tuple, or goes on as another such function, can have a
//! worker: a copy of its body that gives back the parts in registers ([`Results::Parts`]) and builds
//! no tuple. The function keeps its own body, so a closure of it, a call through a function value,
//! a call that keeps the tuple whole and a tail call from a function with no worker cost what they
//! did before. A call by name whose tuple is only taken apart goes to the worker and binds the
//! parts ([`CoreExpr::LetParts`]), and each read of a field of the tuple is the part. In a worker,
//! a return of what a call gives and a tail call go to the other's worker, so a tail call stays
//! one. nbody's `pull`, which calls itself behind a call, is the test of this.
//!
//! A function has a worker only where some call takes its tuple apart, or another's worker goes on
//! as it, and only when its parts are no more than [`MAX_PARTS`] and each is of the kind the caller
//! holds it as: a part that a generic function counts and the caller does not would be given up by
//! neither.
//!
//! It runs once every body is final, before the counts are stated, so a worker is lent to and
//! counted like any other function.

use std::collections::{BTreeMap, BTreeSet};

use scarlet_ir::rty::Repr;
use scarlet_ir::tivec::TiVec;

use super::{
    Atom, Callee, CoreBind, CoreExpr, CoreFn, FuncIdx, Load, LocalId, MAX_PARTS, PrimOp, Results,
};
use crate::program::{InternalLinkError, LinkError, Table};
use crate::typed_ir::{RTy, ResolvedPool};

/// The functions that have workers.
pub(crate) struct Plan {
    workers: BTreeMap<FuncIdx, Worker>,
}

/// The worker of a function.
#[derive(Clone)]
struct Worker {
    at: FuncIdx,
    shape: Shape,
}

/// The parts of a tuple, and the kind of each.
#[derive(Clone, PartialEq, Eq)]
struct Shape {
    parts: Vec<RTy>,
    reprs: Vec<Repr>,
}

/// The body that calls are taken apart in.
#[derive(Clone, Copy)]
pub(crate) enum In {
    /// A toplevel's.
    Top,
    /// The function's own, which builds its tuple.
    Own(FuncIdx),
    /// The worker of the function, which gives back the parts of what it returns.
    Worker(FuncIdx),
}

/// What a way out of a body is.
enum Way {
    /// A return of a tuple that the body builds.
    Built,
    /// A return of what a call by name gives, with the type the body has of it.
    Called(Named, RTy),
    /// A tail call by name.
    Tail(Named),
    /// Any other.
    Other,
}

/// A function that a call names.
#[derive(Clone, Copy)]
enum Named {
    /// The one that the body is of.
    Itself,
    Func(FuncIdx),
}

impl Named {
    fn of(callee: Callee) -> Option<Named> {
        match callee {
            Callee::Known(f) => Some(Named::Func(f)),
            Callee::Self_ => Some(Named::Itself),
            Callee::Local(_) => None,
        }
    }
}

/// What a body does that decides whether its function can have a worker, and which can.
#[derive(Default)]
struct Outline {
    ways: Vec<Way>,
    /// The calls by name whose tuple nothing reads but reads of its fields, with the type the body
    /// has of what each gives.
    apart: Vec<(Callee, RTy)>,
    /// Whether it reads the closure that it runs as. A worker runs as none.
    closure: bool,
}

/// The locals of `e` that something reads other than as a tuple whose field it reads. In a worker
/// a return reads none, since it gives back the parts of what it returned.
fn read_whole(e: &CoreExpr, within: In) -> BTreeSet<LocalId> {
    let mut whole = BTreeSet::new();
    each_ref(e, &mut |e| {
        let part = match e {
            CoreExpr::Let {
                rhs:
                    Atom::PrimOp {
                        op: PrimOp::TupleField(_),
                        ..
                    },
                ..
            } => true,
            CoreExpr::Ret(_) => matches!(within, In::Worker(_)),
            CoreExpr::Let { .. }
            | CoreExpr::LetParts { .. }
            | CoreExpr::SetGlobal { .. }
            | CoreExpr::Join { .. }
            | CoreExpr::Drop { .. }
            | CoreExpr::Open { .. }
            | CoreExpr::Switch { .. }
            | CoreExpr::NoArm
            | CoreExpr::If { .. }
            | CoreExpr::Probe { .. }
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. } => false,
        };
        if !part {
            reads(e, &mut |l| {
                whole.insert(l);
            });
        }
    });
    whole
}

/// Note what `e` does in `out`.
fn outline(e: &CoreExpr, out: &mut Outline) {
    let mut built: BTreeSet<LocalId> = BTreeSet::new();
    let mut called: BTreeMap<LocalId, (Callee, RTy)> = BTreeMap::new();
    let mut rets: Vec<LocalId> = Vec::new();
    // How often each local is read, but by a read of a part of it, which the part takes the place
    // of. A tuple that something else reads is built where it is, and is no part of a worker.
    let mut reads_of: BTreeMap<LocalId, usize> = BTreeMap::new();
    each_ref(e, &mut |e| {
        let part = matches!(
            e,
            CoreExpr::Let {
                rhs: Atom::PrimOp {
                    op: PrimOp::TupleField(_),
                    ..
                },
                ..
            }
        );
        if !part {
            reads(e, &mut |l| {
                let n = reads_of.entry(l).or_default();
                *n = n.saturating_add(1);
            });
        }
    });
    each_ref(e, &mut |e| match e {
        CoreExpr::Let { bind, rhs, .. } => match rhs {
            Atom::PrimOp {
                op: PrimOp::MakeTuple,
                ..
            } => {
                built.insert(bind.id);
            }
            Atom::Call { callee, .. } => {
                called.insert(bind.id, (*callee, bind.ty));
                if !reads_of.contains_key(&bind.id) {
                    out.apart.push((*callee, bind.ty));
                }
            }
            Atom::Load(Load::Capture(_) | Load::SelfClosure) => out.closure = true,
            Atom::Load(Load::Global(_))
            | Atom::Local(_)
            | Atom::Const(_)
            | Atom::Nil
            | Atom::Bool(_)
            | Atom::Ctor { .. }
            | Atom::Update { .. }
            | Atom::PrimOp { .. }
            | Atom::Intrinsic { .. }
            | Atom::Closure { .. } => {}
        },
        CoreExpr::Ret(x) => rets.push(*x),
        CoreExpr::TailCall { callee, .. } => {
            out.ways
                .push(Named::of(*callee).map_or(Way::Other, Way::Tail));
        }
        CoreExpr::LetParts { .. } | CoreExpr::RetParts(_) => out.ways.push(Way::Other),
        CoreExpr::SetGlobal { .. }
        | CoreExpr::Join { .. }
        | CoreExpr::Drop { .. }
        | CoreExpr::Open { .. }
        | CoreExpr::Switch { .. }
        | CoreExpr::NoArm
        | CoreExpr::If { .. }
        | CoreExpr::Probe { .. }
        | CoreExpr::Jump { .. } => {}
    });
    for x in rets {
        if reads_of.get(&x).copied().unwrap_or(0) > 1 {
            out.ways.push(Way::Other);
            continue;
        }
        let way = match called.get(&x) {
            None if built.contains(&x) => Way::Built,
            Some((callee, ty)) => Named::of(*callee).map_or(Way::Other, |f| Way::Called(f, *ty)),
            None => Way::Other,
        };
        out.ways.push(way);
    }
}

/// The parts of a tuple of type `ty`, when there may be a worker that gives them back, with the
/// kind of each.
fn parts_of(pool: &ResolvedPool, ty: RTy) -> Result<Option<Shape>, LinkError> {
    let elems = pool.tuple_elems(ty).map_err(InternalLinkError::from)?;
    let Some(elems) = elems.filter(|elems| (2..=MAX_PARTS).contains(&elems.len())) else {
        return Ok(None);
    };
    let mut reprs = Vec::with_capacity(elems.len());
    for elem in elems {
        reprs.push(pool.repr(*elem).map_err(InternalLinkError::from)?);
    }
    let parts = elems.to_vec();
    Ok(Some(Shape { parts, reprs }))
}

impl Plan {
    /// Which of `fns` have workers, numbered from `first` on. `tops` are the toplevels, whose calls
    /// may ask for workers too.
    pub(crate) fn new(
        pool: &ResolvedPool,
        fns: &BTreeMap<FuncIdx, &CoreFn>,
        tops: &[&CoreFn],
        first: usize,
    ) -> Result<Plan, LinkError> {
        let mut outlines = BTreeMap::new();
        let mut shapes: BTreeMap<FuncIdx, Shape> = BTreeMap::new();
        for (f, core) in fns {
            let mut out = Outline::default();
            outline(&core.body, &mut out);
            if let Some(parts) = parts_of(pool, core.ret_ty)?
                && core.results == Results::One
                && !out.closure
            {
                shapes.insert(*f, parts);
            }
            outlines.insert(*f, out);
        }
        // What a caller holds as `ty` fits the worker of `g` when each part is of one kind there.
        let fits = |shapes: &BTreeMap<FuncIdx, Shape>, g: FuncIdx, ty| {
            let Some(shape) = shapes.get(&g) else {
                return Ok(false);
            };
            let held = parts_of(pool, ty)?;
            Ok::<bool, LinkError>(held.is_some_and(|held| held.reprs == shape.reprs))
        };
        // Take out each whose ways out are not all of those that can stay.
        loop {
            let mut out = Vec::new();
            for f in shapes.keys() {
                let Some(outline) = outlines.get(f) else {
                    continue;
                };
                let ret_ty = fns.get(f).map(|core| core.ret_ty);
                for way in &outline.ways {
                    let stays = match way {
                        Way::Built | Way::Tail(Named::Itself) => true,
                        Way::Called(Named::Itself, ty) => fits(&shapes, *f, *ty)?,
                        Way::Called(Named::Func(g), ty) => fits(&shapes, *g, *ty)?,
                        Way::Tail(Named::Func(g)) => match ret_ty {
                            Some(ty) => fits(&shapes, *g, ty)?,
                            None => false,
                        },
                        Way::Other => false,
                    };
                    if !stays {
                        out.push(*f);
                        break;
                    }
                }
            }
            if out.is_empty() {
                break;
            }
            out.iter().for_each(|f| {
                shapes.remove(f);
            });
        }
        // Those whose tuple some call takes apart, and those that the workers of these go on as.
        let mut wanted: BTreeSet<FuncIdx> = BTreeSet::new();
        let all = outlines.iter().map(|(f, outline)| (Some(*f), outline));
        let mut top_outlines = Vec::new();
        for top in tops {
            let mut out = Outline::default();
            outline(&top.body, &mut out);
            top_outlines.push(out);
        }
        let all = all.chain(top_outlines.iter().map(|outline| (None, outline)));
        for (this, outline) in all {
            for (callee, ty) in &outline.apart {
                let to = match callee {
                    Callee::Known(g) => Some(*g),
                    Callee::Self_ => this,
                    Callee::Local(_) => None,
                };
                if let Some(g) = to
                    && fits(&shapes, g, *ty)?
                {
                    wanted.insert(g);
                }
            }
        }
        let mut work: Vec<FuncIdx> = wanted.iter().copied().collect();
        while let Some(f) = work.pop() {
            let Some(outline) = outlines.get(&f) else {
                continue;
            };
            for way in &outline.ways {
                if let Way::Called(Named::Func(g), _) | Way::Tail(Named::Func(g)) = way
                    && shapes.contains_key(g)
                    && wanted.insert(*g)
                {
                    work.push(*g);
                }
            }
        }
        let mut workers = BTreeMap::new();
        for f in wanted {
            let shape = shapes.remove(&f).ok_or(InternalLinkError::NoBody(f))?;
            let at = first.checked_add(workers.len());
            let at = at.and_then(|at| u32::try_from(at).ok());
            let at = FuncIdx(at.ok_or(LinkError::TooMany(Table::Functions))?);
            workers.insert(f, Worker { at, shape });
        }
        Ok(Plan { workers })
    }

    /// Each function that has a worker, with the worker, in the order of the workers.
    pub(crate) fn workers(&self) -> impl Iterator<Item = (FuncIdx, FuncIdx)> + '_ {
        self.workers.iter().map(|(f, worker)| (*f, worker.at))
    }

    /// The worker of `f`, whose own body `core` is: the body, with every call that a worker can
    /// take going to that worker, and the parts of what it returns given back. `locals` are its
    /// own.
    pub(crate) fn worker(
        &self,
        pool: &ResolvedPool,
        f: FuncIdx,
        core: &CoreFn,
        locals: &mut TiVec<LocalId, RTy>,
    ) -> Result<CoreFn, LinkError> {
        let worker = self.workers.get(&f).ok_or(InternalLinkError::NoBody(f))?;
        let mut core = core.clone();
        let mut built = self.calls(pool, &mut core.body, locals, In::Worker(f))?;
        each(&mut core.body, &mut |e| {
            if let CoreExpr::Let {
                bind,
                rhs:
                    Atom::PrimOp {
                        op: PrimOp::MakeTuple,
                        args,
                    },
                ..
            } = e
            {
                built.insert(bind.id, args.clone());
            }
            Ok(())
        })?;
        each(&mut core.body, &mut |e| {
            match e {
                CoreExpr::Ret(x) => {
                    let parts = built.get(x).ok_or(InternalLinkError::NotParts(*x))?;
                    *e = CoreExpr::RetParts(parts.clone());
                }
                CoreExpr::TailCall { callee, .. } => {
                    if let Callee::Known(g) = *callee {
                        let to = self.workers.get(&g).ok_or(InternalLinkError::NoBody(g))?;
                        *callee = Callee::Known(to.at);
                    }
                }
                CoreExpr::Let { .. }
                | CoreExpr::LetParts { .. }
                | CoreExpr::SetGlobal { .. }
                | CoreExpr::Join { .. }
                | CoreExpr::Drop { .. }
                | CoreExpr::Open { .. }
                | CoreExpr::Switch { .. }
                | CoreExpr::NoArm
                | CoreExpr::If { .. }
                | CoreExpr::Probe { .. }
                | CoreExpr::RetParts(_)
                | CoreExpr::Jump { .. } => {}
            }
            Ok(())
        })?;
        drop_unread(&mut core.body, &built.into_keys().collect())?;
        core.results = Results::Parts(worker.shape.parts.clone());
        Ok(core)
    }

    /// Have each call by name in `body` whose tuple is only taken apart, and that a worker can
    /// take, go to that worker and bind the parts, and read those where it read the tuple's fields.
    /// `within` says whose body it is. Gives each tuple that such a call gave, with its parts; in a
    /// worker that is what a return gives back the parts of, and elsewhere nothing reads it.
    pub(crate) fn calls(
        &self,
        pool: &ResolvedPool,
        body: &mut CoreExpr,
        locals: &mut TiVec<LocalId, RTy>,
        within: In,
    ) -> Result<BTreeMap<LocalId, Vec<LocalId>>, LinkError> {
        let whole = read_whole(body, within);
        let mut built: BTreeMap<LocalId, Vec<LocalId>> = BTreeMap::new();
        each(body, &mut |e| {
            let CoreExpr::Let {
                bind,
                rhs: Atom::Call { callee, args },
                body,
            } = e
            else {
                return Ok(());
            };
            // A worker's own name is the worker, so a call of itself that takes the tuple whole
            // calls the function by its index.
            let whole_self = match (*callee, within) {
                (Callee::Self_, In::Worker(f)) => Some(Callee::Known(f)),
                (Callee::Self_, In::Own(_) | In::Top)
                | (Callee::Known(_) | Callee::Local(_), _) => None,
            };
            let worker_of = |f| self.workers.get(&f);
            let to = match (*callee, within) {
                (Callee::Known(g), _) => worker_of(g).map(|w| (Callee::Known(w.at), w)),
                (Callee::Self_, In::Worker(f)) => worker_of(f).map(|w| (Callee::Self_, w)),
                (Callee::Self_, In::Own(f)) => worker_of(f).map(|w| (Callee::Known(w.at), w)),
                (Callee::Self_, In::Top) | (Callee::Local(_), _) => None,
            };
            let tuple = *bind;
            let parts = match to {
                Some((to, worker)) if !whole.contains(&tuple.id) => {
                    held_parts(pool, tuple.ty, worker)?.map(|elems| (to, elems))
                }
                Some(_) | None => None,
            };
            let Some((to, elems)) = parts else {
                if let Some(own) = whole_self {
                    *callee = own;
                }
                return Ok(());
            };
            let mut binds = Vec::with_capacity(elems.len());
            for ty in elems {
                let id = locals
                    .push(ty)
                    .map_err(|_| LinkError::TooMany(Table::Locals))?;
                binds.push(CoreBind::new(id, ty));
            }
            let parts: Vec<LocalId> = binds.iter().map(|b| b.id).collect();
            built.insert(tuple.id, parts.clone());
            let rest = std::mem::replace(&mut **body, CoreExpr::NoArm);
            let args = std::mem::take(args);
            *e = CoreExpr::LetParts {
                binds,
                callee: to,
                args,
                body: Box::new(CoreExpr::Let {
                    bind: tuple,
                    rhs: Atom::prim(PrimOp::MakeTuple, parts),
                    body: Box::new(rest),
                }),
            };
            Ok(())
        })?;
        if built.is_empty() {
            return Ok(built);
        }
        // A read of a field of one of those tuples is the part.
        let mut part_of: BTreeMap<LocalId, LocalId> = BTreeMap::new();
        each(body, &mut |e| {
            while let CoreExpr::Let {
                bind,
                rhs:
                    Atom::PrimOp {
                        op: PrimOp::TupleField(i),
                        args,
                    },
                body,
            } = e
                && let [tuple] = args.as_slice()
                && let Some(part) = built
                    .get(tuple)
                    .and_then(|parts| parts.get(usize::from(*i)))
            {
                part_of.insert(bind.id, *part);
                *e = std::mem::replace(&mut **body, CoreExpr::NoArm);
            }
            Ok(())
        })?;
        each(body, &mut |e| {
            rename(e, &|l| part_of.get(&l).copied().unwrap_or(l));
            Ok(())
        })?;
        drop_unread(body, &built.keys().copied().collect())?;
        Ok(built)
    }
}

/// The types of the parts of a tuple of type `ty`, when `worker` gives them back as the caller
/// holds them.
fn held_parts(
    pool: &ResolvedPool,
    ty: RTy,
    worker: &Worker,
) -> Result<Option<Vec<RTy>>, LinkError> {
    let held = parts_of(pool, ty)?;
    Ok(held.and_then(|held| (held.reprs == worker.shape.reprs).then_some(held.parts)))
}

/// Take out the `Let` of each of `tuples` that nothing reads.
fn drop_unread(body: &mut CoreExpr, tuples: &BTreeSet<LocalId>) -> Result<(), LinkError> {
    let mut read: BTreeSet<LocalId> = BTreeSet::new();
    each(body, &mut |e| {
        reads(e, &mut |l| {
            read.insert(l);
        });
        Ok(())
    })?;
    each(body, &mut |e| {
        while let CoreExpr::Let { bind, body, .. } = e
            && tuples.contains(&bind.id)
            && !read.contains(&bind.id)
        {
            *e = std::mem::replace(&mut **body, CoreExpr::NoArm);
        }
        Ok(())
    })
}

/// Call `f` with each node of `e`, the outer first. What `f` leaves in a node's place is gone
/// into. The nodes are walked in a loop, so a long spine costs no stack.
fn each(
    e: &mut CoreExpr,
    f: &mut impl FnMut(&mut CoreExpr) -> Result<(), LinkError>,
) -> Result<(), LinkError> {
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        f(e)?;
        match e {
            CoreExpr::Let { body, .. }
            | CoreExpr::LetParts { body, .. }
            | CoreExpr::SetGlobal { body, .. } => work.push(body),
            CoreExpr::Join { cont, body, .. } => work.extend([&mut **cont, &mut **body]),
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
            CoreExpr::Switch { cases, default, .. } => {
                work.extend(cases.arms_mut());
                work.extend(default.as_deref_mut());
            }
            CoreExpr::If {
                then: a, els: b, ..
            }
            | CoreExpr::Probe {
                hit: a, miss: b, ..
            } => work.extend([&mut **a, &mut **b]),
            CoreExpr::NoArm
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. } => {}
        }
    }
    Ok(())
}

/// [`each`], to look at.
fn each_ref(e: &CoreExpr, f: &mut impl FnMut(&CoreExpr)) {
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        f(e);
        match e {
            CoreExpr::Let { body, .. }
            | CoreExpr::LetParts { body, .. }
            | CoreExpr::SetGlobal { body, .. } => work.push(body),
            CoreExpr::Join { cont, body, .. } => work.extend([&**cont, &**body]),
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
            CoreExpr::Switch { cases, default, .. } => {
                work.extend(cases.arms());
                work.extend(default.as_deref());
            }
            CoreExpr::If {
                then: a, els: b, ..
            }
            | CoreExpr::Probe {
                hit: a, miss: b, ..
            } => work.extend([&**a, &**b]),
            CoreExpr::NoArm
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. } => {}
        }
    }
}

/// Call `f` with each local that the node `e` reads, but for what is behind it.
fn reads(e: &CoreExpr, f: &mut impl FnMut(LocalId)) {
    match e {
        CoreExpr::Let { rhs, .. } => rhs.for_each_operand(f),
        CoreExpr::LetParts { callee, args, .. } | CoreExpr::TailCall { callee, args } => {
            callee.local().into_iter().for_each(&mut *f);
            args.iter().for_each(|l| f(*l));
        }
        CoreExpr::SetGlobal { value: x, .. }
        | CoreExpr::Switch { scrut: x, .. }
        | CoreExpr::If { cond: x, .. }
        | CoreExpr::Ret(x) => f(*x),
        CoreExpr::Probe { args: xs, .. }
        | CoreExpr::RetParts(xs)
        | CoreExpr::Jump { args: xs, .. } => xs.iter().for_each(|l| f(*l)),
        CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
        CoreExpr::Join { .. } | CoreExpr::NoArm => {}
    }
}

/// Put `f` of each local that the node `e` reads in its place, but for what is behind it.
fn rename(e: &mut CoreExpr, f: &impl Fn(LocalId) -> LocalId) {
    match e {
        CoreExpr::Let { rhs, .. } => rhs.rename(f),
        CoreExpr::LetParts { callee, args, .. } | CoreExpr::TailCall { callee, args } => {
            *callee = callee.renamed(f);
            args.iter_mut().for_each(|l| *l = f(*l));
        }
        CoreExpr::SetGlobal { value: x, .. }
        | CoreExpr::Switch { scrut: x, .. }
        | CoreExpr::If { cond: x, .. }
        | CoreExpr::Ret(x) => *x = f(*x),
        CoreExpr::Probe { args: xs, .. }
        | CoreExpr::RetParts(xs)
        | CoreExpr::Jump { args: xs, .. } => xs.iter_mut().for_each(|l| *l = f(*l)),
        CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
        CoreExpr::Join { .. } | CoreExpr::NoArm => {}
    }
}

#[cfg(test)]
mod tests;
