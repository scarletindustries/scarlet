//! Functions that are handed the fields of a record.
//!
//! A function that goes round with a record makes a new one for each turn, and the next turn takes it
//! apart. Such a function can have a worker, which is a copy of it that takes the fields as parameters of
//! their own, behind the others. A call that makes the record just to hand it over goes to the worker, and hands
//! over what the record would be made of. Every other call goes to the function. A loop that is over at once or goes
//! round once may cost a little more for it, and a longer one costs less.
//!
//! The function has to call itself, by itself or through others, and to make the record for that. Then a call
//! from elsewhere is looked at too. The function may do no more with the record than
//! read its fields, update it, hand it to itself in the same place and give it back. So a worker makes a
//! record only to give it back, and the call that came to it has made one less.
//!
//! What comes out of a join counts as made for a call when every way to the join makes it or gets it from
//! one of these functions, and one does make it. Taking apart what something else holds is dearer than handing it
//! on.
//!
//! A recursion may also hand the record from call to call, as `walk(right, walk(left, s))` does. Each
//! call that comes back would make the record again, and an update of it is made in place and makes
//! none. So there only a constructor counts as made for a call.
//!
//! The fields are in the place of one value, so they may not be held where a frame may be one of a great
//! many: neither the parameter nor what a call hands over is read behind a call that goes on. Nor may they push up
//! what is held there, as a callee's frame starts behind the last register that the caller needs. The
//! parameters have the first registers, so a call that goes on and may come back may hold those and nothing else.
//!
//! The fields end in another order than the record would end them, so nobody may be able to tell
//! ([`crate::quiet`]). And all of this is done once every body is settled, so what is put where, and what a trace
//! says, does not depend on it.

use std::collections::{BTreeMap, BTreeSet};

use scarlet_ir::tivec::{Idx, TiVec};
use scarlet_types::name::ModuleKey;

use super::{
    Atom, Callee, CoreBind, CoreExpr, CoreFn, FuncIdx, JoinId, Load, LocalId, PrimOp, VariantRef,
    nodes,
};
use crate::callgraph::{CallGraph, Naming, Outline};
use crate::lower::Lowered;
use crate::program::{InternalLinkError, LinkError, Table};
use crate::sink::is_read_behind_a_call;
use crate::spine::Frame;
use crate::tail_args;
use crate::told::few;
use crate::typed_ir::{RTy, ResolvedPool, Shapes};

/// The most fields of a record that are handed over, and the most arguments with them. A backend has a
/// short way to call with so many.
const FIELDS: usize = 4;
const ARGS: usize = 6;

/// The most nodes of a function that gets a worker, and of one whose calls are looked at. A function has one
/// worker at most, so a program is at most twice as long for them.
const NODES: usize = 300;

/// The most nodes of one whose calls are looked at from outside of the recursion. A longer one is gone over for a
/// call that is there once for all the turns.
const OUTSIDE: usize = 80;

/// What the types of a program say.
pub(crate) struct Types<'t> {
    pub pool: &'t ResolvedPool,
    pub shapes: &'t Shapes,
    /// Whether nobody can tell when a value of one ends.
    pub quiet: &'t mut dyn FnMut(RTy) -> Result<bool, LinkError>,
}

/// A function of a program, when nothing more is put in it.
#[derive(Clone, Copy)]
pub(crate) struct Func<'l> {
    pub module: &'l ModuleKey,
    pub body: &'l Lowered,
}

pub(crate) type Funcs<'l> = BTreeMap<FuncIdx, Func<'l>>;

/// The functions that have workers.
#[derive(Default)]
pub(crate) struct Plan {
    workers: BTreeMap<FuncIdx, Worker>,
}

struct Worker {
    at: FuncIdx,
    module: ModuleKey,
    /// The cycle that its function is in.
    cycle: Option<FuncIdx>,
    /// The functions that may call it. A worker of its module that is in the cycle may too.
    callers: BTreeMap<FuncIdx, Caller>,
    back: Back,
    takes: Takes,
}

/// Where a function that calls another is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Caller {
    /// In a cycle with it.
    Within,
    Outside,
}

/// Whether the calls of a cycle hand a record from one to the next.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Back {
    /// One that goes on may be given the record back.
    Comes,
    Never,
}

/// How a call comes to have a record for another function.
#[derive(Clone, Copy)]
struct How {
    made: Anew,
    /// Whether it is the last of its function, or holds no more than the parameters of that behind it.
    light: bool,
}

/// How a record is made.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Anew {
    Yes,
    /// Out of one that it may take the place of.
    Update,
}

impl How {
    /// Whether the record is handed over as its fields.
    fn goes(self, caller: Caller, back: Back) -> bool {
        let pays = back == Back::Never || self.made == Anew::Yes;
        pays && (caller == Caller::Outside || self.light)
    }
}

/// The parameter that is handed over as its fields.
#[derive(Clone)]
struct Takes {
    param: usize,
    variant: VariantRef,
    /// The type of each field.
    fields: Vec<RTy>,
}

/// The parameter of a worker that is not there any more, and the fields that are.
struct Taken {
    record: LocalId,
    fields: Vec<LocalId>,
}

impl Plan {
    /// Which of `fns` have workers, numbered from `first` on.
    pub(crate) fn new(types: Types<'_>, fns: &Funcs<'_>, first: usize) -> Result<Plan, LinkError> {
        let mut can: BTreeMap<FuncIdx, Vec<Record>> = BTreeMap::new();
        for (f, Func { body, .. }) in fns {
            let params = types.params(*f, &body.core)?;
            if !params.is_empty() {
                can.insert(*f, params);
            }
        }
        let hands = hands(&can, fns);
        if hands.is_empty() {
            return Ok(Plan::default());
        }
        let cycles = Cycles::of(types.pool, fns)?;
        let made = asked_for(hands, &cycles, fns);
        let records = made.values().flat_map(|by| by.keys());
        let mut records: BTreeSet<RTy> = records.map(|record| record.ty).collect();
        for ty in records.clone() {
            if !(types.quiet)(ty)? {
                records.remove(&ty);
            }
        }
        let fields = field_types(fns, &records);
        let mut workers = BTreeMap::new();
        for (f, by) in made {
            let takes = by.into_iter().find_map(|(record, by)| {
                let each = (0..=u16::MAX).take(record.fields);
                let each = each.map(|i| fields.get(&(record.ty, i)).copied());
                let takes = Takes {
                    param: record.param,
                    variant: record.variant,
                    fields: each.collect::<Option<_>>()?,
                };
                Some((takes, cycles.back(f, record.ty), by))
            });
            let Some((takes, back, mut callers)) = takes else {
                continue;
            };
            callers.insert(f, Caller::Within);
            let at = first.checked_add(workers.len());
            let at = at.and_then(|at| u32::try_from(at).ok());
            let at = FuncIdx(at.ok_or(LinkError::TooMany(Table::Functions))?);
            let of = fns.get(&f).ok_or(InternalLinkError::NoBody(f))?;
            let worker = Worker {
                at,
                module: of.module.clone(),
                cycle: cycles.cycle(f),
                callers,
                back,
                takes,
            };
            workers.insert(f, worker);
        }
        Ok(Plan { workers })
    }

    /// Each function that has a worker, with the worker, in the order of the workers.
    pub(crate) fn workers(&self) -> impl Iterator<Item = (FuncIdx, FuncIdx)> {
        self.workers.iter().map(|(f, worker)| (*f, worker.at))
    }

    /// The worker of `f`, whose own body is `own`.
    pub(crate) fn worker(&self, f: FuncIdx, own: &Lowered) -> Result<Lowered, LinkError> {
        let no_body = || InternalLinkError::NoBody(f);
        let worker = self.workers.get(&f).ok_or_else(no_body)?;
        let Takes {
            param,
            variant,
            fields,
        } = &worker.takes;
        let mut of = own.clone();
        let record = *of.core.params.get(*param).ok_or_else(no_body)?;
        let mut binds = Vec::with_capacity(fields.len());
        for ty in fields {
            binds.push(local(&mut of.locals, *ty)?);
        }
        let taken = Taken {
            record: record.id,
            fields: binds.iter().map(|b| b.id).collect(),
        };
        of.core.params.retain(|p| p.id != record.id);
        of.core.params.extend(binds);
        self.hand_over(f, Some(&taken), &mut of)?;
        // In a worker the running function is the worker.
        nodes::each(&mut of.core.body, &mut |e| {
            if let Some((callee, _)) = call_mut(e)
                && *callee == Callee::Known(worker.at)
            {
                *callee = Callee::Self_;
            }
        });
        taken.take(*variant, record.ty, &mut of)?;
        Ok(of)
    }

    /// `own`, which is the body of `f`, with each call that makes the record of a worker going to that. `None`
    /// when there is no such call.
    pub(crate) fn calls(&self, f: FuncIdx, own: &Lowered) -> Result<Option<Lowered>, LinkError> {
        let has_worker = |to: FuncIdx| self.worker_of(to, f).is_some();
        let Some(made) = Made::of(f, &own.core, None, has_worker) else {
            return Ok(None);
        };
        if made.is.is_empty() {
            return Ok(None);
        }
        let mut of = own.clone();
        let changed = self.hand_over(f, None, &mut of)?;
        Ok(changed.then_some(of))
    }

    /// The worker of `f`, and where `by` is, when that may call it.
    fn worker_of(&self, f: FuncIdx, by: FuncIdx) -> Option<(&Worker, Caller)> {
        let worker = self.workers.get(&f)?;
        let caller = worker.callers.get(&by).copied();
        let within = || {
            let by = self.workers.get(&by)?;
            let near = by.cycle == worker.cycle && by.module == worker.module;
            near.then_some(Caller::Within)
        };
        Some((worker, caller.or_else(within)?))
    }

    /// Have each call in `of`, which is code of `this`, that makes the record of a worker go to that, and hand
    /// over the record's fields. In a worker, of which `taken` is the parameter, one that hands that on does
    /// too. Says whether there was any.
    fn hand_over(
        &self,
        this: FuncIdx,
        taken: Option<&Taken>,
        of: &mut Lowered,
    ) -> Result<bool, LinkError> {
        let has_worker = |f: FuncIdx| self.worker_of(f, this).is_some();
        let record = taken.map(|taken| taken.record);
        let made = Made::of(this, &of.core, record, has_worker).unwrap_or_default();
        let locals = &mut of.locals;
        // What is handed over, and as what.
        let mut handed: BTreeMap<LocalId, &Takes> = BTreeMap::new();
        nodes::try_each(&mut of.core.body, &mut |e| {
            let Some((f, args)) = called(this, e) else {
                return Ok(());
            };
            let on = |takes: &Takes| {
                let taken = taken?;
                (args.get(takes.param) == Some(&taken.record)).then_some(taken)
            };
            let to = self.worker_of(f, this).and_then(|(worker, caller)| {
                let takes = &worker.takes;
                if let Some(taken) = on(takes) {
                    return Some((worker, Fields::There(taken.fields.clone())));
                }
                let record = *args.get(takes.param)?;
                let how = made.handed(e, record, takes.variant)?;
                how.goes(caller, worker.back)
                    .then_some((worker, Fields::Of(record)))
            });
            let Some((callee, args)) = call_mut(e) else {
                return Ok(());
            };
            let Some((worker, fields)) = to else {
                if taken.is_some() && *callee == Callee::Self_ {
                    *callee = Callee::Known(this);
                }
                return Ok(());
            };
            let takes = &worker.takes;
            *callee = Callee::Known(worker.at);
            let mut reads = Vec::new();
            let fields = match fields {
                Fields::There(fields) => fields,
                Fields::Of(record) => {
                    handed.insert(record, takes);
                    for (i, ty) in (0..).zip(&takes.fields) {
                        let bind = local(locals, *ty)?;
                        let rhs = Atom::prim(PrimOp::Field(i), vec![record]);
                        reads.push(Frame::Let { bind, rhs });
                    }
                    reads.iter().filter_map(Frame::bound).collect()
                }
            };
            args.splice(takes.param..=takes.param, None);
            args.extend(fields);
            let call = std::mem::replace(e, CoreExpr::NoArm);
            *e = Frame::wrap_all(reads, call);
            Ok(())
        })?;
        for (param, from) in &made.joined {
            if let Some(takes) = handed.get(param).copied() {
                handed.extend(from.iter().map(|l| (*l, takes)));
            }
        }
        // An update is made out of its parts too. One of what is handed over on another way is, so that nothing is left
        // that has to be there whole.
        nodes::try_each(&mut of.core.body, &mut |e| {
            let CoreExpr::Let { bind, rhs, .. } = e else {
                return Ok(());
            };
            let Atom::Update { base, sets, .. } = &*rhs else {
                return Ok(());
            };
            let takes = handed.get(&bind.id).or_else(|| handed.get(base));
            let Some(takes) = takes else {
                return Ok(());
            };
            let mut reads = Vec::new();
            let mut fields = Vec::with_capacity(takes.fields.len());
            for (i, ty) in (0..).zip(&takes.fields) {
                if let Some((_, set)) = sets.iter().find(|(at, _)| *at == i) {
                    fields.push(*set);
                    continue;
                }
                let kept = local(locals, *ty)?;
                fields.push(kept.id);
                let rhs = Atom::prim(PrimOp::Field(i), vec![*base]);
                reads.push(Frame::Let { bind: kept, rhs });
            }
            let variant = takes.variant;
            *rhs = Atom::Ctor { variant, fields };
            let rest = std::mem::replace(e, CoreExpr::NoArm);
            *e = Frame::wrap_all(reads, rest);
            Ok(())
        })?;
        Ok(!handed.is_empty())
    }
}

/// Where the fields that a call hands over are.
enum Fields {
    There(Vec<LocalId>),
    /// In this record.
    Of(LocalId),
}

impl Frame {
    /// The local that it binds, when it is one line.
    fn bound(&self) -> Option<LocalId> {
        match self {
            Frame::Let { bind, .. } => Some(bind.id),
            Frame::LetParts { .. } | Frame::SetGlobal { .. } | Frame::Join { .. } => None,
        }
    }
}

impl Taken {
    /// What is behind the node `e`, when that does no more than read a field of the record, which then has another
    /// name, or ask which constructor the record is.
    fn read(&self, e: &mut CoreExpr, names: &mut BTreeMap<LocalId, LocalId>) -> Option<CoreExpr> {
        let behind = match e {
            CoreExpr::Let { bind, rhs, body } => {
                let (i, _) = read_of(rhs).filter(|(_, of)| *of == self.record)?;
                names.insert(bind.id, *self.fields.get(usize::from(i))?);
                &mut **body
            }
            CoreExpr::Switch {
                scrut,
                cases,
                default,
            } if *scrut == self.record => {
                let case = cases.arms_mut().into_iter().next();
                case.or(default.as_deref_mut())?
            }
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
            CoreExpr::LetParts { .. }
            | CoreExpr::SetGlobal { .. }
            | CoreExpr::Join { .. }
            | CoreExpr::Switch { .. }
            | CoreExpr::NoArm
            | CoreExpr::If { .. }
            | CoreExpr::Probe { .. }
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. } => return None,
        };
        Some(std::mem::replace(behind, CoreExpr::NoArm))
    }

    /// Have the fields in the place of the record in `of`, which is a `variant` of type `ty`.
    fn take(&self, variant: VariantRef, ty: RTy, of: &mut Lowered) -> Result<(), LinkError> {
        let mut names: BTreeMap<LocalId, LocalId> = BTreeMap::new();
        let locals = &mut of.locals;
        nodes::try_each(&mut of.core.body, &mut |e| {
            while let Some(rest) = self.read(e, &mut names) {
                *e = rest;
            }
            match e {
                CoreExpr::Let { rhs, .. } => {
                    if let Atom::Update { base, sets, .. } = &*rhs
                        && *base == self.record
                    {
                        let each = (0..).zip(&self.fields).map(|(i, field)| {
                            let set = sets.iter().find(|(at, _)| *at == i);
                            set.map_or(*field, |(_, set)| *set)
                        });
                        let fields = each.collect();
                        *rhs = Atom::Ctor { variant, fields };
                    }
                }
                CoreExpr::Ret(x) if *x == self.record => {
                    let bind = local(locals, ty)?;
                    let fields = self.fields.clone();
                    let rhs = Atom::Ctor { variant, fields };
                    *e = Frame::Let { bind, rhs }.wrap(CoreExpr::Ret(bind.id));
                }
                CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
                CoreExpr::LetParts { .. }
                | CoreExpr::SetGlobal { .. }
                | CoreExpr::Join { .. }
                | CoreExpr::Switch { .. }
                | CoreExpr::NoArm
                | CoreExpr::If { .. }
                | CoreExpr::Probe { .. }
                | CoreExpr::Ret(_)
                | CoreExpr::RetParts(_)
                | CoreExpr::TailCall { .. }
                | CoreExpr::Jump { .. } => {}
            }
            Ok(())
        })?;
        nodes::each(&mut of.core.body, &mut |e| {
            nodes::rename(e, &|l| names.get(&l).copied().unwrap_or(l));
        });
        Ok(())
    }
}

/// A parameter that may be handed over as its fields.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Record {
    param: usize,
    id: LocalId,
    ty: RTy,
    variant: VariantRef,
    /// How many it has.
    fields: usize,
}

impl Types<'_> {
    /// The parameters of `f`, which is `core`, that may be handed over as their fields.
    fn params(&self, f: FuncIdx, core: &CoreFn) -> Result<Vec<Record>, LinkError> {
        let mut all = Vec::new();
        for (param, p) in core.params.iter().enumerate() {
            let only = self.shapes.only(self.pool, p.ty);
            let Some(variant) = only.map_err(InternalLinkError::from)? else {
                continue;
            };
            let shape = self.shapes.of(variant.type_id);
            let fields = shape.and_then(|shape| shape.fields(variant.variant_idx));
            let args = |fields: usize| core.params.len().saturating_add(fields).saturating_sub(1);
            let fits = |fields: &usize| (2..=FIELDS).contains(fields) && args(*fields) <= ARGS;
            let Some(fields) = fields.filter(fits) else {
                continue;
            };
            all.push(Record {
                param,
                id: p.id,
                ty: p.ty,
                variant,
                fields,
            });
        }
        // A worker runs as no closure.
        let closure = |e: &CoreExpr| {
            let CoreExpr::Let { rhs, .. } = e else {
                return false;
            };
            matches!(rhs, Atom::Load(Load::Capture(_) | Load::SelfClosure))
        };
        if all.is_empty() || !matches!(few(&core.body, NODES, closure), Some((_, false))) {
            return Ok(Vec::new());
        }
        all.retain(|record| is_taken_apart(f, core, record));
        Ok(all)
    }
}

/// Whether `core`, which is `this`, does no more with its parameter `record` than read its fields, update it, hand
/// it to itself there and give it back, and does one of the first two. It may also ask which constructor it is,
/// as there is but one.
fn is_taken_apart(this: FuncIdx, core: &CoreFn, record: &Record) -> bool {
    let Record { param, id, .. } = *record;
    let (mut apart, mut whole) = (false, false);
    nodes::each_ref(&core.body, &mut |e| {
        if base_of(e) == Some(id) {
            apart = true;
            return;
        }
        let mut reads = 0usize;
        nodes::reads(e, &mut |l| {
            reads = reads.saturating_add(usize::from(l == id));
        });
        let goes = match called(this, e) {
            Some((f, args)) => f == this && args.get(param) == Some(&id),
            None => matches!(e, CoreExpr::Ret(_) | CoreExpr::Switch { .. }),
        };
        whole |= reads > usize::from(goes);
    });
    apart && !whole
}

/// The parameters that functions are to be handed as their fields by `hands`.
fn asked_for(hands: Vec<Hand>, cycles: &Cycles, fns: &Funcs<'_>) -> BTreeMap<FuncIdx, By> {
    let core_of = |f: FuncIdx| fns.get(&f).map(|of| &of.body.core);
    let is_short = |f| core_of(f).is_some_and(|f| few(&f.body, OUTSIDE, |_| false).is_some());
    let mut all: BTreeMap<FuncIdx, By> = BTreeMap::new();
    for hand in hands {
        let Hand { by, to, record, .. } = hand;
        let caller = cycles.caller(by, to);
        let goes = hand.how.goes(caller, cycles.back(to, record.ty));
        if goes && (caller == Caller::Within || is_short(by)) {
            let callers = all.entry(to).or_default().entry(record).or_default();
            callers.insert(by, caller);
        }
    }
    for (f, by) in &mut all {
        by.retain(|_, by| by.values().any(|caller| *caller == Caller::Within));
        let Some(core) = core_of(*f).filter(|_| !by.is_empty()) else {
            continue;
        };
        let held = held(core, |_| true);
        let is_light = |held: &Held| !cycles.may_come_back(*f, held.by) || held.is_light(core);
        let light = held.values().all(is_light);
        let holds = |record: &Record| held.values().any(|held| held.over.contains(&record.id));
        by.retain(|record, _| light && !holds(record));
    }
    all
}

/// A call that may hand over a record as its fields.
struct Hand {
    by: FuncIdx,
    to: FuncIdx,
    record: Record,
    how: How,
}

/// The calls that make one of the parameters `can` just to hand it over, in the module of the function that
/// takes it. A module can be replaced while a program runs without those that use it.
fn hands(can: &BTreeMap<FuncIdx, Vec<Record>>, fns: &Funcs<'_>) -> Vec<Hand> {
    let mut all = Vec::new();
    for (by, Func { module, body }) in fns {
        let by = *by;
        let Some(made) = Made::of(by, &body.core, None, |f| can.contains_key(&f)) else {
            continue;
        };
        nodes::each_ref(&body.core.body, &mut |e| {
            let Some((to, args)) = called(by, e) else {
                return;
            };
            if fns.get(&to).map(|of| of.module) != Some(module) {
                return;
            }
            all.extend(can.get(&to).into_iter().flatten().filter_map(|record| {
                let how = made.handed(e, *args.get(record.param)?, record.variant)?;
                let record = *record;
                Some(Hand {
                    by,
                    to,
                    record,
                    how,
                })
            }));
        });
    }
    all
}

/// The functions that make each parameter of a function.
type By = BTreeMap<Record, BTreeMap<FuncIdx, Caller>>;

/// What a body makes to hand it over.
#[derive(Default)]
struct Made {
    /// The constructor that each is, and how it is made.
    is: BTreeMap<LocalId, (VariantRef, Anew)>,
    /// Those of them that come out of a join, with what is made for that.
    joined: BTreeMap<LocalId, Vec<LocalId>>,
    /// The calls that hold no more than the parameters, by what they bind.
    light: BTreeSet<LocalId>,
}

impl Made {
    /// What `core`, which is code of `this`, makes, when it is short and calls one that `is_one`. In a worker
    /// its parameter `taken` is not there to be updated.
    fn of(
        this: FuncIdx,
        core: &CoreFn,
        taken: Option<LocalId>,
        is_one: impl Fn(FuncIdx) -> bool,
    ) -> Option<Made> {
        let calls_one = |e: &CoreExpr| called(this, e).is_some_and(|(f, _)| is_one(f));
        few(&core.body, NODES, calls_one).filter(|(_, calls)| *calls)?;
        // How often each is read for something else than a field of it or to be updated.
        let mut whole: BTreeMap<LocalId, usize> = BTreeMap::new();
        let mut jumps: Vec<(JoinId, &[LocalId])> = Vec::new();
        let mut joins: BTreeMap<JoinId, (&[CoreBind], &CoreExpr)> = BTreeMap::new();
        let mut lines: Vec<(LocalId, VariantRef, Anew, &CoreExpr)> = Vec::new();
        let mut anew: BTreeSet<LocalId> = taken.into_iter().collect();
        // What is handed to one of those functions, or comes to be, and what they give back.
        let mut handed: BTreeSet<LocalId> = BTreeSet::new();
        let mut given: BTreeSet<LocalId> = BTreeSet::new();
        nodes::each_ref(&core.body, &mut |e| {
            if let Some((_, args)) = called(this, e).filter(|(f, _)| is_one(*f)) {
                handed.extend(args);
                nodes::binds(e, &mut |bind| {
                    given.insert(bind.id);
                });
            }
            let base = base_of(e);
            nodes::reads(e, &mut |l| {
                if base != Some(l) {
                    let n = whole.entry(l).or_default();
                    *n = n.saturating_add(1);
                }
            });
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    let (variant, made) = match rhs {
                        Atom::Ctor { variant, .. } => (variant, Anew::Yes),
                        Atom::Update { variant, base, .. } if anew.contains(base) => {
                            (variant, Anew::Yes)
                        }
                        Atom::Update { variant, .. } => (variant, Anew::Update),
                        Atom::Local(_)
                        | Atom::Const(_)
                        | Atom::Nil
                        | Atom::Bool(_)
                        | Atom::Load(_)
                        | Atom::Closure { .. }
                        | Atom::Call { .. }
                        | Atom::PrimOp { .. }
                        | Atom::Intrinsic { .. } => return,
                    };
                    if made == Anew::Yes {
                        anew.insert(bind.id);
                    }
                    lines.push((bind.id, *variant, made, body));
                }
                CoreExpr::Join {
                    id, params, cont, ..
                } => {
                    joins.insert(*id, (params, cont));
                }
                CoreExpr::Jump { to, args } => jumps.push((*to, args)),
                CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
                CoreExpr::LetParts { .. }
                | CoreExpr::SetGlobal { .. }
                | CoreExpr::Switch { .. }
                | CoreExpr::NoArm
                | CoreExpr::If { .. }
                | CoreExpr::Probe { .. }
                | CoreExpr::Ret(_)
                | CoreExpr::RetParts(_)
                | CoreExpr::TailCall { .. } => {}
            }
        });
        let is_whole_once = |l: &LocalId| whole.get(l) == Some(&1);
        given.retain(is_whole_once);
        // It is read whole once, and over no call.
        let once =
            |l: LocalId, behind: &CoreExpr| is_whole_once(&l) && !is_read_behind_a_call(behind, l);
        // What comes out of one join may go to another. The jumps to the one are in its body, and so in front of
        // what is behind it.
        for (to, args) in jumps.iter().rev() {
            let params = joins.get(to).map(|(params, _)| *params);
            let each = params.into_iter().flatten().zip(*args);
            let each = each.filter(|(param, _)| handed.contains(&param.id));
            let args: Vec<LocalId> = each.map(|(_, arg)| *arg).collect();
            handed.extend(args);
        }
        let mut made = Made::default();
        let lines = lines.into_iter();
        let lines = lines.filter(|(l, _, _, body)| handed.contains(l) && once(*l, body));
        made.is
            .extend(lines.map(|(l, variant, anew, _)| (l, (variant, anew))));
        if made.is.is_empty() {
            return Some(made);
        }
        for (to, _) in &jumps {
            let Some((params, cont)) = joins.get(to) else {
                continue;
            };
            for (at, param) in params.iter().enumerate() {
                let ways = jumps.iter().filter(|(way, _)| way == to);
                let ways: Vec<LocalId> =
                    ways.filter_map(|(_, args)| args.get(at).copied()).collect();
                if let Some(is) = made.comes_out(&ways, &given)
                    && once(param.id, cont)
                {
                    made.is.insert(param.id, is);
                    let ways = ways.into_iter().filter(|way| !given.contains(way));
                    made.joined.insert(param.id, ways.collect());
                }
            }
        }
        let hands = |e: &CoreExpr| {
            let called = called(this, e).filter(|(f, _)| is_one(*f));
            called.is_some_and(|(_, args)| args.iter().any(|l| made.is.contains_key(l)))
        };
        let held = held(core, hands).into_iter();
        let light = held.filter(|(_, held)| held.is_light(core));
        made.light.extend(light.map(|(call, _)| call));
        Some(made)
    }

    /// What comes out of a join that these are handed to, when each of them is one of these or is `given`.
    fn comes_out(&self, ways: &[LocalId], given: &BTreeSet<LocalId>) -> Option<(VariantRef, Anew)> {
        let mut out = None;
        for way in ways {
            match (self.is.get(way), out) {
                (Some((variant, Anew::Update)), _) => out = Some((*variant, Anew::Update)),
                (Some(is), None) => out = Some(*is),
                (Some((_, Anew::Yes)), Some(_)) => {}
                (None, _) if given.contains(way) => {}
                (None, _) => return None,
            }
        }
        out
    }

    /// How the call `e` comes to have `record`, when that is one of these and a `variant`.
    fn handed(&self, e: &CoreExpr, record: LocalId, variant: VariantRef) -> Option<How> {
        let (_, made) = *self.is.get(&record).filter(|(is, _)| *is == variant)?;
        let mut light = true;
        nodes::binds(e, &mut |bind| light = self.light.contains(&bind.id));
        Some(How { made, light })
    }
}

/// What a frame holds over a call that goes on.
struct Held {
    by: Callee,
    over: BTreeSet<LocalId>,
    /// Whether other ways join that of the call, and what is behind the join may return. A frame may hold
    /// an Int until it is over that one of those has no use for, and so it does on this way.
    returns: bool,
}

impl Held {
    /// Whether that is no more than the parameters of `core`.
    fn is_light(&self, core: &CoreFn) -> bool {
        let is_param = |l: &LocalId| core.params.iter().any(|p| p.id == *l);
        !self.returns && self.over.iter().all(is_param)
    }
}

/// A join that an expression is in the body of.
struct Around<'e> {
    params: &'e [CoreBind],
    cont: &'e CoreExpr,
    /// The one around that, by its place in the list of them.
    outer: Option<usize>,
}

/// What a frame of `core` holds over each call that goes on and `is_one`, by what the call binds.
fn held(core: &CoreFn, is_one: impl Fn(&CoreExpr) -> bool) -> BTreeMap<LocalId, Held> {
    let mut held = BTreeMap::new();
    let mut joins: Vec<Around<'_>> = Vec::new();
    let mut work = vec![(&core.body, None)];
    while let Some((e, around)) = work.pop() {
        match e {
            CoreExpr::Let { bind, rhs, body } => {
                if let Atom::Call { callee, .. } = rhs
                    && is_one(e)
                {
                    let mut over = tail_args::reads(body);
                    over.remove(&bind.id);
                    let mut returns = false;
                    let mut next = around;
                    while let Some(join) = next.and_then(|i: usize| joins.get(i)) {
                        let mut read = tail_args::reads(join.cont);
                        read.retain(|l| join.params.iter().all(|p| p.id != *l));
                        over.extend(read);
                        nodes::each_ref(join.cont, &mut |e| {
                            returns |= matches!(e, CoreExpr::Ret(_));
                        });
                        next = join.outer;
                    }
                    let by = *callee;
                    held.insert(bind.id, Held { by, over, returns });
                }
                work.push((body, around));
            }
            CoreExpr::Join {
                params, cont, body, ..
            } => {
                let inner = joins.len();
                joins.push(Around {
                    params,
                    cont,
                    outer: around,
                });
                work.push((cont, around));
                work.push((body, Some(inner)));
            }
            CoreExpr::LetParts { body, .. } | CoreExpr::SetGlobal { body, .. } => {
                work.push((body, around));
            }
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
            CoreExpr::Switch { cases, default, .. } => {
                let all = cases.arms().into_iter().chain(default.as_deref());
                work.extend(all.map(|arm| (arm, around)));
            }
            CoreExpr::If {
                then: a, els: b, ..
            }
            | CoreExpr::Probe {
                hit: a, miss: b, ..
            } => work.extend([(&**a, around), (&**b, around)]),
            CoreExpr::NoArm
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. } => {}
        }
    }
    held
}

/// The functions that come to call each other.
struct Cycles {
    graph: CallGraph,
    /// The types that the calls of a cycle in it which go on are given back, and what those are types of.
    back: BTreeSet<(FuncIdx, RTy)>,
    /// The cycles in which a function makes a closure of another. Who calls that is not known.
    made: BTreeSet<FuncIdx>,
}

impl Cycles {
    fn of(pool: &ResolvedPool, fns: &Funcs<'_>) -> Result<Cycles, LinkError> {
        let all = fns.keys().last().map_or(0, |f| f.index().saturating_add(1));
        let mut outlines: Vec<Outline> = (0..all).map(|_| Outline::default()).collect();
        let mut closures = Vec::new();
        for (this, Func { body, .. }) in fns {
            let Some(outline) = outlines.get_mut(this.index()) else {
                continue;
            };
            nodes::each_ref(&body.core.body, &mut |e| {
                let mut names = called(*this, e).map(|(f, _)| f);
                if let CoreExpr::Let { rhs, .. } = e
                    && let Atom::Closure { func_idx, .. } = rhs
                {
                    names = Some(*func_idx);
                    closures.push((*this, *func_idx));
                }
                let names = names.map(|f| (f, Naming::default()));
                outline.names.extend(names);
            });
        }
        let all = fns.keys().map(|f| (*f, Naming::default()));
        let start = Outline {
            names: all.collect(),
            ..Outline::default()
        };
        let graph = CallGraph::new(&outlines, &[start], None);
        let mut cycles = Cycles {
            graph,
            back: BTreeSet::new(),
            made: BTreeSet::new(),
        };
        closures.retain(|(by, f)| cycles.caller(*by, *f) == Caller::Within);
        let made = closures.iter().filter_map(|(by, _)| cycles.cycle(*by));
        cycles.made = made.collect();
        let mut types = Vec::new();
        for (this, Func { body, .. }) in fns {
            let Some(cycle) = cycles.cycle(*this) else {
                continue;
            };
            nodes::each_ref(&body.core.body, &mut |e| {
                if let Some((to, _)) = called(*this, e)
                    && cycles.caller(*this, to) == Caller::Within
                {
                    nodes::binds(e, &mut |bind| types.push((cycle, bind.ty)));
                }
            });
        }
        while let Some((cycle, ty)) = types.pop() {
            if cycles.back.insert((cycle, ty)) {
                let parts = pool.parts(ty).map_err(InternalLinkError::from)?;
                types.extend(parts.into_iter().flatten().map(|part| (cycle, *part)));
            }
        }
        Ok(cycles)
    }

    fn cycle(&self, f: FuncIdx) -> Option<FuncIdx> {
        self.graph.place(f).cycle
    }

    fn caller(&self, by: FuncIdx, to: FuncIdx) -> Caller {
        let cycle = self.cycle(by);
        match cycle.is_some() && cycle == self.cycle(to) {
            true => Caller::Within,
            false => Caller::Outside,
        }
    }

    /// Whether a call of `callee` in `f` may come to call `f` again before it is done.
    fn may_come_back(&self, f: FuncIdx, callee: Callee) -> bool {
        let by_value = || {
            self.cycle(f)
                .is_some_and(|cycle| self.made.contains(&cycle))
        };
        match callee {
            Callee::Self_ | Callee::Local(_) => true,
            Callee::Known(to) => self.caller(f, to) == Caller::Within || by_value(),
        }
    }

    /// Whether a call in the cycle of `f` may be given back a `ty`.
    fn back(&self, f: FuncIdx, ty: RTy) -> Back {
        let cycle = self.cycle(f);
        match cycle.is_some_and(|cycle| self.back.contains(&(cycle, ty))) {
            true => Back::Comes,
            false => Back::Never,
        }
    }
}

/// The type of each field of `records`, as far as the bodies of `fns` say. A type that is quiet has no
/// variable in it, so it is the same in each.
fn field_types(fns: &Funcs<'_>, records: &BTreeSet<RTy>) -> BTreeMap<(RTy, u16), RTy> {
    let mut types = BTreeMap::new();
    for Func { body, .. } in fns.values() {
        nodes::each_ref(&body.core.body, &mut |e| {
            let CoreExpr::Let { bind, rhs, .. } = e else {
                return;
            };
            if let Some((i, record)) = read_of(rhs)
                && let Some(ty) = body.locals.get(record)
                && records.contains(ty)
            {
                types.insert((*ty, i), bind.ty);
            }
            if let Atom::Ctor { fields, .. } = rhs
                && records.contains(&bind.ty)
            {
                for (i, field) in (0..).zip(fields) {
                    let of = body.locals.get(*field);
                    types.extend(of.map(|of| ((bind.ty, i), *of)));
                }
            }
        });
    }
    types
}

/// The function that the node `e` of `this` calls by name, and with what.
fn called(this: FuncIdx, e: &CoreExpr) -> Option<(FuncIdx, &[LocalId])> {
    let (CoreExpr::Let {
        rhs: Atom::Call { callee, args },
        ..
    }
    | CoreExpr::TailCall { callee, args }) = e
    else {
        return None;
    };
    let f = match callee {
        Callee::Known(f) => *f,
        Callee::Self_ => this,
        Callee::Local(_) => return None,
    };
    Some((f, args))
}

/// The call that the node `e` is, to change.
fn call_mut(e: &mut CoreExpr) -> Option<(&mut Callee, &mut Vec<LocalId>)> {
    let (CoreExpr::Let {
        rhs: Atom::Call { callee, args },
        ..
    }
    | CoreExpr::TailCall { callee, args }) = e
    else {
        return None;
    };
    Some((callee, args))
}

/// The field that `rhs` reads and what it is of, when that is what it does.
fn read_of(rhs: &Atom) -> Option<(u16, LocalId)> {
    let Atom::PrimOp {
        op: PrimOp::Field(i),
        args,
    } = rhs
    else {
        return None;
    };
    Some((*i, *args.first()?))
}

/// What the node `e` reads a field of, or updates and does not put in itself.
fn base_of(e: &CoreExpr) -> Option<LocalId> {
    let CoreExpr::Let { rhs, .. } = e else {
        return None;
    };
    match rhs {
        Atom::Update { base, sets, .. } if sets.iter().all(|(_, l)| l != base) => Some(*base),
        rhs => read_of(rhs).map(|(_, of)| of),
    }
}

fn local(locals: &mut TiVec<LocalId, RTy>, ty: RTy) -> Result<CoreBind, LinkError> {
    let id = locals.push(ty);
    let id = id.map_err(|_| LinkError::TooMany(Table::Locals))?;
    Ok(CoreBind::new(id, ty))
}

#[cfg(test)]
mod tests;
