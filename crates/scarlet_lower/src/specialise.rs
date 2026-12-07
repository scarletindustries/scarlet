//! Clones: functions that call themselves, copied for the lambdas that they are handed.
//!
//! A parameter is left out of the clone where the function only calls it, and passes it on
//! as it is when it calls itself. The clone takes what the lambda captured in its place and
//! makes the lambda where it starts. The simplifier then puts the lambda where it is called,
//! and nothing makes it any more. [`crate::inline`] says when a clone is made.

use std::collections::{BTreeMap, BTreeSet};

use scarlet_ir::core_ir::{CaptureIdx, FuncIdx, JoinId, Load, LocalId, MAX_PARAMS};
use scarlet_ir::rty::{ForeignRTy, RTy, ResolvedPool};
use scarlet_ir::tivec::TiVec;
use scarlet_types::name::ModuleKey;

use crate::lower::Lowered;
use crate::nodes::is_self;
use crate::program::{InternalLinkError, LinkError, Table};
use crate::{Atom, Callee, CoreBind, CoreExpr, CoreFn};

/// How deep the lambdas may be that a clone is made for: one, what it captured, what that did,
/// and so on.
pub(crate) const DEPTH: usize = 6;

/// The same where something can be seen to end that they captured or are called with. That ends at
/// its last read where a lambda is put, and not with a frame or a closure.
pub(crate) const DEPTH_SEEN: usize = 3;

/// How many lambdas it may be for. One that several captured counts for each.
pub(crate) const LAMBDAS: usize = 64;

/// The most lines of a function that is cloned.
const LINES: u32 = 1000;

/// How many values more a function may pass to itself for each call of a lambda that a clone
/// has in it. A call of a value costs what passing and giving up two or three values does,
/// and what it costs beside that depends on the lambda.
const CALL: i64 = 2;

type R<T> = Result<T, LinkError>;

/// What is known of a lambda: its function, and what is known of each of its captures that
/// is a lambda.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct Shape {
    pub func: FuncIdx,
    pub captures: Vec<Option<Shape>>,
}

/// Which clone of a function one is.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct Key {
    /// The module that it is a part of.
    pub module: ModuleKey,
    pub of: FuncIdx,
    /// The parameters that are left out, in order, and what each is.
    pub with: Vec<(usize, Shape)>,
}

/// Where what a clone takes came from: a parameter of the function it is a clone of, or a
/// capture of the lambda that this is, or a capture of that one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Origin {
    pub param: usize,
    pub path: Vec<usize>,
}

impl Shape {
    pub(crate) fn depth(&self) -> usize {
        let inner = self.captures.iter().flatten().map(Shape::depth).max();
        inner.unwrap_or(0).saturating_add(1)
    }

    /// The functions in it, its own first.
    pub(crate) fn funcs(&self) -> Vec<FuncIdx> {
        let inner = self.captures.iter().flatten().flat_map(Shape::funcs);
        std::iter::once(self.func).chain(inner).collect()
    }

    /// The same, with nothing known of what is deeper in it than `depth`. It is one deep itself.
    pub(crate) fn cut(&self, depth: usize) -> Shape {
        let inner = depth.saturating_sub(1);
        let captures = self.captures.iter().map(|of| match inner {
            0 => None,
            _ => of.as_ref().map(|of| of.cut(inner)),
        });
        Shape {
            func: self.func,
            captures: captures.collect(),
        }
    }

    /// How many values a clone takes for it.
    fn takes(&self) -> usize {
        let of = |inner: &Option<Shape>| inner.as_ref().map_or(1, Shape::takes);
        self.captures.iter().map(of).fold(0, usize::saturating_add)
    }

    /// Note that the capture at `path` is `shape`.
    fn put(&mut self, path: &[usize], shape: Shape) {
        match path {
            [] => *self = shape,
            [i, rest @ ..] => match (self.captures.get_mut(*i), rest) {
                (Some(Some(inner)), _) => inner.put(rest, shape),
                (Some(slot @ None), []) => *slot = Some(shape),
                (Some(None), [_, ..]) | (None, _) => {}
            },
        }
    }
}

/// Add to `with` that what the clone takes from `origin` is `shape`.
pub(crate) fn note(with: &mut Vec<(usize, Shape)>, origin: &Origin, shape: Shape) {
    match with.iter_mut().find(|(i, _)| *i == origin.param) {
        Some((_, of)) => of.put(&origin.path, shape),
        None => {
            let at = with.partition_point(|(i, _)| *i < origin.param);
            with.insert(at, (origin.param, shape));
        }
    }
}

/// How a function that calls itself uses each of its parameters.
#[derive(Clone)]
pub(crate) struct Turns {
    /// How it calls each, where it does nothing else with it but to pass it on in its place.
    pub params: Vec<Option<Calls>>,
    /// Whether it goes on behind a call of itself.
    pub deep: bool,
}

/// How a function calls a parameter.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Calls {
    pub times: u32,
    /// Whether it goes on behind one of the calls.
    pub goes_on: bool,
}

impl Turns {
    /// Of `this`, when it calls itself and a parameter that it passes on.
    pub(crate) fn of(f: &CoreFn, this: FuncIdx) -> Option<Turns> {
        let places = f.params.iter().zip(0..).map(|(p, i)| (p.id, i)).collect();
        let mut uses = Uses {
            this,
            places,
            params: vec![Some(Calls::default()); f.params.len()],
            turns: false,
            deep: false,
            itself: false,
        };
        let mut lines = 0u32;
        let mut work = vec![&f.body];
        while let Some(e) = work.pop() {
            lines = lines.saturating_add(1);
            match e {
                CoreExpr::Let { rhs, body, .. } => {
                    uses.line(rhs);
                    work.push(body);
                }
                CoreExpr::LetParts {
                    callee, args, body, ..
                } => {
                    uses.call(*callee, args, true);
                    work.push(body);
                }
                CoreExpr::SetGlobal { value, body, .. } => {
                    uses.other(*value);
                    work.push(body);
                }
                CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
                CoreExpr::Join { cont, body, .. } => work.extend([&**cont, &**body]),
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default,
                } => {
                    uses.other(*scrut);
                    work.extend(cases.arms());
                    work.extend(default.as_deref());
                }
                CoreExpr::If { cond, then, els } => {
                    uses.other(*cond);
                    work.extend([&**then, &**els]);
                }
                CoreExpr::Probe {
                    args, hit, miss, ..
                } => {
                    args.iter().for_each(|l| uses.other(*l));
                    work.extend([&**hit, &**miss]);
                }
                CoreExpr::Ret(value) => uses.other(*value),
                CoreExpr::RetParts(values) => values.iter().for_each(|l| uses.other(*l)),
                CoreExpr::TailCall { callee, args } => uses.call(*callee, args, false),
                CoreExpr::Jump { args, .. } => args.iter().for_each(|l| uses.other(*l)),
                CoreExpr::NoArm => {}
            }
        }
        let called = |calls: &Option<Calls>| calls.is_some_and(|calls| calls.times > 0);
        let mut params = uses.params;
        params.iter_mut().for_each(|p| *p = p.filter(|_| called(p)));
        let some = params.iter().any(Option::is_some);
        let fits = uses.turns && !uses.itself && lines <= LINES;
        let deep = uses.deep;
        (some && fits).then_some(Turns { params, deep })
    }
}

struct Uses {
    this: FuncIdx,
    places: BTreeMap<LocalId, usize>,
    params: Vec<Option<Calls>>,
    turns: bool,
    deep: bool,
    /// Whether it is a value in itself, or reads what its closure holds.
    itself: bool,
}

impl Uses {
    fn other(&mut self, l: LocalId) {
        let place = self.places.get(&l).and_then(|i| self.params.get_mut(*i));
        if let Some(param) = place {
            *param = None;
        }
    }

    fn line(&mut self, rhs: &Atom) {
        match rhs {
            Atom::Call { callee, args } => self.call(*callee, args, true),
            Atom::Load(Load::SelfClosure | Load::Capture(_)) => self.itself = true,
            Atom::Closure { func_idx, captures } => {
                self.itself |= *func_idx == self.this;
                captures.iter().for_each(|l| self.other(*l));
            }
            Atom::Local(_)
            | Atom::Const(_)
            | Atom::Nil
            | Atom::Bool(_)
            | Atom::Load(Load::Global(_))
            | Atom::Ctor { .. }
            | Atom::Update { .. }
            | Atom::PrimOp { .. }
            | Atom::Intrinsic { .. } => rhs.for_each_operand(|l| self.other(l)),
        }
    }

    fn call(&mut self, callee: Callee, args: &[LocalId], goes_on: bool) {
        if !is_self(callee, self.this) {
            args.iter().for_each(|l| self.other(*l));
            let of = callee.local().and_then(|l| self.places.get(&l));
            if let Some(Some(calls)) = of.and_then(|i| self.params.get_mut(*i)) {
                calls.times = calls.times.saturating_add(1);
                calls.goes_on |= goes_on;
            }
            return;
        }
        self.turns = true;
        self.deep |= goes_on;
        for (i, param) in self.params.iter_mut().enumerate() {
            // It has to be passed in its place, and in no other.
            let own = args.get(i).and_then(|l| self.places.get(l)) == Some(&i);
            let others = args.iter().enumerate().filter(|(j, _)| *j != i);
            let mut others = others.filter_map(|(_, l)| self.places.get(l));
            if !own || others.any(|of| *of == i) {
                *param = None;
            }
        }
    }
}

/// Whether a clone of `of`, which goes on behind a call of itself, is worth what it takes in
/// the place of the lambdas in `with`. Each call of itself passes all of that and gives it
/// up, where it passed the lambdas. So where that is more, each way through the function has
/// to call the lambdas often enough for what it calls itself.
pub(crate) fn pays(of: &Of<'_>, this: FuncIdx, with: &[(usize, Shape)]) -> bool {
    let takes = with.iter().map(|(_, shape)| shape.takes());
    let takes = takes.fold(0, usize::saturating_add);
    let more = takes.saturating_sub(with.len());
    if more == 0 {
        return true;
    }
    let more = i64::try_from(more).unwrap_or(i64::MAX);
    let core = &of.body.core;
    let left_out = with.iter().filter_map(|(i, _)| core.params.get(*i));
    let left_out: BTreeSet<LocalId> = left_out.map(|p| p.id).collect();
    let is_lambda = |callee: Callee| callee.local().is_some_and(|l| left_out.contains(&l));
    // What is left on the worst way to where the continuation of each join starts.
    let mut entered: BTreeMap<JoinId, i64> = BTreeMap::new();
    let mut work = vec![Way::Through(&core.body, 0)];
    while let Some(way) = work.pop() {
        let (e, left) = match way {
            Way::Through(e, left) => (e, left),
            // All of the body of the join has been gone over.
            Way::Behind(id, cont) => match entered.remove(&id) {
                Some(left) => (cont, left),
                None => continue,
            },
        };
        let left = match e {
            CoreExpr::Let { rhs, body, .. } => {
                let left = match rhs {
                    Atom::Call { callee, .. } if is_self(*callee, this) => {
                        left.saturating_sub(more)
                    }
                    Atom::Call { callee, .. } if is_lambda(*callee) => left.saturating_add(CALL),
                    Atom::Call { .. }
                    | Atom::Load(_)
                    | Atom::Closure { .. }
                    | Atom::Local(_)
                    | Atom::Const(_)
                    | Atom::Nil
                    | Atom::Bool(_)
                    | Atom::Ctor { .. }
                    | Atom::Update { .. }
                    | Atom::PrimOp { .. }
                    | Atom::Intrinsic { .. } => left,
                };
                work.push(Way::Through(body, left));
                continue;
            }
            CoreExpr::LetParts { callee, body, .. } => {
                let left = match is_self(*callee, this) {
                    true => left.saturating_sub(more),
                    false => left,
                };
                work.push(Way::Through(body, left));
                continue;
            }
            CoreExpr::SetGlobal { body, .. } => {
                work.push(Way::Through(body, left));
                continue;
            }
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
            CoreExpr::Join { id, cont, body, .. } => {
                work.extend([Way::Behind(*id, cont), Way::Through(body, left)]);
                continue;
            }
            CoreExpr::Switch { cases, default, .. } => {
                let arms = cases.arms().into_iter().chain(default.as_deref());
                work.extend(arms.map(|arm| Way::Through(arm, left)));
                continue;
            }
            CoreExpr::If {
                then: a, els: b, ..
            }
            | CoreExpr::Probe {
                hit: a, miss: b, ..
            } => {
                work.extend([Way::Through(a, left), Way::Through(b, left)]);
                continue;
            }
            CoreExpr::Jump { to, .. } => {
                let worst = entered.entry(*to).or_insert(left);
                *worst = left.min(*worst);
                continue;
            }
            CoreExpr::TailCall { callee, .. } if is_lambda(*callee) => left.saturating_add(CALL),
            CoreExpr::TailCall { .. } | CoreExpr::Ret(_) | CoreExpr::RetParts(_) => left,
            CoreExpr::NoArm => continue,
        };
        if left < 0 {
            return false;
        }
    }
    true
}

/// A part of a function that is to be gone over.
enum Way<'e> {
    /// It, and what is left of what the calls of lambdas on the way to it saved.
    Through(&'e CoreExpr, i64),
    /// The continuation of a join, when there is a way to it.
    Behind(JoinId, &'e CoreExpr),
}

/// What a clone has to know of a lambda.
pub(crate) struct Lambda<'l> {
    pub core: &'l CoreFn,
    /// The type of each capture that it reads.
    pub captures: &'l [(CaptureIdx, RTy)],
}

impl Lambda<'_> {
    fn capture(&self, i: usize) -> Option<RTy> {
        let is = |of: CaptureIdx| usize::try_from(of.0).is_ok_and(|of| of == i);
        let mut all = self.captures.iter();
        all.find(|(of, _)| is(*of)).map(|(_, ty)| *ty)
    }
}

/// What a clone is before it is simplified.
#[derive(Clone)]
pub(crate) struct Body {
    pub body: Lowered,
    /// Where each thing that it takes came from.
    pub takes: Vec<Origin>,
    /// The lambdas that it makes where it starts.
    pub makes: Vec<LocalId>,
}

/// What a clone is made of.
pub(crate) struct Of<'f> {
    pub body: &'f Lowered,
    pub turns: &'f Turns,
}

/// The clone of `of` that `key` says. There is none where it would take too much, or where
/// nothing says what it would take.
pub(crate) fn body<'l>(
    pool: &ResolvedPool,
    of: Of<'_>,
    key: &Key,
    lambda: &dyn Fn(FuncIdx) -> Option<Lambda<'l>>,
) -> R<Option<Body>> {
    let body = of.body;
    let (this, with) = (key.of, key.with.as_slice());
    let mut cloning = Cloning {
        pool,
        lambda,
        body: body.clone(),
        takes: Vec::new(),
        makes: Vec::new(),
        lines: Vec::new(),
    };
    let mut vars = BTreeMap::new();
    for (i, shape) in with {
        if let Some(param) = body.core.params.get(*i) {
            let found = cloning.types(param.ty, shape)?;
            for (var, ty) in found {
                let better = match vars.get(&var) {
                    Some(had) => cloning.var(*had)?.is_some(),
                    None => true,
                };
                if better {
                    vars.insert(var, ty);
                }
            }
        }
    }
    cloning.retype(&vars)?;
    // What takes the place of each parameter that is left out.
    let mut places: BTreeMap<usize, Vec<LocalId>> = BTreeMap::new();
    let mut params = Vec::new();
    for (i, param) in std::mem::take(&mut cloning.body.core.params)
        .into_iter()
        .enumerate()
    {
        let origin = Origin {
            param: i,
            path: Vec::new(),
        };
        let Some((_, shape)) = with.iter().find(|(of, _)| *of == i) else {
            params.push(param);
            cloning.takes.push(origin);
            continue;
        };
        let mut taken = Vec::new();
        let vars = cloning.inner(shape)?;
        if cloning
            .close(shape, param, &vars, &origin, &mut taken)?
            .is_none()
        {
            return Ok(None);
        }
        places.insert(i, taken.iter().map(|p| p.id).collect());
        params.extend(taken);
    }
    if params.len() > MAX_PARAMS {
        return Ok(None);
    }
    let Cloning {
        mut body,
        takes,
        makes,
        lines,
        ..
    } = cloning;
    body.core.params = params;
    turn(&mut body.core.body, this, &places);
    let core = std::mem::replace(&mut body.core.body, CoreExpr::NoArm);
    let lines = lines.into_iter().rev();
    body.core.body = lines.fold(core, |body, (bind, rhs)| CoreExpr::Let {
        bind,
        rhs,
        body: Box::new(body),
    });
    Ok(Some(Body { body, takes, makes }))
}

/// What the variables of a type are.
type Vars = BTreeMap<u32, RTy>;

struct Cloning<'c, 'l> {
    pool: &'c ResolvedPool,
    lambda: &'c dyn Fn(FuncIdx) -> Option<Lambda<'l>>,
    body: Lowered,
    takes: Vec<Origin>,
    makes: Vec<LocalId>,
    /// The lines that make the lambdas.
    lines: Vec<(CoreBind, Atom)>,
}

impl Cloning<'_, '_> {
    fn var(&self, ty: RTy) -> R<Option<u32>> {
        Ok(self.pool.var(ty).map_err(InternalLinkError::from)?)
    }

    /// What `ty` is, as far as a variable says.
    fn in_place(&self, ty: RTy, vars: &Vars) -> R<RTy> {
        let found = self.var(ty)?.and_then(|v| vars.get(&v));
        Ok(found.copied().unwrap_or(ty))
    }

    /// What the variables in `general` are where a value of that type is `shape`.
    fn types(&self, general: RTy, shape: &Shape) -> R<Vars> {
        let mut vars = Vars::new();
        let Some(lambda) = (self.lambda)(shape.func) else {
            return Ok(vars);
        };
        let pool = self.pool;
        instance(pool, general, lambda.core, &mut vars).map_err(InternalLinkError::from)?;
        // The lambda's own variables are another function's. What those are is known of
        // what it captured.
        let inner = self.inner(shape)?;
        for ty in vars.values_mut() {
            *ty = self.in_place(*ty, &inner)?;
        }
        Ok(vars)
    }

    /// What the variables of the lambda that is `shape` are, by what it captured.
    fn inner(&self, shape: &Shape) -> R<Vars> {
        let mut vars = Vars::new();
        let Some(lambda) = (self.lambda)(shape.func) else {
            return Ok(vars);
        };
        for (i, inner) in shape.captures.iter().enumerate() {
            if let (Some(inner), Some(ty)) = (inner, lambda.capture(i)) {
                vars.extend(self.types(ty, inner)?);
            }
        }
        Ok(vars)
    }

    /// Give every local the type that `vars` say it is.
    fn retype(&mut self, vars: &Vars) -> R<()> {
        if vars.is_empty() {
            return Ok(());
        }
        let mut own = TiVec::new();
        for ty in &self.body.locals {
            let is = self.in_place(*ty, vars)?;
            own.push(is)
                .map_err(|_| LinkError::TooMany(Table::Locals))?;
        }
        let (pool, core) = (self.pool, &mut self.body.core);
        let ty = |ty: &mut RTy| -> R<()> {
            if let Some(v) = pool.var(*ty).map_err(InternalLinkError::from)?
                && let Some(is) = vars.get(&v)
            {
                *ty = *is;
            }
            Ok(())
        };
        ty(&mut core.ret_ty)?;
        core.params.iter_mut().try_for_each(|p| ty(&mut p.ty))?;
        let mut work = vec![&mut core.body];
        while let Some(e) = work.pop() {
            match e {
                CoreExpr::Let { bind, .. } => ty(&mut bind.ty)?,
                CoreExpr::LetParts { binds, .. } => {
                    binds.iter_mut().try_for_each(|b| ty(&mut b.ty))?
                }
                CoreExpr::Join { params, .. } => {
                    params.iter_mut().try_for_each(|p| ty(&mut p.ty))?;
                }
                CoreExpr::Probe { binds, .. } => {
                    let mut binds = binds.iter_mut().flatten();
                    binds.try_for_each(|p| ty(&mut p.ty))?;
                }
                CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
                CoreExpr::SetGlobal { .. }
                | CoreExpr::Switch { .. }
                | CoreExpr::NoArm
                | CoreExpr::If { .. }
                | CoreExpr::Ret(_)
                | CoreExpr::RetParts(_)
                | CoreExpr::TailCall { .. }
                | CoreExpr::Jump { .. } => {}
            }
            inner(e, &mut work);
        }
        self.body.locals = own;
        Ok(())
    }

    fn fresh(&mut self, ty: RTy) -> R<CoreBind> {
        let id = self.body.locals.push(ty);
        let id = id.map_err(|_| LinkError::TooMany(Table::Locals))?;
        Ok(CoreBind::new(id, ty))
    }

    /// Make `bind` the lambda that is `shape`, which came from `origin`, of what is put in
    /// `taken`. `vars` are what its variables are. Recursion goes as deep as shapes do.
    fn close(
        &mut self,
        shape: &Shape,
        bind: CoreBind,
        vars: &Vars,
        origin: &Origin,
        taken: &mut Vec<CoreBind>,
    ) -> R<Option<()>> {
        let Some(lambda) = (self.lambda)(shape.func) else {
            return Ok(None);
        };
        let mut captures = Vec::with_capacity(shape.captures.len());
        for (i, inner) in shape.captures.iter().enumerate() {
            let Some(ty) = lambda.capture(i) else {
                return Ok(None);
            };
            let own = self.fresh(self.in_place(ty, vars)?)?;
            captures.push(own.id);
            let mut origin = origin.clone();
            origin.path.push(i);
            match inner {
                Some(inner) => {
                    let vars = self.inner(inner)?;
                    if self.close(inner, own, &vars, &origin, taken)?.is_none() {
                        return Ok(None);
                    }
                }
                None => {
                    taken.push(own);
                    self.takes.push(origin);
                }
            }
        }
        self.makes.push(bind.id);
        let func_idx = shape.func;
        self.lines
            .push((bind, Atom::Closure { func_idx, captures }));
        Ok(Some(()))
    }
}

/// Find in `vars` what the variables in `general` are where `f` is of that type.
fn instance(
    pool: &ResolvedPool,
    general: RTy,
    f: &CoreFn,
    vars: &mut Vars,
) -> Result<(), ForeignRTy> {
    for (general, p) in pool.fun_params(general)?.iter().zip(&f.params) {
        pool.instance(*general, p.ty, vars)?;
    }
    match pool.fun_ret(general)? {
        Some(ret) => pool.instance(ret, f.ret_ty, vars),
        None => Ok(()),
    }
}

/// Make each call of `this` in `body` one of the clone, which has `places` for the parameters
/// that it leaves out.
fn turn(body: &mut CoreExpr, this: FuncIdx, places: &BTreeMap<usize, Vec<LocalId>>) {
    let own = |callee: &mut Callee, args: &mut Vec<LocalId>| {
        if !is_self(*callee, this) {
            return;
        }
        *callee = Callee::Self_;
        let mut out = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            match places.get(&i) {
                Some(taken) => out.extend(taken),
                None => out.push(*arg),
            }
        }
        *args = out;
    };
    let mut work = vec![body];
    while let Some(e) = work.pop() {
        if let CoreExpr::Let {
            rhs: Atom::Call { callee, args },
            ..
        }
        | CoreExpr::TailCall { callee, args }
        | CoreExpr::LetParts { callee, args, .. } = e
        {
            own(callee, args);
        }
        inner(e, &mut work);
    }
}

/// Put what is in `e` in `work`.
fn inner<'e>(e: &'e mut CoreExpr, work: &mut Vec<&'e mut CoreExpr>) {
    match e {
        CoreExpr::Let { body, .. }
        | CoreExpr::LetParts { body, .. }
        | CoreExpr::SetGlobal { body, .. } => work.push(body),
        CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
        CoreExpr::Join { cont, body, .. } => work.extend([&mut **cont, &mut **body]),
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

/// Whether `f` still binds one of `locals`.
pub(crate) fn binds(f: &CoreFn, locals: &[LocalId]) -> bool {
    let locals: BTreeSet<LocalId> = locals.iter().copied().collect();
    let mut work = vec![&f.body];
    while let Some(e) = work.pop() {
        match e {
            CoreExpr::Let { bind, body, .. } => {
                if locals.contains(&bind.id) {
                    return true;
                }
                work.push(body);
            }
            CoreExpr::LetParts { binds, body, .. } => {
                if binds.iter().any(|b| locals.contains(&b.id)) {
                    return true;
                }
                work.push(body);
            }
            CoreExpr::SetGlobal { body, .. } => work.push(body),
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
            CoreExpr::Join { cont, body, .. } => work.extend([&**cont, &**body]),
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
    false
}

#[cfg(test)]
mod tests;
