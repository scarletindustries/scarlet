//! Functions that call themselves and go on, split in two.
//!
//! Such a function starts with tests, and one of the ways on from them gives a value without
//! another call of it. What is left of the function is its *head*: the tests, those ways, and for
//! each other way a tail call of a function of its own, a *rest*. The head calls itself no more, so
//! [`crate::inline`] can put it in the place of each call of the function in the rests. A recursion
//! then makes no call to find out that it is over.
//!
//! A rest takes what it reads. Where a switch in the head has found the constructor of a value, the
//! fields that the rest starts by reading are read in the head, because only there it is known that
//! they are there.

use std::collections::{BTreeMap, BTreeSet};

use scarlet_ir::core_ir::{FuncIdx, Load, LocalId};
use scarlet_ir::rty::{RTy, ResolvedPool};
use scarlet_ir::tivec::Idx;

use crate::callgraph::Outline;
use crate::lower::Lowered;
use crate::nodes::{binds, each, each_ref, is_self, reads};
use crate::program::{InternalLinkError, LinkError, Table};
use crate::{Atom, Callee, Cases, CoreBind, CoreExpr, CoreFn, PrimOp, Results};

/// The most nodes of a way that stays in the head.
const SHORT: u32 = 12;

/// The most nodes that the heads in the rests of a function have together.
const HEADS: u32 = 100;

/// The most values that a rest takes, when the function takes fewer. A call of more is dear.
const TAKES: usize = 3;

/// The most arms of one switch that are each a rest.
const RESTS: usize = 2;

type R<T> = Result<T, LinkError>;

/// A function that was split.
pub(crate) struct Split {
    pub head: Lowered,
    pub rests: Vec<Lowered>,
}

/// Split `f`, which is the function `this`, when it calls itself and goes on and that is worth it.
/// Its rests are the functions from `first` on.
pub(crate) fn split(
    pool: &ResolvedPool,
    f: &Lowered,
    this: FuncIdx,
    first: usize,
) -> R<Option<Split>> {
    let body = &f.core.body;
    // A function that builds a tuple may have a worker, and one that gives what the head or a rest
    // gave can have none.
    let parts = pool.tuple_len(f.core.ret_ty);
    let parts = parts.map_err(InternalLinkError::from)?.is_some();
    if parts || Calls::of(body, this).going_on == 0 || reads_closure(body) {
        return Ok(None);
    }
    let mut cut = Cut {
        of: f,
        this,
        first,
        rests: Vec::new(),
        same: BTreeMap::new(),
        found: BTreeSet::new(),
        fits: true,
    };
    if cut.way(body) != Way::Tests {
        return Ok(None);
    }
    let head = cut.head(body)?;
    let head = cut.lowered(f.core.params.clone(), head);
    let rests = cut.rests;
    let calls = rests
        .iter()
        .map(|rest| Calls::of(&rest.core.body, this).all());
    let heads = Outline::of(&head.core).size.nodes;
    let heads = heads.saturating_mul(calls.fold(0, u32::saturating_add));
    let fits = cut.fits && !rests.is_empty() && heads <= HEADS;
    Ok(fits.then_some(Split { head, rests }))
}

/// Make each call that `f` makes of `this` by its name one of itself.
pub(crate) fn call_itself(f: &mut Lowered, this: FuncIdx) {
    callees(&mut f.core.body, &|callee| match callee {
        Callee::Known(f) if f == this => Callee::Self_,
        callee => callee,
    });
}

/// How often a body calls its own function.
#[derive(Default)]
pub(crate) struct Calls {
    /// And goes on.
    pub going_on: u32,
    pub last: u32,
}

impl Calls {
    /// Those in `e`, which is of `this`.
    pub(crate) fn of(e: &CoreExpr, this: FuncIdx) -> Calls {
        let mut calls = Calls::default();
        each_ref(e, &mut |e| {
            if let CoreExpr::Let {
                rhs: Atom::Call { callee, .. },
                ..
            } = e
                && is_self(*callee, this)
            {
                calls.going_on = calls.going_on.saturating_add(1);
            } else if let CoreExpr::TailCall { callee, .. } = e
                && is_self(*callee, this)
            {
                calls.last = calls.last.saturating_add(1);
            }
        });
        calls
    }

    fn all(&self) -> u32 {
        self.going_on.saturating_add(self.last)
    }
}

/// Whether `e`, which is of `this`, ends in a call of another function that is one of `those`.
pub(crate) fn ends_as(e: &CoreExpr, this: FuncIdx, those: &dyn Fn(FuncIdx) -> bool) -> bool {
    let mut found = false;
    each_ref(e, &mut |e| {
        if let CoreExpr::TailCall {
            callee: Callee::Known(f),
            ..
        } = e
        {
            found |= *f != this && those(*f);
        }
    });
    found
}

/// What comes of a way through the function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Way {
    /// It gives a value soon, and stays in the head.
    Short,
    /// It tests something more, and one of the ways on from there is short.
    Tests,
    /// It becomes a rest.
    Rest,
    /// No run comes to it, and it stays in the head.
    Never,
}

struct Cut<'f> {
    of: &'f Lowered,
    this: FuncIdx,
    first: usize,
    rests: Vec<Lowered>,
    /// What is bound in the head and is the same wherever it is made.
    same: BTreeMap<LocalId, (CoreBind, Atom)>,
    /// What a switch in the head has found the constructor of.
    found: BTreeSet<LocalId>,
    /// Whether every rest can be one.
    fits: bool,
}

impl Cut<'_> {
    fn lowered(&self, params: Vec<CoreBind>, body: CoreExpr) -> Lowered {
        let core = CoreFn {
            params,
            body,
            ret_ty: self.of.core.ret_ty,
            results: Results::One,
        };
        Lowered {
            core,
            ..self.of.clone()
        }
    }

    /// What comes of `e`. Recursion goes as deep as branches nest.
    fn way(&self, e: &CoreExpr) -> Way {
        if is_short(e, self.this) {
            return Way::Short;
        }
        let mut e = e;
        let arms: Vec<&CoreExpr> = loop {
            match e {
                CoreExpr::Let { rhs, body, .. } if !calls_back(rhs, self.this) => e = body,
                CoreExpr::Switch { cases, default, .. } => {
                    break cases.arms().into_iter().chain(default.as_deref()).collect();
                }
                CoreExpr::If {
                    then: a, els: b, ..
                }
                | CoreExpr::Probe {
                    hit: a, miss: b, ..
                } => break vec![a, b],
                CoreExpr::Let { .. }
                | CoreExpr::Join { .. }
                | CoreExpr::LetParts { .. }
                | CoreExpr::SetGlobal { .. }
                | CoreExpr::Ret(_)
                | CoreExpr::RetParts(_)
                | CoreExpr::TailCall { .. }
                | CoreExpr::Jump { .. } => return Way::Rest,
                CoreExpr::NoArm => return Way::Never,
                CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
            }
        };
        let mut all = Way::Never;
        for arm in arms {
            match self.way(arm) {
                Way::Short | Way::Tests => return Way::Tests,
                Way::Rest => all = Way::Rest,
                Way::Never => {}
            }
        }
        all
    }

    /// `e` as it is in the head.
    fn head(&mut self, e: &CoreExpr) -> R<CoreExpr> {
        match self.way(e) {
            Way::Short | Way::Never => Ok(e.clone()),
            Way::Rest => self.rest(e),
            Way::Tests => self.tests(e),
        }
    }

    fn tests(&mut self, mut e: &CoreExpr) -> R<CoreExpr> {
        let mut lines = Vec::new();
        while let CoreExpr::Let { bind, rhs, body } = e {
            if is_same(rhs) {
                self.same.insert(bind.id, (*bind, rhs.clone()));
            }
            lines.push((*bind, rhs.clone()));
            e = body;
        }
        let end = match e {
            CoreExpr::If { cond, then, els } => CoreExpr::If {
                cond: *cond,
                then: Box::new(self.head(then)?),
                els: Box::new(self.head(els)?),
            },
            CoreExpr::Probe {
                op,
                args,
                binds,
                hit,
                miss,
            } => CoreExpr::Probe {
                op: *op,
                args: args.clone(),
                binds: binds.clone(),
                hit: Box::new(self.head(hit)?),
                miss: Box::new(self.head(miss)?),
            },
            CoreExpr::Switch {
                scrut,
                cases,
                default,
            } => {
                let new = self.found.insert(*scrut);
                let cases = match self.one_rest(*scrut, cases, default.is_some())? {
                    Some(one) => one,
                    None => cases.clone().try_map(|arm| self.head(&arm))?,
                };
                let default = default.as_deref().map(|arm| self.head(arm)).transpose()?;
                if new {
                    self.found.remove(scrut);
                }
                CoreExpr::Switch {
                    scrut: *scrut,
                    cases,
                    default: default.map(Box::new),
                }
            }
            CoreExpr::Let { .. }
            | CoreExpr::Join { .. }
            | CoreExpr::LetParts { .. }
            | CoreExpr::SetGlobal { .. }
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. }
            | CoreExpr::NoArm => self.rest(e)?,
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
        };
        Ok(in_front(lines, end))
    }

    /// The `cases` of a switch on `scrut` with one rest for all that are to be rests, when those are
    /// many. The rest asks again which of them it is.
    fn one_rest(&mut self, scrut: LocalId, cases: &Cases, default: bool) -> R<Option<Cases>> {
        let Cases::Variant { ty, arms } = cases else {
            return Ok(None);
        };
        let is_rest = |cut: &Cut<'_>, arm: &CoreExpr| cut.way(arm) == Way::Rest;
        let many = arms.iter().filter(|(_, arm)| is_rest(self, arm)).count();
        if many <= RESTS {
            return Ok(None);
        }
        let mut here = Vec::new();
        let mut left = Vec::new();
        let mut keys = Vec::new();
        for (of, arm) in arms {
            if is_rest(self, arm) {
                keys.extend(of.iter().copied());
                left.push((of.clone(), arm.clone()));
            } else {
                here.push((of.clone(), self.head(arm)?));
                left.push((of.clone(), CoreExpr::NoArm));
            }
        }
        let again = CoreExpr::Switch {
            scrut,
            cases: Cases::Variant {
                ty: *ty,
                arms: left,
            },
            default: default.then(|| Box::new(CoreExpr::NoArm)),
        };
        let found = self.found.remove(&scrut);
        here.push((keys, self.rest(&again)?));
        if found {
            self.found.insert(scrut);
        }
        Ok(Some(Cases::Variant {
            ty: *ty,
            arms: here,
        }))
    }

    /// Make `e` a rest, and call that last.
    fn rest(&mut self, mut e: &CoreExpr) -> R<CoreExpr> {
        let mut lines = Vec::new();
        while let CoreExpr::Let { bind, rhs, body } = e
            && self.needs_case(rhs)
        {
            lines.push((*bind, rhs.clone()));
            e = body;
        }
        let mut read = BTreeSet::new();
        let mut bound = BTreeSet::new();
        each_ref(e, &mut |e| {
            reads(e, &mut |l| {
                read.insert(l);
            });
            binds(e, &mut |bind| {
                bound.insert(bind.id);
            });
            if let CoreExpr::Let { rhs, .. } = e
                && self.needs_case(rhs)
            {
                self.fits = false;
            }
        });
        // Those that the function takes are first.
        let mut takes: Vec<LocalId> = Vec::new();
        let mut again = Vec::new();
        for l in read.difference(&bound) {
            match self.same.get(l) {
                Some((bind, rhs)) => again.push((*bind, rhs.clone())),
                None => takes.push(*l),
            }
        }
        let most = TAKES.max(self.of.core.params.len());
        self.fits &= takes.len() <= most;
        let ty = |l: &LocalId| -> R<CoreBind> {
            let ty: Option<RTy> = self.of.locals.get(*l).copied();
            Ok(CoreBind::new(
                *l,
                ty.ok_or(InternalLinkError::UntypedLocal(*l))?,
            ))
        };
        let params = takes.iter().map(ty).collect::<R<Vec<_>>>()?;
        let mut body = in_front(again, e.clone());
        let this = Callee::Known(self.this);
        callees(&mut body, &|callee| match callee {
            Callee::Self_ => this,
            callee => callee,
        });
        let at = self.first.saturating_add(self.rests.len());
        let at = FuncIdx::from_usize(at).map_err(|_| LinkError::TooMany(Table::Functions))?;
        self.rests.push(self.lowered(params, body));
        let end = CoreExpr::TailCall {
            callee: Callee::Known(at),
            args: takes,
        };
        Ok(in_front(lines, end))
    }

    /// Whether `rhs` is right only where a switch in the head has found what it reads.
    fn needs_case(&self, rhs: &Atom) -> bool {
        if let Atom::PrimOp {
            op: PrimOp::Field(_),
            args,
        } = rhs
        {
            args.iter().any(|l| self.found.contains(l))
        } else if let Atom::Update { base, .. } = rhs {
            self.found.contains(base)
        } else {
            false
        }
    }
}

/// `lines` in order, in front of `end`.
fn in_front(lines: Vec<(CoreBind, Atom)>, end: CoreExpr) -> CoreExpr {
    let lines = lines.into_iter().rev();
    lines.fold(end, |body, (bind, rhs)| CoreExpr::Let {
        bind,
        rhs,
        body: Box::new(body),
    })
}

/// Put what `f` makes of the callee of each call in `e` in its place.
fn callees(e: &mut CoreExpr, f: &dyn Fn(Callee) -> Callee) {
    each(e, &mut |e| {
        if let CoreExpr::Let {
            rhs: Atom::Call { callee, .. },
            ..
        }
        | CoreExpr::TailCall { callee, .. }
        | CoreExpr::LetParts { callee, .. } = e
        {
            *callee = f(*callee);
        }
    });
}

/// Whether `rhs` calls a function.
fn calls(rhs: &Atom) -> bool {
    matches!(rhs, Atom::Call { .. })
}

fn calls_back(rhs: &Atom, this: FuncIdx) -> bool {
    matches!(rhs, Atom::Call { callee, .. } if is_self(*callee, this) || callee.local().is_some())
}

/// Whether `rhs` is the same wherever it is made, and makes nothing.
fn is_same(rhs: &Atom) -> bool {
    matches!(
        rhs,
        Atom::Const(_) | Atom::Nil | Atom::Bool(_) | Atom::Load(Load::Global(_))
    )
}

/// Whether `e` gives a value soon and calls nothing.
fn is_short(e: &CoreExpr, this: FuncIdx) -> bool {
    let mut nodes = 0u32;
    let mut short = true;
    each_ref(e, &mut |e| {
        let node = match e {
            CoreExpr::Let { rhs, .. } => {
                short &= !calls(rhs);
                !is_same(rhs)
            }
            CoreExpr::TailCall { callee, .. } => {
                short &= !is_self(*callee, this) && callee.local().is_none();
                true
            }
            CoreExpr::LetParts { .. } | CoreExpr::SetGlobal { .. } => {
                short = false;
                true
            }
            CoreExpr::Join { .. } => false,
            // No run comes to it.
            CoreExpr::NoArm => false,
            CoreExpr::Switch { .. }
            | CoreExpr::If { .. }
            | CoreExpr::Probe { .. }
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::Jump { .. } => true,
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
        };
        nodes = nodes.saturating_add(u32::from(node));
    });
    short && nodes > 0 && nodes <= SHORT
}

/// Whether `e` reads the closure that it runs as. A rest runs as none.
fn reads_closure(e: &CoreExpr) -> bool {
    let mut found = false;
    each_ref(e, &mut |e| {
        if let CoreExpr::Let {
            rhs: Atom::Load(load),
            ..
        } = e
        {
            found |= matches!(load, Load::Capture(_) | Load::SelfClosure);
        }
    });
    found
}
