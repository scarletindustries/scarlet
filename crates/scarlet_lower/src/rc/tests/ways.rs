//! What becomes of each value along every way through a function, one way at a time. It knows
//! nothing of what two ways have in common: a join is gone through again for each jump to it.
//! So it is slow, and there is little in it that can be wrong. The checker is held to it.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use scarlet_ir::core_ir::{
    Atom, Callee, Cases, CoreBind, CoreExpr, CoreFn, Counted, FuncIdx, JoinId, Lent, Load, LocalId,
    Pass, PrimOp, Takes, Use,
};
use scarlet_ir::rty::{Repr, ResolvedPool};

use crate::testkit::ownership::Fields;

type Expr = CoreExpr<Counted>;

/// Why a way is wrong.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Wrong {
    /// It is read where it is not there any more.
    Ended(LocalId),
    /// It is passed as its place does not take it.
    Marked(Use),
    /// It ends, and the frame holds no reference to it.
    NotOwned(LocalId),
    /// A part is read without a reference of what is not lent to the frame.
    NotLent(LocalId),
    /// It is the closure of a function that has none.
    NoClosure,
    /// The way comes to an end and the frame holds it still.
    Left(LocalId),
    /// The ways are too long to go through.
    Long,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Is {
    Owned,
    /// A constructor with no fields, by the case that this is.
    Plain,
    Word,
    Lent,
    Gone,
}

/// Where a jump goes.
struct To<'e> {
    params: &'e [CoreBind],
    cont: &'e Expr,
    /// What was bound in front of the join, and what was known there.
    around: BTreeSet<LocalId>,
    can_be: BTreeMap<LocalId, BTreeSet<u16>>,
    joins: BTreeMap<JoinId, Rc<To<'e>>>,
}

/// What is true at a point of a way.
#[derive(Clone, Default)]
struct At<'e> {
    is: BTreeMap<LocalId, Is>,
    /// The variants that the cases around leave each local.
    can_be: BTreeMap<LocalId, BTreeSet<u16>>,
    joins: BTreeMap<JoinId, Rc<To<'e>>>,
}

/// What is lent to each function.
pub(crate) type Lends<'p> = &'p dyn Fn(FuncIdx) -> Lent;

pub(crate) struct Ways<'p> {
    pool: &'p ResolvedPool,
    fields: Fields<'p>,
    /// What is lent to the function itself, and to others.
    lent: Lent,
    lends: Lends<'p>,
    /// How many nodes more it goes past.
    left: usize,
}

type R = Result<(), Wrong>;

impl<'p> Ways<'p> {
    /// Go through `f`, which nothing is lent to and which lends nothing.
    pub(crate) fn check(pool: &'p ResolvedPool, fields: Fields<'p>, f: &CoreFn<Counted>) -> R {
        Ways::check_version(pool, fields, f, Lent::NONE, &|_| Lent::NONE)
    }

    /// Go through `f`, which `lent` of its parameters are lent to.
    pub(crate) fn check_version(
        pool: &'p ResolvedPool,
        fields: Fields<'p>,
        f: &CoreFn<Counted>,
        lent: Lent,
        lends: Lends<'p>,
    ) -> R {
        let mut ways = Ways {
            pool,
            fields,
            lent,
            lends,
            left: 20_000,
        };
        let mut at = At::default();
        for (i, p) in f.params.iter().enumerate() {
            ways.bind(&mut at, p);
            if lent.has(i) {
                ways.lend(&mut at, p);
            }
        }
        ways.way(&f.body, at)
    }

    /// `b` is lent, when there is anything to lend.
    fn lend(&self, at: &mut At<'_>, b: &CoreBind) {
        if at.is.get(&b.id) == Some(&Is::Owned) {
            at.is.insert(b.id, Is::Lent);
        }
    }

    /// What is lent to `callee`.
    fn lent_to(&self, callee: &Callee<Counted>) -> Lent {
        match callee {
            Callee::Known(f) => (self.lends)(*f),
            Callee::Self_ => self.lent,
            Callee::Local(_) => Lent::NONE,
        }
    }

    fn call(&self, at: &mut At<'_>, callee: &Callee<Counted>, args: &[Use]) -> R {
        if let Callee::Local(f) = callee {
            pass(at, *f, Takes::Keeps)?;
        }
        let lent = self.lent_to(callee);
        for (i, x) in args.iter().enumerate() {
            match lent.has(i) {
                true => look(at, *x)?,
                false => pass(at, *x, Takes::Keeps)?,
            }
        }
        // It is there when the callee is done.
        let mut lent = args.iter().enumerate().filter(|(i, _)| lent.has(*i));
        lent.try_for_each(|(_, x)| read(at, x.local))
    }

    /// Whether `rhs` is a part that is read without a reference.
    fn part(&self, at: &At<'_>, bind: &CoreBind, rhs: &Atom<Counted>) -> Result<bool, Wrong> {
        let Atom::PrimOp {
            op: PrimOp::Field(_) | PrimOp::TupleField(_),
            args,
        } = rhs
        else {
            return Ok(false);
        };
        match args.as_slice() {
            [x] if x.pass == Pass::Part => {
                read(at, x.local)?;
                if self.pool.repr(bind.ty).unwrap() == Repr::Word {
                    return Err(Wrong::Marked(*x));
                }
                match at.is.get(&x.local) {
                    Some(Is::Lent) => Ok(true),
                    _ => Err(Wrong::NotLent(x.local)),
                }
            }
            _ => Ok(false),
        }
    }

    fn bind(&self, at: &mut At<'_>, b: &CoreBind) {
        let is = match self.pool.repr(b.ty).unwrap() {
            Repr::Word => Is::Word,
            Repr::Counted => Is::Owned,
        };
        at.is.insert(b.id, is);
    }

    fn way<'e>(&mut self, mut e: &'e Expr, mut at: At<'e>) -> R {
        loop {
            self.left = self.left.checked_sub(1).ok_or(Wrong::Long)?;
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    let part = self.part(&at, bind, rhs)?;
                    let mut uses = Vec::new();
                    match rhs {
                        Atom::Call { callee, args } => self.call(&mut at, callee, args)?,
                        Atom::Closure { func_idx, .. } if !(self.lends)(*func_idx).none() => {
                            return Err(Wrong::NoClosure);
                        }
                        Atom::Load(Load::Capture(_) | Load::SelfClosure) if !self.lent.none() => {
                            return Err(Wrong::NoClosure);
                        }
                        _ if part => {}
                        rhs => rhs.for_each_use(|x, takes| uses.push((x, takes))),
                    }
                    for (x, takes) in uses {
                        pass(&mut at, x, takes)?;
                    }
                    self.bind(&mut at, bind);
                    if part {
                        self.lend(&mut at, bind);
                    }
                    e = body;
                }
                CoreExpr::LetParts {
                    binds,
                    callee,
                    args,
                    body,
                } => {
                    self.call(&mut at, callee, args)?;
                    binds.iter().for_each(|b| self.bind(&mut at, b));
                    e = body;
                }
                CoreExpr::SetGlobal { value, body, .. } => {
                    pass(&mut at, *value, Takes::Keeps)?;
                    e = body;
                }
                CoreExpr::Join {
                    id,
                    params,
                    cont,
                    body,
                } => {
                    let to = To {
                        params,
                        cont,
                        around: at.is.keys().copied().collect(),
                        can_be: at.can_be.clone(),
                        joins: at.joins.clone(),
                    };
                    at.joins.insert(*id, Rc::new(to));
                    e = body;
                }
                CoreExpr::Drop { locals, body, .. } => {
                    for l in locals {
                        end(&mut at, *l)?;
                    }
                    e = body;
                }
                CoreExpr::Open {
                    cell, fields, body, ..
                } => {
                    end(&mut at, *cell)?;
                    fields.iter().for_each(|(_, b)| self.bind(&mut at, b));
                    e = body;
                }
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default,
                } => {
                    look(&at, *scrut)?;
                    for (e, keys) in self.arms(cases, default.as_deref()) {
                        let mut at = at.clone();
                        if let Some(mut keys) = keys {
                            let of = self.sizes(cases);
                            let fields = |v: &u16| of[usize::from(*v)];
                            if keys.iter().all(|v| fields(v) == 0)
                                && at.is.get(&scrut.local) == Some(&Is::Owned)
                            {
                                at.is.insert(scrut.local, Is::Plain);
                            }
                            if let Some(left) = at.can_be.get(&scrut.local) {
                                keys.retain(|v| left.contains(v));
                            }
                            if keys.is_empty() {
                                continue;
                            }
                            at.can_be.insert(scrut.local, keys);
                        }
                        self.way(e, at)?;
                    }
                    return Ok(());
                }
                CoreExpr::NoArm => return Ok(()),
                CoreExpr::If { cond, then, els } => {
                    look(&at, *cond)?;
                    self.way(then, at.clone())?;
                    e = els;
                }
                CoreExpr::Probe {
                    op,
                    args,
                    binds,
                    hit,
                    miss,
                } => {
                    let mut found = at.clone();
                    for (i, x) in args.iter().enumerate() {
                        match op.takes(i) {
                            Takes::Keeps => pass(&mut found, *x, Takes::Keeps)?,
                            Takes::Looks | Takes::Shares => look(&found, *x)?,
                        }
                    }
                    binds
                        .iter()
                        .flatten()
                        .for_each(|b| self.bind(&mut found, b));
                    self.way(hit, found)?;
                    e = miss;
                }
                CoreExpr::Ret(x) => {
                    pass(&mut at, *x, Takes::Keeps)?;
                    return nothing_left(&at, |_| true);
                }
                CoreExpr::RetParts(xs) => {
                    for x in xs {
                        pass(&mut at, *x, Takes::Keeps)?;
                    }
                    return nothing_left(&at, |_| true);
                }
                CoreExpr::TailCall { callee, args } => {
                    self.call(&mut at, callee, args)?;
                    return nothing_left(&at, |_| true);
                }
                CoreExpr::Jump { to, args } => {
                    for x in args {
                        pass(&mut at, *x, Takes::Keeps)?;
                    }
                    let to = Rc::clone(&at.joins[to]);
                    nothing_left(&at, |l| !to.around.contains(&l))?;
                    let is = at.is.into_iter().filter(|(l, _)| to.around.contains(l));
                    at = At {
                        is: is.collect(),
                        can_be: to.can_be.clone(),
                        joins: to.joins.clone(),
                    };
                    to.params.iter().for_each(|p| self.bind(&mut at, p));
                    e = to.cont;
                }
            }
        }
    }

    /// How many fields each constructor has of the type that `cases` are of.
    fn sizes(&self, cases: &Cases<Expr>) -> Vec<usize> {
        match cases {
            Cases::Variant { ty, .. } => (self.fields)(*ty),
            Cases::Int(_) | Cases::Float(_) | Cases::Text(_) => Vec::new(),
        }
    }

    /// Each way that a switch goes on, with the variants it is for, where it is on one.
    fn arms<'e>(
        &self,
        cases: &'e Cases<Expr>,
        default: Option<&'e Expr>,
    ) -> Vec<(&'e Expr, Option<BTreeSet<u16>>)> {
        let Cases::Variant { arms, .. } = cases else {
            let all = cases.arms().into_iter().chain(default);
            return all.map(|e| (e, None)).collect();
        };
        if arms.is_empty() {
            return default.into_iter().map(|e| (e, None)).collect();
        }
        let of = |keys: &Vec<u16>| keys.iter().copied().collect::<BTreeSet<u16>>();
        let mut rest: BTreeSet<u16> = (0..).zip(self.sizes(cases)).map(|(v, _)| v).collect();
        let mut all = Vec::new();
        for (keys, e) in arms {
            rest.retain(|v| !keys.contains(v));
            all.push((e, Some(of(keys))));
        }
        if !rest.is_empty() {
            all.extend(default.map(|e| (e, Some(rest))));
        }
        all
    }
}

fn read(at: &At<'_>, l: LocalId) -> R {
    match at.is.get(&l) {
        Some(Is::Owned | Is::Plain | Is::Word | Is::Lent) => Ok(()),
        Some(Is::Gone) | None => Err(Wrong::Ended(l)),
    }
}

fn look(at: &At<'_>, x: Use) -> R {
    read(at, x.local)?;
    match x.pass {
        Pass::Lend => Ok(()),
        Pass::Give | Pass::Copy | Pass::Part => Err(Wrong::Marked(x)),
    }
}

fn pass(at: &mut At<'_>, x: Use, takes: Takes) -> R {
    read(at, x.local)?;
    let keeps = takes == Takes::Keeps;
    match x.pass {
        Pass::Give => match at.is.get(&x.local) {
            Some(Is::Owned) => {
                at.is.insert(x.local, Is::Gone);
                Ok(())
            }
            Some(Is::Lent) => Err(Wrong::NotOwned(x.local)),
            Some(Is::Plain | Is::Word | Is::Gone) | None => Ok(()),
        },
        Pass::Copy if keeps => Ok(()),
        Pass::Lend if !keeps => Ok(()),
        Pass::Copy | Pass::Lend | Pass::Part => Err(Wrong::Marked(x)),
    }
}

fn end(at: &mut At<'_>, l: LocalId) -> R {
    match at.is.get(&l) {
        Some(Is::Owned) => {
            at.is.insert(l, Is::Gone);
            Ok(())
        }
        Some(Is::Plain) => Ok(()),
        Some(Is::Word | Is::Lent | Is::Gone) | None => Err(Wrong::NotOwned(l)),
    }
}

fn nothing_left(at: &At<'_>, of: impl Fn(LocalId) -> bool) -> R {
    let mut held = at.is.iter().filter(|(_, is)| **is == Is::Owned);
    match held.find(|(l, _)| of(**l)) {
        Some((l, _)) => Err(Wrong::Left(*l)),
        None => Ok(()),
    }
}
