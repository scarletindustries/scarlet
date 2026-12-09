//! What a case has told is not asked again behind a join.
//!
//! Where the ways to a join part on a value, each of them knows something of it. What comes behind
//! the join does not, and if it parts on the same value, the question is asked twice. So each way gets
//! what is behind the join for itself, and the simplifier then goes past the second question. That
//! is done when what is behind is short, and a function has only so much put in it.
//!
//! A way may also give the join a Bool that it has as a constant, and what is behind asks that. Then what is
//! behind is there once for each Bool, and once for the ways that do not know. Each way gets the one
//! that knows what it does.
//!
//! Where a way goes past a question it no longer holds what only the other answers read. So that ends
//! sooner, and nothing is copied that holds a value whose end can be seen ([`crate::quiet`]).
//!
//! A read that is the last of a value may be moved up to one in front, so that the value ends there
//! ([`crate::rc`]). It cannot be out of a branch, so nothing is copied that reads a part of what
//! something outside the join reads a part of too. Nor is any read moved in a function of very many
//! locals, so a long function is left as it is.
//!
//! It comes behind all that puts functions in the places of calls, so what is put where does not
//! depend on it.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use scarlet_ir::tivec::TiVec;

use crate::lower::Lowered;
use crate::nodes;
use crate::program::{InternalLinkError, LinkError, Table};
use crate::specialise::Key;
use crate::typed_ir::RTy;
use crate::{Atom, CoreBind, CoreExpr, JoinId, LocalId, PrimOp, Within, rc};

/// The most nodes behind a join that are copied.
const BEHIND: usize = 48;

/// The same of one that is copied once for each Bool that it is given.
const GIVEN: usize = 64;

/// The most nodes of the body of a join that is looked at.
const BODY: usize = 200;

/// The most nodes that a function gets more.
const MORE: usize = 128;

/// The most locals of a function that gets any. That is well below the number up to which [`crate::rc`]
/// moves reads, as the passes between make more.
const LOCALS: usize = rc::LOCALS.saturating_sub(40);

/// Give each way to a join in `f` what is behind it, where that asks what the way knows. `quiet` is
/// whether nobody can tell when a value of a type ends. Says whether there was any.
pub(crate) fn copy(
    f: &mut Lowered,
    quiet: &mut dyn FnMut(RTy) -> Result<bool, LinkError>,
) -> Result<bool, LinkError> {
    let Lowered {
        core,
        locals,
        joins,
        within,
        ..
    } = f;
    let mut copies = Copies {
        reads: parts_read(&core.body),
        locals,
        joins,
        within,
        left: MORE,
        copied: false,
    };
    nodes::try_each(&mut core.body, &mut |e| copies.join(e, quiet))?;
    Ok(copies.copied)
}

/// Whether there is a join in `e` that [`copy`] may do something about. `is_bool` is whether a value of a type
/// is a Bool, which few joins are given.
pub(crate) fn asks_again(
    e: &CoreExpr,
    is_bool: &dyn Fn(RTy) -> Result<bool, LinkError>,
) -> Result<bool, LinkError> {
    let mut asks = Ok(false);
    nodes::each_ref(e, &mut |e| {
        if let CoreExpr::Join {
            id,
            params,
            cont,
            body,
        } = e
            && asks == Ok(false)
        {
            asks = match asked_again(body, cont) {
                Some(_) => Ok(true),
                None => any_bool(params, is_bool)
                    .map(|any| any && given(*id, params, body, cont).is_some()),
            };
        }
    });
    asks
}

/// Whether one of `params` is a Bool.
fn any_bool(
    params: &[CoreBind],
    is_bool: &dyn Fn(RTy) -> Result<bool, LinkError>,
) -> Result<bool, LinkError> {
    for p in params {
        if is_bool(p.ty)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// A Bool that the ways to a join give it, and that what is behind the join asks.
struct Given {
    /// How many nodes are behind the join.
    n: usize,
    /// Which of its parameters it is.
    param: usize,
    /// What the ways give, each once. One that does not know is none.
    all: BTreeSet<Option<bool>>,
}

/// The Bool that the ways through `body` give the join `id`, when they do not all give the same, and
/// one of them gives a constant. What is behind the join, `cont`, asks it and is short.
fn given(id: JoinId, params: &[CoreBind], body: &CoreExpr, cont: &CoreExpr) -> Option<Given> {
    let mut asked = BTreeSet::new();
    let (n, _) = few(cont, GIVEN, |e| {
        if let CoreExpr::If { cond, .. } = e {
            asked.insert(*cond);
        }
        false
    })?;
    let param = params.iter().position(|p| asked.contains(&p.id))?;
    few(body, BODY, |_| false)?;
    let bools = bools(body);
    let mut all = BTreeSet::new();
    nodes::each_ref(body, &mut |e| {
        if let CoreExpr::Jump { to, args } = e
            && *to == id
        {
            all.insert(args.get(param).and_then(|arg| bools.get(arg)).copied());
        }
    });
    let given = Given { n, param, all };
    (given.all.len() > 1).then_some(given)
}

/// The Bools that `e` makes.
fn bools(e: &CoreExpr) -> BTreeMap<LocalId, bool> {
    let mut all = BTreeMap::new();
    nodes::each_ref(e, &mut |e| {
        if let CoreExpr::Let {
            bind,
            rhs: Atom::Bool(b),
            ..
        } = e
        {
            all.insert(bind.id, *b);
        }
    });
    all
}

/// How many nodes `cont` has, when it parts on what the ways through `body` part on, and they are few.
fn asked_again(body: &CoreExpr, cont: &CoreExpr) -> Option<usize> {
    let on = parts_on(body)?;
    let (n, asks) = few(cont, BEHIND, |e| branches_on(e) == Some(on))?;
    asks.then_some(n)
}

/// The value that `e` branches on at its end, when it is not bound in front of that.
fn parts_on(mut e: &CoreExpr) -> Option<LocalId> {
    let mut bound = BTreeSet::new();
    loop {
        if let Some(on) = branches_on(e) {
            return (!bound.contains(&on)).then_some(on);
        }
        nodes::binds(e, &mut |b| {
            bound.insert(b.id);
        });
        e = match e {
            CoreExpr::Let { body, .. } => body,
            CoreExpr::Join { cont, .. } => cont,
            CoreExpr::LetParts { .. }
            | CoreExpr::SetGlobal { .. }
            | CoreExpr::Switch { .. }
            | CoreExpr::If { .. }
            | CoreExpr::Probe { .. }
            | CoreExpr::NoArm
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. } => return None,
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
        };
    }
}

/// The value that the node `e` branches on.
fn branches_on(e: &CoreExpr) -> Option<LocalId> {
    if let CoreExpr::If { cond: on, .. } | CoreExpr::Switch { scrut: on, .. } = e {
        Some(*on)
    } else {
        None
    }
}

/// How many nodes `e` has, and whether one `is` it, when there are no more than `most`.
pub(crate) fn few(
    e: &CoreExpr,
    most: usize,
    mut is: impl FnMut(&CoreExpr) -> bool,
) -> Option<(usize, bool)> {
    let (mut n, mut found) = (0usize, false);
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        n = n.saturating_add(1);
        if n > most {
            return None;
        }
        found |= is(e);
        match e {
            CoreExpr::Let { body, .. } => work.push(body),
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
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. } => {}
            // Only a toplevel sets a global, and nothing takes parts so soon.
            CoreExpr::SetGlobal { .. } | CoreExpr::LetParts { .. } | CoreExpr::RetParts(_) => {
                return None;
            }
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
        }
    }
    Some((n, found))
}

/// How often a part of each local is read in `e`, or a record is made of it.
fn parts_read(e: &CoreExpr) -> BTreeMap<LocalId, usize> {
    let mut all = BTreeMap::new();
    nodes::each_ref(e, &mut |e| {
        let CoreExpr::Let { rhs, .. } = e else {
            return;
        };
        let of = match rhs {
            Atom::PrimOp {
                op: PrimOp::Field(_) | PrimOp::TupleField(_),
                args,
            } => args.first(),
            Atom::Update { base, .. } => Some(base),
            Atom::PrimOp { .. }
            | Atom::Local(_)
            | Atom::Const(_)
            | Atom::Load(_)
            | Atom::Nil
            | Atom::Bool(_)
            | Atom::Ctor { .. }
            | Atom::Intrinsic { .. }
            | Atom::Closure { .. }
            | Atom::Call { .. } => None,
        };
        if let Some(of) = of {
            let n: &mut usize = all.entry(*of).or_default();
            *n = n.saturating_add(1);
        }
    });
    all
}

struct Copies<'f> {
    /// [`parts_read`] of the whole function.
    reads: BTreeMap<LocalId, usize>,
    locals: &'f mut TiVec<LocalId, RTy>,
    joins: &'f mut u32,
    within: &'f mut Within<Arc<Key>>,
    /// How many nodes there may be more.
    left: usize,
    copied: bool,
}

impl Copies<'_> {
    /// Copy what is behind the join that `e` is, when that is to be done.
    fn join(
        &mut self,
        e: &mut CoreExpr,
        quiet: &mut dyn FnMut(RTy) -> Result<bool, LinkError>,
    ) -> Result<(), LinkError> {
        let CoreExpr::Join {
            id,
            params,
            cont,
            body,
        } = e
        else {
            return Ok(());
        };
        let to = *id;
        if let Some(n) = asked_again(body, cont) {
            let jumps = |e: &CoreExpr| matches!(e, CoreExpr::Jump { to: at, .. } if *at == to);
            if few(body, BODY, jumps).is_none() {
                return Ok(());
            }
            let mut ways = 0usize;
            nodes::each_ref(body, &mut |e| {
                ways = ways.saturating_add(usize::from(jumps(e)))
            });
            if self.may(n, ways, params, cont, body, quiet)? {
                let starts = std::mem::replace(&mut **body, CoreExpr::NoArm);
                *e = self.each_way(to, params, cont, starts)?;
            }
        } else if let Some(given) = given(to, params, body, cont)
            && self.may(given.n, given.all.len(), params, cont, body, quiet)?
        {
            let starts = std::mem::replace(&mut **body, CoreExpr::NoArm);
            *e = self.each_given(to, params, cont, starts, given)?;
        }
        Ok(())
    }

    /// Whether what is behind a join, which is `cont` and has `n` nodes, may be there `times` times. If
    /// so it counts as done.
    fn may(
        &mut self,
        n: usize,
        times: usize,
        params: &[CoreBind],
        cont: &CoreExpr,
        body: &CoreExpr,
        quiet: &mut dyn FnMut(RTy) -> Result<bool, LinkError>,
    ) -> Result<bool, LinkError> {
        let more = n.saturating_mul(times.saturating_sub(1));
        let most = LOCALS.saturating_sub(more);
        let wide = (&*self.locals).into_iter().nth(most).is_some();
        if times < 2 || more > self.left || wide || !self.is_quiet(params, cont, quiet)? {
            return Ok(false);
        }
        let (there, here) = (parts_read(cont), parts_read(body));
        let reads = |of: &BTreeMap<LocalId, usize>, l| of.get(l).copied().unwrap_or(0);
        let only_here =
            |l| reads(&self.reads, l) <= reads(&there, l).saturating_add(reads(&here, l));
        if !there.keys().all(only_here) {
            return Ok(false);
        }
        for (l, n) in &there {
            let all = self.reads.entry(*l).or_default();
            *all = all.saturating_add(n.saturating_mul(times.saturating_sub(1)));
        }
        self.left = self.left.saturating_sub(more);
        self.copied = true;
        Ok(true)
    }

    /// `starts`, which jumps to the join `id`, with what is behind that in the place of each jump.
    fn each_way(
        &mut self,
        id: JoinId,
        params: &[CoreBind],
        cont: &CoreExpr,
        mut starts: CoreExpr,
    ) -> Result<CoreExpr, LinkError> {
        // The first has the names as they are.
        let mut first = Some((params.to_vec(), cont.clone()));
        nodes::try_each(&mut starts, &mut |e| {
            let CoreExpr::Jump { to, args } = e else {
                return Ok(());
            };
            if *to != id {
                return Ok(());
            }
            let args = std::mem::take(args);
            let (params, mut rest) = match first.take() {
                Some(own) => own,
                None => self.fresh(params.to_vec(), cont.clone())?,
            };
            for (bind, arg) in params.into_iter().zip(args).rev() {
                rest = CoreExpr::Let {
                    bind,
                    rhs: Atom::Local(arg),
                    body: Box::new(rest),
                };
            }
            *e = rest;
            Ok(())
        })?;
        Ok(starts)
    }

    /// `starts`, which jumps to the join `id`, with one join in its place for each Bool that it is given, which
    /// knows that.
    fn each_given(
        &mut self,
        id: JoinId,
        params: &[CoreBind],
        cont: &CoreExpr,
        mut starts: CoreExpr,
        given: Given,
    ) -> Result<CoreExpr, LinkError> {
        let bools = bools(&starts);
        let mut joins: BTreeMap<Option<bool>, JoinId> = BTreeMap::new();
        let mut made = Vec::new();
        for is in given.all {
            // The first has the names as they are.
            let first = joins.is_empty();
            let (own, (mut params, mut rest)) = match first {
                true => (id, (params.to_vec(), cont.clone())),
                false => (
                    self.fresh_join()?,
                    self.fresh(params.to_vec(), cont.clone())?,
                ),
            };
            joins.insert(is, own);
            if let Some(is) = is
                && given.param < params.len()
            {
                rest = CoreExpr::Let {
                    bind: params.remove(given.param),
                    rhs: Atom::Bool(is),
                    body: Box::new(rest),
                };
            }
            made.push((own, params, rest));
        }
        nodes::each(&mut starts, &mut |e| {
            if let CoreExpr::Jump { to, args } = e
                && *to == id
            {
                let is = args
                    .get(given.param)
                    .and_then(|arg| bools.get(arg))
                    .copied();
                if is.is_some() {
                    args.remove(given.param);
                }
                *to = joins.get(&is).copied().unwrap_or(id);
            }
        });
        Ok(made
            .into_iter()
            .fold(starts, |body, (id, params, cont)| CoreExpr::Join {
                id,
                params,
                cont: Box::new(cont),
                body: Box::new(body),
            }))
    }

    fn fresh_join(&mut self) -> Result<JoinId, LinkError> {
        let own = JoinId(*self.joins);
        let next = self.joins.checked_add(1);
        *self.joins = next.ok_or(LinkError::TooMany(Table::Joins))?;
        Ok(own)
    }

    /// Whether nobody can tell when anything ends that `params` and `cont` name.
    fn is_quiet(
        &self,
        params: &[CoreBind],
        cont: &CoreExpr,
        quiet: &mut dyn FnMut(RTy) -> Result<bool, LinkError>,
    ) -> Result<bool, LinkError> {
        let mut named: BTreeSet<LocalId> = params.iter().map(|p| p.id).collect();
        nodes::each_ref(cont, &mut |e| {
            nodes::reads(e, &mut |l| {
                named.insert(l);
            });
            nodes::binds(e, &mut |b| {
                named.insert(b.id);
            });
        });
        for l in named {
            let ty = self.locals.get(l).copied();
            if !quiet(ty.ok_or(InternalLinkError::UntypedLocal(l))?)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `cont` behind `params`, with other names for all that they bind.
    fn fresh(
        &mut self,
        mut params: Vec<CoreBind>,
        mut cont: CoreExpr,
    ) -> Result<(Vec<CoreBind>, CoreExpr), LinkError> {
        let mut names: BTreeMap<LocalId, LocalId> = BTreeMap::new();
        let mut joins: BTreeMap<JoinId, JoinId> = BTreeMap::new();
        for p in &mut params {
            self.bind(p, &mut names)?;
        }
        nodes::try_each(&mut cont, &mut |e| {
            if let CoreExpr::Join { id, .. } = e {
                let own = self.fresh_join()?;
                joins.insert(*id, own);
                *id = own;
            }
            let mut bound = Ok(());
            nodes::binds_mut(e, &mut |b| {
                if bound.is_ok() {
                    bound = self.bind(b, &mut names);
                }
            });
            bound
        })?;
        nodes::each(&mut cont, &mut |e| {
            nodes::rename(e, &|l| names.get(&l).copied().unwrap_or(l));
            if let CoreExpr::Jump { to, .. } = e
                && let Some(own) = joins.get(to)
            {
                *to = *own;
            }
        });
        Ok((params, cont))
    }

    fn bind(
        &mut self,
        bind: &mut CoreBind,
        names: &mut BTreeMap<LocalId, LocalId>,
    ) -> Result<(), LinkError> {
        let own = self.locals.push(bind.ty);
        let own = own.map_err(|_| LinkError::TooMany(Table::Locals))?;
        if let Some(levels) = self.within.get(&bind.id).cloned() {
            self.within.insert(own, levels);
        }
        names.insert(bind.id, own);
        bind.id = own;
        Ok(())
    }
}

#[cfg(test)]
mod tests;
