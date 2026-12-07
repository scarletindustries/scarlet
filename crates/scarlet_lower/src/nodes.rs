//! Going over the nodes of a raw body.

use super::{Callee, CoreBind, CoreExpr, FuncIdx, LocalId};
use crate::program::LinkError;

/// Call `f` with each node of `e`, the outer first. What `f` leaves in a node's place is gone
/// into. The nodes are walked in a loop, so a long spine costs no stack.
pub(crate) fn each(e: &mut CoreExpr, f: &mut impl FnMut(&mut CoreExpr)) {
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        f(e);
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
}

/// [`each`], where `f` may fail. Nothing more is done then.
pub(crate) fn try_each(
    e: &mut CoreExpr,
    f: &mut impl FnMut(&mut CoreExpr) -> Result<(), LinkError>,
) -> Result<(), LinkError> {
    let mut done = Ok(());
    each(e, &mut |e| {
        if done.is_ok() {
            done = f(e);
        }
    });
    done
}

/// [`each`], to look at.
pub(crate) fn each_ref<'e>(e: &'e CoreExpr, f: &mut impl FnMut(&'e CoreExpr)) {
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
pub(crate) fn reads(e: &CoreExpr, f: &mut impl FnMut(LocalId)) {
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
pub(crate) fn rename(e: &mut CoreExpr, f: &impl Fn(LocalId) -> LocalId) {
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

/// Call `f` with each local that the node `e` binds, but for what is behind it.
pub(crate) fn binds(e: &CoreExpr, f: &mut impl FnMut(&CoreBind)) {
    match e {
        CoreExpr::Let { bind, .. } => f(bind),
        CoreExpr::LetParts { binds: all, .. } | CoreExpr::Join { params: all, .. } => {
            all.iter().for_each(f);
        }
        CoreExpr::Probe { binds, .. } => binds.iter().flatten().for_each(f),
        CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
        CoreExpr::SetGlobal { .. }
        | CoreExpr::Switch { .. }
        | CoreExpr::If { .. }
        | CoreExpr::NoArm
        | CoreExpr::Ret(_)
        | CoreExpr::RetParts(_)
        | CoreExpr::TailCall { .. }
        | CoreExpr::Jump { .. } => {}
    }
}

/// [`binds`], to change.
pub(crate) fn binds_mut(e: &mut CoreExpr, f: &mut impl FnMut(&mut CoreBind)) {
    match e {
        CoreExpr::Let { bind, .. } => f(bind),
        CoreExpr::LetParts { binds: all, .. } | CoreExpr::Join { params: all, .. } => {
            all.iter_mut().for_each(f);
        }
        CoreExpr::Probe { binds, .. } => binds.iter_mut().flatten().for_each(f),
        CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
        CoreExpr::SetGlobal { .. }
        | CoreExpr::Switch { .. }
        | CoreExpr::If { .. }
        | CoreExpr::NoArm
        | CoreExpr::Ret(_)
        | CoreExpr::RetParts(_)
        | CoreExpr::TailCall { .. }
        | CoreExpr::Jump { .. } => {}
    }
}

/// Whether a call of `callee` in the function `this` is one of itself.
pub(crate) fn is_self(callee: Callee, this: FuncIdx) -> bool {
    match callee {
        Callee::Self_ => true,
        Callee::Known(f) => f == this,
        Callee::Local(_) => false,
    }
}
