//! Loops over an array that is written out in the caller.
//!
//! `array::fold([a, b, c], 0, fn(s, x) s + x)` makes an array to take it apart again, an element a
//! turn. The caller knows the elements, so [`crate::inline`] puts the body of the loop there
//! instead, and once more where that goes round. The simplifier knows the first element and the
//! array of the others, and behind the last it knows that there is none. Then nothing reads the
//! array, and it is not made.

use std::collections::BTreeMap;

use scarlet_ir::core_ir::{FuncIdx, Load, LocalId, ProbeOp};

use crate::nodes::{each_ref, is_self, reads};
use crate::{Atom, CoreExpr, CoreFn};

/// The most elements of an array that is known by them.
pub(crate) const LISTED: usize = 8;

/// The most in a function that may be called again before it is done. The frame holds those that
/// are left where an array would, and there may be a great many frames.
pub(crate) const LISTED_DEEP: usize = 4;

/// The most nodes that loops put in one function.
pub(crate) const UNROLLED: u32 = 200;

/// How a loop takes one element off an array for each turn.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Walk {
    /// The parameter that the array is.
    pub at: usize,
    /// The others that are of the type of what it gives.
    pub like_result: Vec<usize>,
}

/// How `f`, which is `this`, walks an array, when it is a loop that does nothing else
/// with the array and goes round in one place.
pub(crate) fn walk(f: &CoreFn, this: FuncIdx) -> Option<Walk> {
    let mut times: BTreeMap<LocalId, u32> = BTreeMap::new();
    // What is left of each array behind its first element.
    let mut left: BTreeMap<LocalId, LocalId> = BTreeMap::new();
    let mut round: Option<&[LocalId]> = None;
    let mut is_loop = true;
    each_ref(&f.body, &mut |e| {
        reads(e, &mut |l| {
            let n = times.entry(l).or_default();
            *n = n.saturating_add(1);
        });
        if let CoreExpr::Probe {
            op: ProbeOp::ArrayUncons,
            args,
            binds,
            ..
        } = e
            && let ([of], [_, Some(rest)]) = (args.as_slice(), binds.as_slice())
        {
            left.insert(rest.id, *of);
        } else if let CoreExpr::TailCall { callee, args } = e
            && is_self(*callee, this)
        {
            is_loop &= round.replace(args).is_none();
        } else if let CoreExpr::Let { rhs, .. } = e {
            is_loop &= !names(rhs, this);
        }
    });
    let once = |l: LocalId| times.get(&l) == Some(&1);
    let round = round.filter(|_| is_loop)?;
    let mut params = f.params.iter().zip(round);
    let at = params.position(|(p, l)| once(p.id) && once(*l) && left.get(l) == Some(&p.id))?;
    let others = f.params.iter().enumerate().filter(|(i, _)| *i != at);
    let like_result = others.filter(|(_, p)| p.ty == f.ret_ty);
    let like_result = like_result.map(|(i, _)| i).collect();
    Some(Walk { at, like_result })
}

/// Whether `rhs` names the function `this` that it is in, or reads the closure that runs.
fn names(rhs: &Atom, this: FuncIdx) -> bool {
    match rhs {
        Atom::Call { callee, .. } => is_self(*callee, this),
        Atom::Closure { func_idx, .. } => *func_idx == this,
        Atom::Load(Load::SelfClosure | Load::Capture(_)) => true,
        Atom::Load(Load::Global(_))
        | Atom::Local(_)
        | Atom::Const(_)
        | Atom::Nil
        | Atom::Bool(_)
        | Atom::Ctor { .. }
        | Atom::Update { .. }
        | Atom::PrimOp { .. }
        | Atom::Intrinsic { .. } => false,
    }
}

#[cfg(test)]
mod tests;
