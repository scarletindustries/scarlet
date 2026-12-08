//! Ints that are put behind a binary.
//!
//! `<<acc:binary, n:8>>` makes a binary of `n` and joins the two. When nothing else reads that binary it
//! need not be made, and the two operations are one, [`PrimOp::BinaryAppendInt`]. With more than two
//! parts they are left as they are, because `acc` would be copied more than once where something
//! else holds it.

use std::collections::BTreeMap;

use super::{Atom, CoreExpr, LocalId, PrimOp, nodes};

/// Put each Int of `body` that can be behind its binary.
pub(crate) fn ints(body: &mut CoreExpr) {
    // How often each binary that is made of an Int is read.
    let mut read: BTreeMap<LocalId, u32> = BTreeMap::new();
    nodes::each_ref(body, &mut |e| {
        if let CoreExpr::Let { bind, rhs, .. } = e
            && is(rhs, PrimOp::BinaryFromInt)
        {
            read.insert(bind.id, 0);
        }
    });
    if read.is_empty() {
        return;
    }
    nodes::each_ref(body, &mut |e| {
        nodes::reads(e, &mut |l| {
            if let Some(n) = read.get_mut(&l) {
                *n = n.saturating_add(1);
            }
        });
    });
    nodes::each(body, &mut |e| {
        let CoreExpr::Let { bind, rhs, body } = e else {
            return;
        };
        let (made, once) = (bind.id, read.get(&bind.id) == Some(&1));
        let Atom::PrimOp { args: int, .. } = rhs else {
            return;
        };
        if once
            && let [n, width] = *int.as_slice()
            && let CoreExpr::Let { rhs: next, .. } = &mut **body
            && let Atom::PrimOp { args: parts, .. } = &*next
            && is(next, PrimOp::BinaryConcatMany)
            && let [first, last] = *parts.as_slice()
            && last == made
        {
            *next = Atom::prim(PrimOp::BinaryAppendInt, vec![first, n, width]);
            *e = std::mem::replace(&mut **body, CoreExpr::NoArm);
        }
    });
}

fn is(rhs: &Atom, of: PrimOp) -> bool {
    matches!(rhs, Atom::PrimOp { op, .. } if *op == of)
}

#[cfg(test)]
mod tests;
