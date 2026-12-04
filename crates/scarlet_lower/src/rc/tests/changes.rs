//! Every change of one count in a function, for tests of the checker. `scarlet_vm`'s tests
//! make them too, so it reads `scarlet_ir` and nothing else.

use scarlet_ir::core_ir::{Atom, Callee, CoreExpr, CoreFn, Counted, LocalId, Pass, Use};

/// A place where a count is stated: an operand, and what its place does with it, or a drop.
enum Stated<'e> {
    Use(&'e mut Use),
    Drop(&'e mut Vec<LocalId>),
}

/// Call `f` with every such place in `e`, in an order that is always the same.
fn each_stated(e: &mut CoreExpr<Counted>, f: &mut impl FnMut(Stated<'_>)) {
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        match e {
            CoreExpr::Let { rhs, body, .. } => {
                let was = std::mem::replace(rhs, Atom::Nil);
                *rhs = was.map(|mut x| {
                    f(Stated::Use(&mut x));
                    x
                });
                work.push(body);
            }
            CoreExpr::LetParts {
                callee, args, body, ..
            } => {
                if let Callee::Local(x) = callee {
                    f(Stated::Use(x));
                }
                args.iter_mut().for_each(|x| f(Stated::Use(x)));
                work.push(body);
            }
            CoreExpr::SetGlobal { value, body, .. } => {
                f(Stated::Use(value));
                work.push(body);
            }
            CoreExpr::Join { cont, body, .. } => work.extend([&mut **cont, &mut **body]),
            CoreExpr::Drop { locals, body, .. } => {
                f(Stated::Drop(locals));
                work.push(body);
            }
            CoreExpr::Open { body, .. } => work.push(body),
            CoreExpr::Switch {
                scrut,
                cases,
                default,
            } => {
                f(Stated::Use(scrut));
                work.extend(cases.arms_mut());
                work.extend(default.as_deref_mut());
            }
            CoreExpr::If { cond, then, els } => {
                f(Stated::Use(cond));
                work.extend([&mut **then, &mut **els]);
            }
            CoreExpr::Probe {
                args, hit, miss, ..
            } => {
                args.iter_mut().for_each(|x| f(Stated::Use(x)));
                work.extend([&mut **hit, &mut **miss]);
            }
            CoreExpr::NoArm => {}
            CoreExpr::Ret(x) => f(Stated::Use(x)),
            CoreExpr::RetParts(xs) => xs.iter_mut().for_each(|x| f(Stated::Use(x))),
            CoreExpr::TailCall { callee, args } => {
                let mut one = |x: &mut Use| f(Stated::Use(x));
                if let Callee::Local(x) = callee {
                    one(x);
                }
                args.iter_mut().for_each(one);
            }
            CoreExpr::Jump { args, .. } => {
                args.iter_mut().for_each(|x| f(Stated::Use(x)));
            }
        }
    }
}

/// One change of one count.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Change {
    /// Put this mark in the place of another.
    Pass { was: Pass, is: Pass },
    /// Leave out the drop of the local at this place.
    Leave(usize),
    /// Drop the local at this place again, at once.
    Again(usize),
}

/// Make `change` at the place `at` of `f`.
pub(crate) fn change(f: &mut CoreFn<Counted>, at: usize, change: Change) {
    let mut n = 0;
    each_stated(&mut f.body, &mut |stated| {
        if n == at {
            match (stated, change) {
                (Stated::Use(x), Change::Pass { is, .. }) => x.pass = is,
                (Stated::Drop(locals), Change::Leave(i)) => {
                    locals.remove(i);
                }
                (Stated::Drop(locals), Change::Again(i)) => locals.insert(i, locals[i]),
                (Stated::Use(..), Change::Leave(_) | Change::Again(_))
                | (Stated::Drop(_), Change::Pass { .. }) => panic!("{change:?}"),
            }
        }
        n += 1;
    });
}

/// Every change of `f`, with the place and the local that it is of.
pub(crate) fn changes(f: &CoreFn<Counted>) -> Vec<(usize, LocalId, Change)> {
    let mut f = f.clone();
    let (mut all, mut n) = (Vec::new(), 0);
    each_stated(&mut f.body, &mut |stated| {
        match stated {
            Stated::Use(x) => {
                let others = [Pass::Lend, Pass::Give, Pass::Copy, Pass::Part].into_iter();
                let (was, l) = (x.pass, x.local);
                let others = others.filter(|pass| *pass != was);
                all.extend(others.map(|is| (n, l, Change::Pass { was, is })));
            }
            Stated::Drop(locals) => {
                for (i, l) in locals.iter().enumerate() {
                    all.extend([(n, *l, Change::Leave(i)), (n, *l, Change::Again(i))]);
                }
            }
        }
        n += 1;
    });
    all
}
