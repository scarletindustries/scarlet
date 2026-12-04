//! A check, for tests, that each value of a counted function is where its type may be, and that
//! what is joined into a string is of a type that may be joined.
//!
//! `scarlet_vm`'s tests run it over every program in the repository, so it reads
//! `scarlet_ir` and nothing else.

use std::collections::BTreeMap;

use scarlet_ir::core_ir::{
    Atom, CoreBind, CoreExpr, CoreFn, Counted, JoinId, LocalId, PrimOp, Results, Use,
};
use scarlet_ir::rty::{Prim, RTy, Repr, ResolvedPool};

type Expr = CoreExpr<Counted>;

/// Call `f` with every node of `e` that something comes to.
fn each_reached<'e>(e: &'e Expr, f: &mut impl FnMut(&'e Expr)) {
    let mut conts: BTreeMap<JoinId, &Expr> = BTreeMap::new();
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        f(e);
        match e {
            CoreExpr::Let { body, .. }
            | CoreExpr::LetParts { body, .. }
            | CoreExpr::SetGlobal { body, .. }
            | CoreExpr::Drop { body, .. }
            | CoreExpr::Open { body, .. } => work.push(body),
            CoreExpr::Join { id, cont, body, .. } => {
                conts.insert(*id, cont);
                work.push(body);
            }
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
            CoreExpr::Jump { to, .. } => work.extend(conts.remove(to)),
            CoreExpr::NoArm
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. } => {}
        }
    }
}

/// Check that each value is where its type may be.
pub(crate) fn types(pool: &ResolvedPool, f: &CoreFn<Counted>) -> Result<(), String> {
    let mut walk = Types {
        pool,
        types: BTreeMap::new(),
        joins: BTreeMap::new(),
    };
    f.params.iter().for_each(|p| walk.bind(p));
    each_reached(&f.body, &mut |e| match e {
        CoreExpr::Let { bind, .. } => walk.bind(bind),
        CoreExpr::LetParts { binds, .. } => binds.iter().for_each(|b| walk.bind(b)),
        CoreExpr::Join { id, params, .. } => {
            params.iter().for_each(|p| walk.bind(p));
            walk.joins
                .insert(*id, params.iter().map(|p| p.ty).collect());
        }
        CoreExpr::Probe { binds, .. } => binds.iter().flatten().for_each(|b| walk.bind(b)),
        CoreExpr::Open { fields, .. } => fields.iter().for_each(|(_, b)| walk.bind(b)),
        CoreExpr::SetGlobal { .. }
        | CoreExpr::Drop { .. }
        | CoreExpr::Switch { .. }
        | CoreExpr::If { .. }
        | CoreExpr::NoArm
        | CoreExpr::Ret(_)
        | CoreExpr::RetParts(_)
        | CoreExpr::TailCall { .. }
        | CoreExpr::Jump { .. } => {}
    });
    let parts = match &f.results {
        Results::One => Vec::new(),
        Results::Parts(parts) => parts.clone(),
    };
    let mut wrong = Ok(());
    each_reached(&f.body, &mut |e| {
        let fits = match e {
            CoreExpr::Let { bind, rhs, .. } => walk.joined(bind, rhs),
            CoreExpr::Ret(value) => match walk.stands_for(value.local, f.ret_ty) {
                true => Ok(()),
                false => Err(format!(
                    "{} is returned and is of another type",
                    value.local
                )),
            },
            CoreExpr::RetParts(values) if values.len() == parts.len() => {
                let wrong = values
                    .iter()
                    .zip(&parts)
                    .find(|(x, ty)| !walk.stands_for(x.local, **ty));
                match wrong {
                    None => Ok(()),
                    Some((x, _)) => {
                        Err(format!("{} is given back and is of another type", x.local))
                    }
                }
            }
            CoreExpr::RetParts(_) => Err("other parts are given back than there are".to_string()),
            CoreExpr::Jump { to, args } => walk.jump(*to, args),
            CoreExpr::SetGlobal { .. }
            | CoreExpr::LetParts { .. }
            | CoreExpr::Join { .. }
            | CoreExpr::Drop { .. }
            | CoreExpr::Open { .. }
            | CoreExpr::Switch { .. }
            | CoreExpr::If { .. }
            | CoreExpr::Probe { .. }
            | CoreExpr::NoArm
            | CoreExpr::TailCall { .. } => Ok(()),
        };
        if wrong.is_ok() {
            wrong = fits;
        }
    });
    wrong
}

struct Types<'p> {
    pool: &'p ResolvedPool,
    types: BTreeMap<LocalId, RTy>,
    joins: BTreeMap<JoinId, Vec<RTy>>,
}

impl Types<'_> {
    fn bind(&mut self, b: &CoreBind) {
        self.types.insert(b.id, b.ty);
    }

    /// Whether `l` may be where a value of type `ty` is.
    fn stands_for(&self, l: LocalId, ty: RTy) -> bool {
        let of = self.types.get(&l);
        of.is_some_and(|of| self.pool.stands_for(*of, ty) == Ok(true))
    }

    fn jump(&self, to: JoinId, args: &[Use]) -> Result<(), String> {
        let params = self.joins.get(&to).into_iter().flatten();
        let mut pairs = args.iter().zip(params);
        match pairs.all(|(x, param)| self.stands_for(x.local, *param)) {
            true => Ok(()),
            false => Err(format!("{to} is given other arguments than it takes")),
        }
    }

    fn prim(&self, l: LocalId) -> Option<Prim> {
        let ty = self.types.get(&l)?;
        self.pool.prim_of(*ty).ok().flatten()
    }

    /// Whether `rhs`, when it is a string that is joined, is joined of what it may be.
    fn joined(&self, bind: &CoreBind, rhs: &Atom<Counted>) -> Result<(), String> {
        let Atom::PrimOp { op, args } = rhs else {
            return Ok(());
        };
        let string = |l| self.prim(l) == Some(Prim::String);
        let word = |l: LocalId| {
            let ty = self.types.get(&l);
            ty.is_some_and(|ty| self.pool.repr(*ty) == Ok(Repr::Word))
        };
        let fits = if *op == PrimOp::StringConcat {
            string(bind.id) && args.len() == 2 && args.iter().all(|x| string(x.local))
        } else if *op == PrimOp::StringConcatMany {
            let part = |x: &Use| self.prim(x.local).is_some() || word(x.local);
            string(bind.id) && args.iter().all(part)
        } else {
            return Ok(());
        };
        match fits {
            true => Ok(()),
            false => Err(format!("{} is joined of what it may not be", bind.id)),
        }
    }
}
