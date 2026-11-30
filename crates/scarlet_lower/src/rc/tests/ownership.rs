//! A checker of one counted function, for tests. It puts the function in a program of its
//! own and has [`verify`] check that. Then it checks what that does not know of: that each
//! value is where its type may be, and that what is joined into a string is of a type that
//! may be joined.
//!
//! `scarlet_vm`'s tests run it over every program in the repository, so it reads
//! `scarlet_ir` and nothing else.

use std::collections::BTreeMap;

use scarlet_ir::TypeId;
use scarlet_ir::core_ir::{
    Abi, Atom, Callee, CoreBind, CoreExpr, CoreFn, Counted, FuncIdx, JoinId, LocalId, LoweredFn,
    PrimOp, Program, Simplified, TypeNames, Use, VariantNames, VariantRef, verify,
};
use scarlet_ir::rty::{Prim, RTy, Repr, ResolvedPool};

type Expr = CoreExpr<Counted>;

/// Whether a function may set globals.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Body {
    Function,
    Toplevel,
}

/// How many fields each constructor of a type has, which is none when the type has
/// no constructors.
pub(crate) type Fields<'f> = &'f dyn Fn(TypeId) -> Vec<usize>;

/// Check `f`, or say what is wrong with it.
pub(crate) fn check(
    pool: &ResolvedPool,
    fields: Fields<'_>,
    f: &CoreFn<Counted>,
    body: Body,
) -> Result<(), String> {
    counts(pool, fields, f, body)?;
    types(pool, f)
}

/// Check the counts of `f` alone.
pub(crate) fn counts(
    pool: &ResolvedPool,
    fields: Fields<'_>,
    f: &CoreFn<Counted>,
    body: Body,
) -> Result<(), String> {
    let program = program(pool, fields, f.clone(), body);
    let checked = verify(&program).map(|_| ());
    checked.map_err(|why| why.wrong.to_string())
}

fn named(core: CoreFn<Counted>) -> LoweredFn {
    LoweredFn {
        module: "m".to_string(),
        name: "f".to_string(),
        core,
        simplified: Simplified::default(),
        holds: Default::default(),
        clone_of: None,
    }
}

/// A function of so many parameters that does nothing.
fn stub(params: usize, ty: RTy) -> LoweredFn {
    let ids = (0..).map(LocalId).take(params);
    named(CoreFn {
        params: ids.map(|id| CoreBind::new(id, ty)).collect(),
        body: CoreExpr::NoArm,
        ret_ty: ty,
    })
}

/// A program that has `f` and what it calls. The functions it calls by name do nothing, and
/// there is one for each number of arguments that one is called with.
pub(crate) fn program(
    pool: &ResolvedPool,
    fields: Fields<'_>,
    mut f: CoreFn<Counted>,
    body: Body,
) -> Program {
    let ty = f.ret_ty;
    let mut types = BTreeMap::new();
    f.body.for_each_variant(|v| {
        let variants = fields(v.type_id).into_iter().map(|n| VariantNames {
            name: "V".to_string(),
            fields: (0..n).map(|i| i.to_string()).collect(),
        });
        let names = TypeNames {
            name: "T".to_string(),
            variants: variants.collect(),
        };
        types.insert(v.type_id, names);
    });
    let own = f.params.len();
    let mut stubs: BTreeMap<(FuncIdx, usize), FuncIdx> = BTreeMap::new();
    let mut fns = vec![stub(0, ty)];
    let mut to = |func: FuncIdx, args: usize| {
        *stubs.entry((func, args)).or_insert_with(|| {
            fns.push(stub(args, ty));
            FuncIdx(u32::try_from(fns.len() - 1).unwrap())
        })
    };
    each(&mut f.body, &mut |e| {
        if let CoreExpr::Let {
            rhs: Atom::Closure { func_idx, .. },
            ..
        } = e
        {
            *func_idx = to(*func_idx, 0);
        }
        if let CoreExpr::Let {
            rhs: Atom::Call { callee, args },
            ..
        }
        | CoreExpr::TailCall { callee, args } = e
        {
            match callee {
                Callee::Known(func) => *func = to(*func, args.len()),
                Callee::Self_ if args.len() != own || body == Body::Toplevel => {
                    *callee = Callee::Known(to(FuncIdx(0), args.len()));
                }
                Callee::Self_ | Callee::Local(_) => {}
            }
        }
    });
    let top = match body {
        Body::Function => {
            fns[0] = named(f);
            stub(0, ty)
        }
        Body::Toplevel => named(f),
    };
    let some = VariantRef {
        type_id: TypeId(i32::MAX),
        variant_idx: 0,
    };
    Program {
        fns: fns.into_iter().collect(),
        consts: Vec::new(),
        inits: Vec::new(),
        toplevel: top,
        main: None,
        globals: 0,
        types,
        abi: Abi {
            some,
            none: some,
            ok: some,
            err: some,
            radix: None,
            io: None,
            json: None,
            http: None,
            address: None,
            net: None,
            tls: None,
        },
        pool: pool.clone(),
    }
}

/// Call `f` with every node of `e`.
pub(crate) fn each(e: &mut Expr, f: &mut impl FnMut(&mut Expr)) {
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        f(e);
        match e {
            CoreExpr::Let { body, .. }
            | CoreExpr::SetGlobal { body, .. }
            | CoreExpr::Drop { body, .. }
            | CoreExpr::Open { body, .. } => work.push(body),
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
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. } => {}
        }
    }
}

/// Call `f` with every node of `e` that something comes to.
fn each_reached<'e>(e: &'e Expr, f: &mut impl FnMut(&'e Expr)) {
    let mut conts: BTreeMap<JoinId, &Expr> = BTreeMap::new();
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        f(e);
        match e {
            CoreExpr::Let { body, .. }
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
            CoreExpr::NoArm | CoreExpr::Ret(_) | CoreExpr::TailCall { .. } => {}
        }
    }
}

/// Check that each value is where its type may be.
fn types(pool: &ResolvedPool, f: &CoreFn<Counted>) -> Result<(), String> {
    let mut walk = Types {
        pool,
        types: BTreeMap::new(),
        joins: BTreeMap::new(),
    };
    f.params.iter().for_each(|p| walk.bind(p));
    each_reached(&f.body, &mut |e| match e {
        CoreExpr::Let { bind, .. } => walk.bind(bind),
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
        | CoreExpr::TailCall { .. }
        | CoreExpr::Jump { .. } => {}
    });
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
            CoreExpr::Jump { to, args } => walk.jump(*to, args),
            CoreExpr::SetGlobal { .. }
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
