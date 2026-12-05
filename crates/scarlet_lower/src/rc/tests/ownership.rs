//! A checker of one counted function, for tests. It puts the function in a program of its
//! own and has [`verify`] check that. Then it checks what that does not know of, in [`types`].

use std::collections::BTreeMap;

use super::types::types;
use scarlet_ir::TypeId;
use scarlet_ir::core_ir::{
    Abi, Atom, Callee, CoreBind, CoreExpr, CoreFn, Counted, FuncIdx, LocalId, LoweredFn, Origin,
    Program, Simplified, TypeNames, VariantNames, VariantRef, verify,
};
use scarlet_ir::rty::{RTy, ResolvedPool};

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

pub(crate) fn named(core: CoreFn<Counted>) -> LoweredFn {
    LoweredFn {
        module: "m".to_string(),
        name: "f".to_string(),
        core,
        simplified: Simplified::default(),
        holds: Default::default(),
        origin: Origin::Source,
        within: Default::default(),
        borrows: None,
    }
}

/// A function of so many parameters that does nothing.
pub(crate) fn stub(params: usize, ty: RTy) -> LoweredFn {
    let ids = (0..).map(LocalId).take(params);
    named(CoreFn {
        params: ids.map(|id| CoreBind::new(id, ty)).collect(),
        body: CoreExpr::NoArm,
        ret_ty: ty,
        results: crate::Results::One,
    })
}

/// A program that has `f` and what it calls. The functions it calls by name do nothing, and
/// there is one for each number of arguments that one is called with.
fn program(pool: &ResolvedPool, fields: Fields<'_>, mut f: CoreFn<Counted>, body: Body) -> Program {
    let ty = f.ret_ty;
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
    whole(pool, fields, fns, top)
}

/// The program of `fns`, which call one another, and a toplevel.
pub(crate) fn whole(
    pool: &ResolvedPool,
    fields: Fields<'_>,
    fns: Vec<LoweredFn>,
    toplevel: LoweredFn,
) -> Program {
    let mut types = BTreeMap::new();
    for f in fns.iter().chain([&toplevel]) {
        f.core.body.for_each_variant(|v| {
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
    }
    let some = VariantRef {
        type_id: TypeId(i32::MAX),
        variant_idx: 0,
    };
    Program {
        fns: fns.into_iter().collect(),
        consts: Vec::new(),
        inits: Vec::new(),
        toplevel,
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
            | CoreExpr::LetParts { body, .. }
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
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. } => {}
        }
    }
}
