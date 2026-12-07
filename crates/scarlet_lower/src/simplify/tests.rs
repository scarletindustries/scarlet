use super::tree::{Apart, Boxes};
use super::*;
use crate::testkit::count_alone;
use crate::testkit::{
    bind, bound, func, iff, join, jump, local, ownership, probe, ret, switch_on, tail_call, vref,
};
use crate::{
    Atom, Callee, CaptureIdx, Cases, Const, ConstId, CoreFn, Counted, FloatKey, FuncIdx,
    GlobalSlot, Level, Load, PrimOp, ProbeOp, VariantRef,
};
use scarlet_ir::TypeId;
use scarlet_ir::rty::{PrimIds, Repr};

mod inlined;
mod programs;
mod random;

/// For a test in which nothing shows when a value ends.
const QUIET: &dyn Fn(RTy) -> Result<bool, InternalLinkError> = &|_| Ok(true);

/// Simplify `f` with what `host` gives, and give `each` the function after each walk over
/// it, with the type of every local.
fn walks(
    around: Around<'_>,
    consts: &mut Consts,
    f: &mut Lowered,
    body: Body,
    host: Option<Host<'_>>,
    each: &mut impl FnMut(&CoreFn, &TiVec<LocalId, RTy>),
) -> Done {
    let (params, ret_ty) = (f.core.params.clone(), f.core.ret_ty);
    let mut simplifier = Simplifier::new(around, consts, f, body, host).expect("it is well made");
    for _ in 0..WALKS {
        let more = simplifier.walk().expect("it is well made");
        let body = simplifier.body.take().expr(&mut Boxes::default());
        simplifier.body = Block::of(body.clone(), &mut Apart::default()).expect("it has no drops");
        let params = params.clone();
        let core = CoreFn {
            params,
            body,
            ret_ty,
            results: crate::Results::One,
        };
        each(&core, simplifier.cx.locals);
        if !more {
            break;
        }
    }
    let Cx { done, host, .. } = simplifier.cx;
    let has = host.map(Host::has).unwrap_or_default();
    f.core.body = simplifier.body.expr(&mut simplifier.boxes);
    Done { rules: done, has }
}

const INT: RTy = RTy(0);
const FLOAT: RTy = RTy(1);
const BOOL: RTy = RTy(2);
/// A type whose values may be anything.
const ANY: RTy = RTy(3);
/// One with the constructors of [`SHAPE`].
const V: RTy = RTy(4);
/// The same constructors, as another type.
const V2: RTy = RTy(5);
/// One with a constructor of two fields and no other.
const S: RTy = RTy(6);
const PAIR: RTy = RTy(7);
const TRIPLE: RTy = RTy(8);
const BITS: RTy = RTy(9);
const STRING: RTy = RTy(10);
/// Another with one constructor of two fields, and one with many of none.
const S2: RTy = RTy(11);
const MANY: RTy = RTy(12);
/// One with a constructor of forty fields.
const WIDE: RTy = RTy(13);
/// A type variable.
const VAR: RTy = RTy(14);
/// A function of an Int.
const FUN: RTy = RTy(15);
/// Another type variable.
const VAR2: RTy = RTy(16);
/// A function of a value of a type variable and an Int, that gives one of the first.
const OF_VAR: RTy = RTy(17);
/// One more type variable, and a function of one of them.
const VAR3: RTy = RTy(18);
const OF_VAR3: RTy = RTy(19);
/// A function of an Int that gives a value of a type variable.
const TO_VAR: RTy = RTy(20);

const OF_V: TypeId = TypeId(20);
const OF_S: TypeId = TypeId(21);
const OF_S2: TypeId = TypeId(22);
const OF_MANY: TypeId = TypeId(23);
const OF_WIDE: TypeId = TypeId(24);

/// How many fields the constructors of [`V`] have.
const SHAPE: [usize; 4] = [3, 0, 2, 0];

fn pool() -> ResolvedPool {
    let prims = PrimIds {
        int: TypeId(1),
        float: TypeId(2),
        string: TypeId(3),
        array: TypeId(4),
    };
    let mut p = ResolvedPool::new(prims);
    let mut con = |id, repr| p.mk_con(id, repr, &[]).expect("there is room");
    let all = [
        con(prims.int, Repr::Counted),
        con(prims.float, Repr::Word),
        con(TypeId(10), Repr::Word),
        con(TypeId(11), Repr::Counted),
        con(OF_V, Repr::Counted),
        con(OF_V, Repr::Counted),
        con(OF_S, Repr::Counted),
    ];
    assert_eq!(all, [INT, FLOAT, BOOL, ANY, V, V2, S]);
    assert_eq!(p.mk_tuple(&[INT, ANY]), Ok(PAIR));
    assert_eq!(p.mk_tuple(&[INT, BOOL, ANY]), Ok(TRIPLE));
    assert_eq!(p.mk_con(TypeId(12), Repr::Counted, &[]), Ok(BITS));
    assert_eq!(p.mk_con(prims.string, Repr::Counted, &[]), Ok(STRING));
    assert_eq!(p.mk_con(OF_S2, Repr::Counted, &[]), Ok(S2));
    assert_eq!(p.mk_con(OF_MANY, Repr::Word, &[]), Ok(MANY));
    assert_eq!(p.mk_con(OF_WIDE, Repr::Counted, &[]), Ok(WIDE));
    assert_eq!(p.mk_bound(0), Ok(VAR));
    assert_eq!(p.mk_fun(&[INT], ANY), Ok(FUN));
    assert_eq!(p.mk_bound(1), Ok(VAR2));
    assert_eq!(p.mk_fun(&[VAR, INT], VAR), Ok(OF_VAR));
    assert_eq!(p.mk_bound(2), Ok(VAR3));
    assert_eq!(p.mk_fun(&[VAR3, INT], VAR3), Ok(OF_VAR3));
    assert_eq!(p.mk_fun(&[INT], VAR), Ok(TO_VAR));
    p
}

fn shapes() -> Shapes {
    Shapes::new([
        (OF_V, SHAPE.to_vec()),
        (OF_S, vec![2]),
        (OF_S2, vec![2]),
        (OF_MANY, vec![0; 70]),
        (OF_WIDE, vec![40]),
    ])
}

fn fields(ty: TypeId) -> Vec<usize> {
    match ty {
        OF_V => SHAPE.to_vec(),
        OF_S | OF_S2 => vec![2],
        OF_MANY => vec![0; 70],
        OF_WIDE => vec![40],
        _ => Vec::new(),
    }
}

fn v(i: u16) -> VariantRef {
    vref(OF_V.0, i)
}

fn s() -> VariantRef {
    vref(OF_S.0, 0)
}

fn wide() -> VariantRef {
    vref(OF_WIDE.0, 0)
}

fn locals(of: &[u32]) -> Vec<LocalId> {
    of.iter().copied().map(LocalId).collect()
}

fn made(variant: VariantRef, of: &[u32]) -> Atom {
    Atom::Ctor {
        variant,
        fields: locals(of),
    }
}

fn update(base: u32, variant: VariantRef, sets: &[(u16, u32)]) -> Atom {
    Atom::Update {
        base: LocalId(base),
        variant,
        sets: sets.iter().map(|(i, l)| (*i, LocalId(*l))).collect(),
    }
}

fn prim(op: PrimOp, of: &[u32]) -> Atom {
    Atom::prim(op, locals(of))
}

fn tuple(of: &[u32]) -> Atom {
    prim(PrimOp::MakeTuple, of)
}

fn part(of: u32, i: u16) -> Atom {
    prim(PrimOp::Field(i), &[of])
}

fn elem(of: u32, i: u16) -> Atom {
    prim(PrimOp::TupleField(i), &[of])
}

fn call(f: u32, of: &[u32]) -> Atom {
    Atom::Call {
        callee: Callee::Known(FuncIdx(f)),
        args: locals(of),
    }
}

fn switch(scrut: u32, arms: Vec<(Vec<u16>, CoreExpr)>, default: Option<CoreExpr>) -> CoreExpr {
    let cases = Cases::Variant { ty: OF_V, arms };
    switch_on(scrut, cases, default)
}

/// Every local of `lets` bound in order, in front of `end`.
fn all(lets: Vec<(u32, RTy, Atom)>, end: CoreExpr) -> CoreExpr {
    let lets = lets.into_iter().rev();
    lets.fold(end, |rest, (id, ty, rhs)| bound(bind(id, ty), rhs, rest))
}

/// What the tests' constants are: the number of each is its place.
fn consts() -> Consts {
    let mut consts = Consts::default();
    for c in [
        Const::Int(0),
        Const::Int(1),
        Const::Int(8),
        Const::Float(0.0),
        Const::String("ab".into()),
        Const::Int(i64::MIN),
        Const::Int(1 << 50),
        Const::Int(i64::MAX),
        Const::String("x".repeat(512)),
        Const::String("x".repeat(513)),
        Const::String("y".repeat(256)),
        Const::String("z".repeat(257)),
        Const::Float(-0.0),
    ] {
        consts.add(c).expect("there is room");
    }
    consts
}

fn constant(i: u32) -> Atom {
    Atom::Const(ConstId(i))
}

/// `f` with the type of every local in it, and how many joins there are.
fn lowered(core: CoreFn) -> Lowered {
    let mut types: Vec<RTy> = Vec::new();
    let mut joins = 0;
    let mut note = |b: &CoreBind| {
        let i = b.id.index();
        if types.len() <= i {
            types.resize(i + 1, core.ret_ty);
        }
        types[i] = b.ty;
    };
    core.params.iter().for_each(&mut note);
    let mut work = vec![&core.body];
    while let Some(e) = work.pop() {
        match e {
            CoreExpr::Let { bind, body, .. } => {
                note(bind);
                work.push(body);
            }
            CoreExpr::SetGlobal { body, .. }
            | CoreExpr::LetParts { body, .. }
            | CoreExpr::Drop { body, .. }
            | CoreExpr::Open { body, .. } => work.push(body),
            CoreExpr::Join {
                id,
                params,
                cont,
                body,
            } => {
                joins = joins.max(id.0 + 1);
                params.iter().for_each(&mut note);
                work.extend([&**cont, &**body]);
            }
            CoreExpr::Switch { cases, default, .. } => {
                work.extend(cases.arms());
                work.extend(default.as_deref());
            }
            CoreExpr::If {
                then: a, els: b, ..
            } => work.extend([&**a, &**b]),
            CoreExpr::Probe {
                binds, hit, miss, ..
            } => {
                binds.iter().flatten().for_each(&mut note);
                work.extend([&**hit, &**miss]);
            }
            CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. }
            | CoreExpr::NoArm => {}
        }
    }
    Lowered {
        core,
        locals: types.into_iter().collect(),
        joins,
        walked_back: false,
        within: Default::default(),
    }
}

/// `core` with its counts, which have to pass the checker.
fn counted(
    pool: &ResolvedPool,
    locals: &TiVec<LocalId, RTy>,
    core: &CoreFn,
    body: Body,
) -> CoreFn<Counted> {
    let reached = core.body.always_reached();
    let core = core.clone();
    let core = count_alone(pool, &shapes(), locals, &reached, core);
    let core = core.expect("it is well made");
    let body = match body {
        Body::Function | Body::Settled => ownership::Body::Function,
        Body::Toplevel => ownership::Body::Toplevel,
    };
    let checked = ownership::check(pool, &fields, &core, body);
    assert_eq!(checked, Ok(()), "{core}");
    core
}

struct Simple {
    core: CoreFn,
    consts: Consts,
    done: Simplified,
}

fn simple_as(core: CoreFn, body: Body) -> Simple {
    let (pool, shapes, mut consts) = (pool(), shapes(), consts());
    let around = Around {
        pool: &pool,
        shapes: &shapes,
        quiet: QUIET,
    };
    let mut f = lowered(core);
    let mut check = |core: &CoreFn, locals: &TiVec<LocalId, RTy>| {
        counted(&pool, locals, core, body);
    };
    let done = walks(around, &mut consts, &mut f, body, None, &mut check).rules;
    let core = f.core;
    Simple { core, consts, done }
}

/// A function of `params` that does `body`, simplified.
fn simple(params: &[(u32, RTy)], body: CoreExpr, ret_ty: RTy) -> Simple {
    let params = params.iter().map(|(id, ty)| bind(*id, *ty)).collect();
    simple_as(func(params, body, ret_ty), Body::Function)
}

/// What it became, as the lines it prints, without the types.
fn lines(of: &Simple) -> Vec<String> {
    let text = of.core.body.to_string();
    let untyped = |l: &str| {
        let words = l.trim_end().split(' ').map(|word| {
            let mut out = String::new();
            let mut rest = word;
            while let Some((head, ty)) = rest.split_once(':') {
                out.push_str(head);
                let tail = ty.trim_start_matches(char::is_numeric);
                if tail.len() == ty.len() {
                    out.push(':');
                }
                rest = tail;
            }
            out + rest
        });
        words.collect::<Vec<_>>().join(" ")
    };
    text.lines().map(untyped).collect()
}

#[test]
fn a_copy_is_the_local_it_is_of_when_their_types_are_the_same() {
    let body = all(
        vec![
            (1, ANY, Atom::Local(local(0))),
            (2, ANY, Atom::Local(local(1))),
            (3, ANY, call(0, &[2, 1])),
        ],
        ret(3),
    );
    let got = simple(&[(0, ANY)], body, ANY);
    assert_eq!(lines(&got), ["let %3 = call fn#0(%0, %0)", "ret %3"]);
    assert_eq!(got.done.to_string(), "copy 2");
    // A value of one type is another local than the same one of another, unless nothing
    // is known of the other, or what is known of both is the same.
    for (ty, as_is, same) in [
        (V, S2, false),
        (V, V2, true),
        (V, VAR, true),
        (VAR, V, false),
    ] {
        let body = all(
            vec![(1, as_is, Atom::Local(local(0))), (2, ANY, call(0, &[1]))],
            ret(2),
        );
        let got = simple(&[(0, ty)], body, ANY);
        let (want, done) = match same {
            true => (vec!["let %2 = call fn#0(%0)", "ret %2"], "copy 1"),
            false => (
                vec!["let %1 = %0", "let %2 = call fn#0(%1)", "ret %2"],
                "nothing",
            ),
        };
        assert_eq!(lines(&got), want);
        assert_eq!(got.done.to_string(), done);
    }
}

#[test]
fn a_part_is_what_its_value_was_made_of() {
    let body = all(
        vec![
            (2, PAIR, tuple(&[0, 1])),
            (3, S, made(s(), &[0, 1])),
            (4, INT, elem(2, 0)),
            (5, ANY, part(3, 1)),
            (6, ANY, call(0, &[4, 5])),
        ],
        ret(6),
    );
    let got = simple(&[(0, INT), (1, ANY)], body, ANY);
    assert_eq!(lines(&got), ["let %6 = call fn#0(%0, %1)", "ret %6"]);
    assert_eq!(got.done.to_string(), "known part 2, dead 2");
    // One that is read as another type keeps that.
    let body = all(
        vec![
            (1, S, made(s(), &[0, 0])),
            (2, S2, part(1, 1)),
            (3, ANY, call(0, &[2])),
        ],
        ret(3),
    );
    let got = simple(&[(0, V)], body, ANY);
    let want = ["let %2 = %0", "let %3 = call fn#0(%2)", "ret %3"];
    assert_eq!(lines(&got), want);
}

/// A part that an update sets is what it was set to. One that it keeps is read where the
/// base was read, and nothing new is read of the base, which it may take over.
#[test]
fn a_part_of_an_update_is_never_read_of_its_base() {
    let body = |first: bool| {
        let read = match first {
            true => vec![(9, ANY, part(0, 1)), (8, ANY, call(2, &[9]))],
            false => vec![],
        };
        let rest = [
            (2, S, update(0, s(), &[(0, 1)])),
            (3, ANY, call(0, &[2])),
            (4, INT, part(2, 0)),
            (5, ANY, part(2, 1)),
            (6, ANY, call(1, &[3, 4, 5])),
        ];
        let lets = read.into_iter().chain(rest).collect();
        all(lets, ret(6))
    };
    let got = simple(&[(0, S), (1, INT)], body(false), ANY);
    let want = [
        "let %2 = update 21.0(..%0, 0: %1)",
        "let %3 = call fn#0(%2)",
        "let %5 = Field(1)(%2)",
        "let %6 = call fn#1(%3, %1, %5)",
        "ret %6",
    ];
    assert_eq!(lines(&got), want);
    assert_eq!(got.done.to_string(), "known part 1");
    let got = simple(&[(0, S), (1, INT)], body(true), ANY);
    let want = [
        "let %9 = Field(1)(%0)",
        "let %8 = call fn#2(%9)",
        "let %2 = update 21.0(..%0, 0: %1)",
        "let %3 = call fn#0(%2)",
        "let %6 = call fn#1(%3, %1, %9)",
        "ret %6",
    ];
    assert_eq!(lines(&got), want);
    assert_eq!(got.done.to_string(), "known part 2");
}

/// What makes no cell and is the same each time is worked out once: a part, a Float
/// operation, a length, a capture, a global. So is what makes none but a big Int.
#[test]
fn what_makes_no_cell_is_worked_out_once() {
    let capture = Atom::Load(Load::Capture(CaptureIdx(0)));
    let global = Atom::Load(Load::Global(GlobalSlot(3)));
    for (once, ty, args) in [
        (part(0, 1), ANY, true),
        (elem(1, 0), INT, true),
        (prim(PrimOp::FloatMul, &[2, 2]), FLOAT, true),
        (prim(PrimOp::FloatNeg, &[2]), FLOAT, true),
        (prim(PrimOp::ArrayLen, &[3]), INT, true),
        (capture, ANY, true),
        (global, ANY, true),
        (prim(PrimOp::IntAdd, &[4, 4]), INT, true),
        (prim(PrimOp::IntSub, &[4, 5]), INT, true),
        (prim(PrimOp::IntMul, &[4, 5]), INT, true),
        (prim(PrimOp::IntDiv, &[4, 5]), INT, true),
        (prim(PrimOp::IntRem, &[4, 5]), INT, true),
        (prim(PrimOp::IntNeg, &[4]), INT, true),
        (prim(PrimOp::Add, &[4, 4]), INT, false),
        (prim(PrimOp::IntLt, &[4, 5]), BOOL, false),
        (prim(PrimOp::Eq, &[3, 3]), BOOL, false),
        (made(s(), &[4, 3]), S, false),
        (tuple(&[4, 3]), PAIR, false),
        (call(9, &[]), ANY, false),
    ] {
        let body = all(
            vec![
                (10, ty, once.clone()),
                (11, ty, once.clone()),
                (12, ANY, call(0, &[10, 11])),
            ],
            ret(12),
        );
        let params = [(0, S), (1, PAIR), (2, FLOAT), (3, ANY), (4, INT), (5, INT)];
        let got = simple(&params, body, ANY);
        let want = match args {
            true => "let %12 = call fn#0(%10, %10)",
            false => "let %12 = call fn#0(%10, %11)",
        };
        assert!(lines(&got).contains(&want.to_string()), "{once}");
    }
}

/// A big Int is a cell, so one is held over nothing but what reads and computes: not over a
/// call, which may come back here, not over what makes a cell, and not into a branch. The last
/// of those that were worked out is the one that is read again.
#[test]
fn an_int_is_not_held_to_be_read_again() {
    let sum = || prim(PrimOp::IntAdd, &[0, 1]);
    let sums = |core: &Simple| core.core.body.to_string().matches("IntAdd(").count();
    let params = [(0, INT), (1, INT), (2, ANY), (3, BOOL)];
    for (between, ty, again) in [
        (prim(PrimOp::IntMul, &[10, 10]), INT, false),
        (prim(PrimOp::IntLt, &[10, 1]), BOOL, false),
        (call(0, &[10]), ANY, true),
        (made(s(), &[10, 2]), S, true),
    ] {
        let lets = vec![
            (10, INT, sum()),
            (11, ty, between.clone()),
            (12, INT, sum()),
            (13, INT, sum()),
            (14, ANY, call(0, &[11, 12, 13])),
        ];
        let got = simple(&params, all(lets, ret(14)), ANY);
        assert_eq!(sums(&got), 1 + usize::from(again), "{between}");
    }
    let arm = |i| all(vec![(i, INT, sum())], ret(i));
    let body = all(vec![(10, INT, sum())], iff(3, arm(11), ret(10)));
    assert_eq!(sums(&simple(&params, body, INT)), 2);
    // Another operation, and the same of the other way round.
    let lets = vec![
        (10, INT, sum()),
        (11, INT, prim(PrimOp::IntSub, &[0, 1])),
        (12, INT, prim(PrimOp::IntSub, &[1, 0])),
        (13, ANY, call(0, &[10, 11, 12])),
    ];
    assert_eq!(lines(&simple(&params, all(lets, ret(13)), ANY)).len(), 5);
}

/// What is the same each time but of another type is another local.
#[test]
fn one_of_another_type_is_worked_out_again() {
    let body = all(
        vec![
            (10, V, part(0, 1)),
            (11, S2, part(0, 1)),
            (12, ANY, call(0, &[10, 11])),
        ],
        ret(12),
    );
    let got = simple(&[(0, S)], body, ANY);
    assert_eq!(got.core.body.to_string().matches("Field(").count(), 2);
}

/// A toplevel sets its globals as it goes, so it reads each again.
#[test]
fn a_toplevel_reads_its_globals_again() {
    let global = || Atom::Load(Load::Global(GlobalSlot(0)));
    let body = |set: bool| {
        let rest = all(vec![(2, ANY, global()), (3, ANY, call(0, &[1, 2]))], ret(3));
        let rest = match set {
            true => CoreExpr::SetGlobal {
                slot: GlobalSlot(1),
                value: local(1),
                body: Box::new(rest),
            },
            false => rest,
        };
        func(vec![], bound(bind(1, ANY), global(), rest), ANY)
    };
    let top = simple_as(body(true), Body::Toplevel);
    assert_eq!(lines(&top).len(), 5);
    let top = simple_as(body(false), Body::Toplevel);
    assert_eq!(lines(&top).len(), 4);
    let f = simple_as(body(false), Body::Function);
    assert_eq!(lines(&f).len(), 3);
}

/// What is known in one branch is not known in another, or behind it.
#[test]
fn what_a_branch_knows_stays_in_it() {
    let read = |id: u32| (id, ANY, part(0, 1));
    let body = join(
        0,
        vec![],
        iff(
            1,
            all(vec![read(2), (3, ANY, call(0, &[2]))], jump(0, &[])),
            all(vec![read(4), (5, ANY, call(0, &[4]))], jump(0, &[])),
        ),
        all(vec![read(6), (7, ANY, call(0, &[6]))], ret(7)),
    );
    let got = simple(&[(0, S), (1, BOOL)], body, ANY);
    assert_eq!(got.core.body.to_string().matches("Field(").count(), 3);
    // One in front of them is known in all.
    let body = join(
        0,
        vec![],
        iff(
            1,
            all(vec![read(2), (3, ANY, call(0, &[2]))], jump(0, &[])),
            jump(0, &[]),
        ),
        all(vec![read(6), (7, ANY, call(0, &[6]))], ret(7)),
    );
    let body = all(vec![read(8), (9, ANY, call(0, &[8]))], body);
    let got = simple(&[(0, S), (1, BOOL)], body, ANY);
    assert_eq!(got.core.body.to_string().matches("Field(").count(), 1);
}

#[test]
fn a_known_constructor_is_not_asked_for() {
    let arms = |scrut| {
        switch(
            scrut,
            vec![(vec![0], ret(1)), (vec![2], ret(2)), (vec![1, 3], ret(3))],
            None,
        )
    };
    let params = [(0, INT), (1, ANY), (2, ANY), (3, ANY), (9, V)];
    for (variant, of, end) in [
        (v(0), &[0, 0, 1][..], "ret %1"),
        (v(1), &[], "ret %3"),
        (v(2), &[0, 1], "ret %2"),
    ] {
        let body = all(vec![(4, V, made(variant, of))], arms(4));
        assert_eq!(lines(&simple(&params, body, ANY)), [end]);
    }
    // One that a branch around it has found.
    let body = switch(
        9,
        vec![
            (vec![0], arms(9)),
            (vec![2], call_end(9)),
            (vec![1], arms(9)),
        ],
        Some(arms(9)),
    );
    let got = simple(&params, body, ANY);
    let want = [
        "switch %9",
        "  | 20.0 ->",
        "    ret %1",
        "  | 20.2 ->",
        "    tail call fn#7(%9)",
        "  | 20.1 ->",
        "    ret %3",
        "  | _ ->",
        // It is the one that is left.
        "    ret %3",
    ];
    assert_eq!(lines(&got), want);
    assert_eq!(got.done.to_string(), "known variant 3");
    // It is either of two.
    let body = switch(
        9,
        vec![(vec![0, 2], arms(9)), (vec![1], ret(1))],
        Some(ret(2)),
    );
    let got = simple(&params, body, ANY);
    let want = [
        "switch %9",
        "  | 20.0, 20.2 ->",
        "    switch %9",
        "      | 20.0 ->",
        "        ret %1",
        "      | 20.2 ->",
        "        ret %2",
        "      | 20.1, 20.3 ->",
        "        no arm",
        "  | 20.1 ->",
        "    ret %1",
        "  | _ ->",
        "    ret %2",
    ];
    assert_eq!(lines(&got), want);
    // What is left of three is one.
    let body = switch(
        9,
        vec![(vec![0, 1], arms(9)), (vec![2], ret(1))],
        Some(switch(
            9,
            vec![(vec![0], ret(1)), (vec![2], ret(2)), (vec![3], ret(3))],
            Some(ret(1)),
        )),
    );
    assert_eq!(
        lines(&simple(&params, body, ANY)).last().unwrap(),
        "    ret %3"
    );
    // So is what a case of two leaves behind one of them.
    let rest = switch(9, vec![(vec![2], ret(1)), (vec![1], ret(2))], Some(ret(3)));
    let inner = switch(9, vec![(vec![0], ret(3))], Some(rest));
    let body = switch(9, vec![(vec![0, 2], inner)], Some(ret(3)));
    let want = [
        "switch %9",
        "  | 20.0, 20.2 ->",
        "    switch %9",
        "      | 20.0 ->",
        "        ret %3",
        "      | _ ->",
        "        ret %1",
        "  | _ ->",
        "    ret %3",
    ];
    assert_eq!(lines(&simple(&params, body, ANY)), want);
}

/// Where one case can be, whichever of two constructors it is for, it is not asked.
#[test]
fn a_switch_with_one_case_that_can_be_is_not_asked() {
    let params = [(0, V), (1, ANY), (2, ANY), (3, ANY)];
    let inner = switch(
        0,
        vec![(vec![1], ret(1)), (vec![3], ret(2))],
        Some(switch(0, vec![(vec![0], ret(1))], Some(ret(3)))),
    );
    let body = switch(0, vec![(vec![0, 2], inner)], Some(ret(2)));
    let want = [
        "switch %0",
        "  | 20.0, 20.2 ->",
        "    switch %0",
        "      | 20.0 ->",
        "        ret %1",
        "      | _ ->",
        "        ret %3",
        "  | _ ->",
        "    ret %2",
    ];
    assert_eq!(lines(&simple(&params, body, ANY)), want);
}

/// Nothing is asked where there is one way on, so a value that the way reads nothing of
/// is not held for it.
#[test]
fn a_switch_with_one_way_on_is_there_only_for_its_parts() {
    let on = |of, arm| {
        let arms = vec![(vec![0], arm)];
        switch_on(of, Cases::Variant { ty: OF_S, arms }, None)
    };
    let params = [(0, S), (1, ANY), (2, BOOL)];
    assert_eq!(lines(&simple(&params, on(0, ret(1)), ANY)), ["ret %1"]);
    // A part that nothing reads is none, and neither is a switch in there.
    let inner = all(vec![(9, ANY, part(0, 1))], on(0, ret(1)));
    let nested = iff(2, on(0, inner), ret(1));
    let want = ["if %2", "  ret %1", "else", "  ret %1"];
    assert_eq!(lines(&simple(&params, nested, ANY)), want);
    let default = switch(0, vec![], Some(ret(1)));
    let params_v = [(0, V), (1, ANY)];
    assert_eq!(lines(&simple(&params_v, default, ANY)), ["ret %1"]);
    // One that reads a part, or the value, stays.
    let reads = on(0, all(vec![(9, ANY, part(0, 1))], ret(9)));
    let got = lines(&simple(&params, reads, ANY));
    assert_eq!(got[..2], ["switch %0", "  | 21.0 ->"]);
    let whole = on(0, all(vec![(9, ANY, call(0, &[0]))], ret(9)));
    assert_eq!(lines(&simple(&params, whole, ANY)).len(), 4);
    // It is a use of the value like another, which is then not passed in parts.
    let jumps = iff(
        2,
        all(vec![(20, S, made(s(), &[3, 1]))], jump(0, &[20])),
        all(vec![(21, S, made(s(), &[3, 1]))], jump(0, &[21])),
    );
    let cont = all(
        vec![(8, ANY, call(1, &[]))],
        on(5, all(vec![(9, ANY, part(5, 1))], ret(9))),
    );
    let with_int = [(1, ANY), (2, BOOL), (3, INT)];
    let got = simple(&with_int, join(0, vec![bind(5, S)], jumps, cont), ANY);
    assert_eq!(got.done.to_string(), "nothing");
    let reads = switch(0, vec![], Some(all(vec![(9, ANY, part(0, 1))], ret(9))));
    let got = lines(&simple(&params_v, reads, ANY));
    assert_eq!(got[..2], ["switch %0", "  | _ ->"]);
}

/// Among many constructors, which are left is not looked for, and what one case says is
/// not what the next does.
#[test]
fn one_case_of_many_says_nothing_of_the_others() {
    let on = |arms, default| {
        let cases = Cases::Variant { ty: OF_MANY, arms };
        switch_on(0, cases, Some(default))
    };
    let inner = || on(vec![(vec![0], ret(1))], ret(2));
    let body = on(vec![(vec![0], inner())], inner());
    let got = simple(&[(0, MANY), (1, ANY), (2, ANY)], body, ANY);
    assert_eq!(got.core.body.to_string().matches("switch").count(), 2);
    assert_eq!(got.done.to_string(), "known variant 1");
}

fn call_end(of: u32) -> CoreExpr {
    tail_call(Callee::Known(FuncIdx(7)), &[of])
}

#[test]
fn a_known_bool_is_not_asked_for() {
    let params = [(0, BOOL), (1, ANY), (2, ANY), (3, INT), (4, INT)];
    let lt = || prim(PrimOp::IntLt, &[3, 4]);
    for (body, end) in [
        (
            all(vec![(9, BOOL, Atom::Bool(true))], iff(9, ret(1), ret(2))),
            "ret %1",
        ),
        (
            all(
                vec![
                    (8, BOOL, Atom::Bool(true)),
                    (9, BOOL, prim(PrimOp::Not, &[8])),
                ],
                iff(9, ret(1), ret(2)),
            ),
            "ret %2",
        ),
        (
            iff(0, iff(0, ret(1), ret(2)), iff(0, ret(1), ret(2))),
            "if %0",
        ),
        (
            all(
                vec![(9, BOOL, lt())],
                iff(
                    9,
                    all(vec![(10, BOOL, lt())], iff(10, ret(1), ret(2))),
                    all(
                        vec![(11, BOOL, lt()), (12, BOOL, prim(PrimOp::Not, &[11]))],
                        iff(12, ret(2), ret(1)),
                    ),
                ),
            ),
            "let %9 = IntLt(%3, %4)",
        ),
    ] {
        let got = lines(&simple(&params, body, ANY));
        assert_eq!(got[0], end);
        if got.len() > 1 {
            let rest = &got[got.len() - 4..];
            assert_eq!(rest[1..], ["  ret %1", "else", "  ret %2"]);
        }
    }
}

#[test]
fn a_branch_on_a_not_is_one_on_the_bool() {
    let body = all(
        vec![
            (3, BOOL, prim(PrimOp::Not, &[0])),
            (4, BOOL, prim(PrimOp::Not, &[3])),
        ],
        iff(3, ret(1), iff(4, ret(2), ret(1))),
    );
    let got = simple(&[(0, BOOL), (1, ANY), (2, ANY)], body, ANY);
    let want = ["if %0", "  ret %2", "else", "  ret %1"];
    assert_eq!(lines(&got), want);
}

#[test]
fn a_negative_constant_is_one() {
    for (c, op, ty, want) in [
        (1, PrimOp::IntNeg, INT, Some(Const::Int(-1))),
        (0, PrimOp::IntNeg, INT, Some(Const::Int(0))),
        (6, PrimOp::IntNeg, INT, Some(Const::Int(-(1 << 50)))),
        (7, PrimOp::IntNeg, INT, Some(Const::Int(-i64::MAX))),
        // It is too big a number for a constant.
        (5, PrimOp::IntNeg, INT, None),
        (3, PrimOp::FloatNeg, FLOAT, Some(Const::Float(-0.0))),
        (1, PrimOp::Neg, INT, Some(Const::Int(-1))),
        (3, PrimOp::Neg, FLOAT, Some(Const::Float(-0.0))),
    ] {
        let body = all(vec![(0, ty, constant(c)), (1, ty, prim(op, &[0]))], ret(1));
        let got = simple(&[], body, ty);
        let first = match &got.core.body {
            CoreExpr::Let {
                rhs: Atom::Const(c),
                body,
                ..
            } if matches!(**body, CoreExpr::Ret(_)) => got.consts.get(*c).cloned(),
            _ => None,
        };
        assert_eq!(first, want, "{op:?} of c{c}");
    }
}

#[test]
fn an_operation_on_two_constant_ints_is_done() {
    let int = |n| Some(Const::Int(n));
    for (op, a, b, want) in [
        (PrimOp::IntAdd, 1, 2, int(9)),
        (PrimOp::IntSub, 1, 2, int(-7)),
        (PrimOp::IntAdd, 6, 6, int(1 << 51)),
        (PrimOp::IntAdd, 7, 1, None),
        (PrimOp::IntSub, 5, 1, None),
        (PrimOp::IntMul, 1, 2, None),
        (PrimOp::IntDiv, 1, 0, None),
        (PrimOp::IntRem, 1, 0, None),
    ] {
        let lets = vec![
            (0, INT, constant(a)),
            (1, INT, constant(b)),
            (2, INT, prim(op, &[0, 1])),
        ];
        let got = simple(&[], all(lets, ret(2)), INT);
        let first = match &got.core.body {
            CoreExpr::Let {
                rhs: Atom::Const(c),
                body,
                ..
            } if matches!(**body, CoreExpr::Ret(_)) => got.consts.get(*c).cloned(),
            _ => None,
        };
        assert_eq!(first, want, "{op:?}");
    }
    use std::cmp::Ordering::{Equal, Greater, Less};
    for (op, holds) in [
        (PrimOp::IntEq, &[Equal][..]),
        (PrimOp::IntNe, &[Less, Greater]),
        (PrimOp::IntLt, &[Less]),
        (PrimOp::IntLe, &[Less, Equal]),
        (PrimOp::IntGt, &[Greater]),
        (PrimOp::IntGe, &[Greater, Equal]),
    ] {
        for (a, b, order) in [(1, 2, Less), (2, 2, Equal), (2, 1, Greater)] {
            let lets = vec![
                (0, INT, constant(a)),
                (1, INT, constant(b)),
                (2, BOOL, prim(op, &[0, 1])),
            ];
            let got = simple(&[], all(lets, ret(2)), BOOL);
            let want = format!("let %2 = {}", holds.contains(&order));
            assert_eq!(lines(&got)[0], want, "{op:?}");
        }
    }
}

/// An update of what nothing else reads is made in its place: a constructor, or an
/// update of the same base when nothing in between can tell.
#[test]
fn a_record_that_only_an_update_reads_is_not_made() {
    let params = [(0, S), (1, INT), (2, ANY), (5, FLOAT)];
    let both = |between: Option<(u32, RTy, Atom)>| {
        let mut lets = vec![(3, S, update(0, s(), &[(0, 1)]))];
        let reads = between.iter().map(|(id, ..)| (9, ANY, call(1, &[*id])));
        let reads: Vec<_> = reads.collect();
        lets.extend(between);
        lets.push((4, S, update(3, s(), &[(1, 2)])));
        lets.extend(reads);
        all(lets, ret(4))
    };
    let got = simple(&params, both(None), S);
    let want = ["let %4 = update 21.0(..%0, 0: %1, 1: %2)", "ret %4"];
    assert_eq!(lines(&got), want);
    for (between, merged) in [
        ((6, FLOAT, prim(PrimOp::FloatMul, &[5, 5])), true),
        ((6, ANY, call(0, &[])), false),
        ((6, ANY, part(0, 1)), true),
        ((6, PAIR, tuple(&[1, 2])), false),
    ] {
        let got = simple(&params, both(Some(between.clone())), S);
        let updates = got.core.body.to_string().matches("update").count();
        assert_eq!(updates, 2 - usize::from(merged), "{}", between.2);
    }
    // The later of two that set the same field counts.
    let body = all(
        vec![
            (3, S, update(0, s(), &[(0, 1)])),
            (6, INT, call(0, &[])),
            (4, S, update(3, s(), &[(0, 6)])),
            (7, S, update(4, s(), &[(0, 1)])),
        ],
        ret(7),
    );
    let got = simple(&params, body, S);
    let text = got.core.body.to_string();
    assert!(text.contains("update 21.0(..%3, 0: %1)"), "{text}");
    // Something else reads the first.
    let body = all(
        vec![
            (3, S, update(0, s(), &[(0, 1)])),
            (4, S, update(3, s(), &[(1, 2)])),
            (6, ANY, call(0, &[3, 4])),
        ],
        ret(6),
    );
    let got = simple(&params, body, ANY);
    assert_eq!(got.core.body.to_string().matches("update").count(), 2);
    // A constructor, whatever is in between.
    let body = all(
        vec![
            (3, S, made(s(), &[1, 2])),
            (6, ANY, call(0, &[])),
            (4, S, update(3, s(), &[(1, 6)])),
        ],
        ret(4),
    );
    let got = simple(&params, body, S);
    let want = [
        "let %6 = call fn#0()",
        "let %4 = ctor 21.0(%1, %6)",
        "ret %4",
    ];
    assert_eq!(lines(&got), want);
    // Something else reads it, by another name.
    let body = all(
        vec![
            (3, S, update(0, s(), &[(0, 1)])),
            (7, S, Atom::Local(local(3))),
            (4, S, update(7, s(), &[(1, 2)])),
            (6, ANY, call(0, &[7, 4])),
        ],
        ret(6),
    );
    let got = simple(&params, body, ANY);
    let text = got.core.body.to_string();
    assert!(text.contains("update 21.0(..%3, 1: %2)"), "{text}");
    // Another constructor's.
    let body = all(
        vec![
            (3, V, made(v(2), &[1, 2])),
            (4, V, update(3, v(0), &[(1, 2)])),
        ],
        ret(4),
    );
    let got = simple(&params, body, V);
    assert_eq!(lines(&got).len(), 3);
}

/// A value made of every part of another, read in the same branch, is the other.
#[test]
fn a_value_that_is_made_again_is_the_one_it_was() {
    let parts = |from: u32, n: u16, at: fn(u32, u16) -> Atom| {
        let tys = [INT, ANY, ANY];
        let lets = (0..n).map(move |i| (20 + u32::from(i), tys[usize::from(i)], at(from, i)));
        lets.collect::<Vec<_>>()
    };
    let with = |mut lets: Vec<(u32, RTy, Atom)>, ty, rhs| {
        lets.push((30, ty, rhs));
        all(lets, ret(30))
    };
    let body = with(parts(0, 2, elem), PAIR, tuple(&[20, 21]));
    assert_eq!(lines(&simple(&[(0, PAIR)], body, PAIR)), ["ret %0"]);
    let body = with(parts(0, 2, part), S, made(s(), &[20, 21]));
    assert_eq!(lines(&simple(&[(0, S)], body, S)), ["ret %0"]);
    // Of a type with more constructors, where it is known to be this one.
    let body = |read_there: bool, variant: u16| {
        let lets = parts(0, 2, part);
        let again = |lets| with(lets, V, made(v(variant), &[20, 21]));
        match read_there {
            true => switch(0, vec![(vec![2], again(lets))], Some(ret(0))),
            false => all(
                lets,
                switch(0, vec![(vec![2], again(Vec::new()))], Some(ret(0))),
            ),
        }
    };
    let got = lines(&simple(&[(0, V)], body(true, 2), V));
    assert_eq!(got[2], "    ret %0");
    let made_again = |got: &[String]| got.iter().any(|l| l.contains("= ctor"));
    assert!(!made_again(&got));
    // Read in front of the branch, it is taken apart there.
    assert!(made_again(&lines(&simple(&[(0, V)], body(false, 2), V))));
    // Another constructor, not all of them, not in order, or of two values.
    let other = switch(
        0,
        vec![(vec![0], with(parts(0, 2, part), V, made(v(2), &[20, 21])))],
        Some(ret(0)),
    );
    assert!(made_again(&lines(&simple(&[(0, V)], other, V))));
    let few = switch(
        0,
        vec![(
            vec![0],
            with(parts(0, 2, part), V, made(v(0), &[20, 21, 21])),
        )],
        Some(ret(0)),
    );
    assert!(made_again(&lines(&simple(&[(0, V)], few, V))));
    let body = all(
        vec![
            (20, ANY, part(0, 1)),
            (21, INT, part(0, 0)),
            (30, S, made(s(), &[20, 21])),
        ],
        ret(30),
    );
    assert!(made_again(&lines(&simple(&[(0, S)], body, S))));
    let body = all(
        vec![
            (20, INT, part(0, 0)),
            (21, ANY, part(1, 1)),
            (30, S, made(s(), &[20, 21])),
        ],
        ret(30),
    );
    assert!(made_again(&lines(&simple(&[(0, S), (1, S)], body, S))));
    // One that may be another constructor, and one of another type.
    let body = with(parts(0, 2, part), V, made(v(2), &[20, 21]));
    assert!(made_again(&lines(&simple(&[(0, V)], body, V))));
    let body = with(parts(0, 2, part), S, made(s(), &[20, 21]));
    assert!(made_again(&lines(&simple(&[(0, S2)], body, S))));
    // A join in between is in the same branch.
    let again = all(vec![(30, S, made(s(), &[20, 21]))], ret(30));
    let way = |id| all(vec![(id, ANY, call(0, &[]))], jump(0, &[]));
    let both = join(0, vec![], iff(1, way(40), way(41)), again);
    let body = all(parts(0, 2, part), both);
    let got = lines(&simple(&[(0, S), (1, BOOL)], body, S));
    assert!(!made_again(&got), "{got:?}");
    // So it is where that type has other arguments.
    let retyped = switch(
        0,
        vec![(vec![2], with(parts(0, 2, part), V2, made(v(2), &[20, 21])))],
        Some(all(vec![(31, V2, made(v(1), &[]))], ret(31))),
    );
    let got = lines(&simple(&[(0, V)], retyped, V2));
    assert_eq!(got[2], "    ret %0");
    // So it is where the parts are known, when the other is made for something else too, or
    // in the same branch. What is only there for its parts is not made for this.
    let again = |of: u32| {
        vec![
            (20, INT, part(of, 0)),
            (21, ANY, part(of, 1)),
            (30, S, made(s(), &[20, 21])),
        ]
    };
    let first = || vec![(10, S, made(s(), &[0, 1]))];
    let here = all(first().into_iter().chain(again(10)).collect(), ret(30));
    let params = [(0, INT), (1, ANY), (2, BOOL)];
    let got = lines(&simple(&params, here, S));
    assert_eq!(got, ["let %10 = ctor 21.0(%0, %1)", "ret %10"]);
    let arm = all(again(10), ret(30));
    let in_arm = |other| all(first(), iff(2, arm.clone(), other));
    let ctors = |e| {
        simple(&params, e, S)
            .core
            .body
            .to_string()
            .matches("ctor")
            .count()
    };
    assert_eq!(ctors(in_arm(ret(10))), 1);
    let only_parts = all(
        vec![(40, INT, part(10, 0)), (41, S, call(0, &[40]))],
        ret(41),
    );
    let got = lines(&simple(&params, in_arm(only_parts), S));
    assert_eq!(got[0], "if %2", "{got:?}");
    assert_eq!(got.iter().filter(|l| l.contains("ctor")).count(), 1);
    // And where one part is read and the other is known of an update.
    let updated = vec![(10, S, update(3, s(), &[(0, 0)]))];
    let arm = all(again(10), ret(30));
    let other = all(vec![(41, S, call(0, &[0]))], ret(41));
    let body = all(updated, iff(2, arm, other));
    let with_s: Vec<_> = params.into_iter().chain([(3, S)]).collect();
    let got = lines(&simple(&with_s, body, S));
    assert!(!got.iter().any(|l| l.contains("ctor")), "{got:?}");
    // A value that a jump has passed in parts is not there.
    let known = |id: u32| all(vec![(id, S, made(s(), &[0, 1]))], jump(0, &[id]));
    let arms = vec![(vec![0], all(again(5), ret(30)))];
    let on = switch_on(5, Cases::Variant { ty: OF_S, arms }, None);
    let body = join(0, vec![bind(5, S)], iff(2, known(50), known(60)), on);
    let got = lines(&simple(&params, body, S));
    assert_eq!(
        got.iter().filter(|l| l.contains("ctor")).count(),
        1,
        "{got:?}"
    );
    // A part that was read in front of the branch and is read again in it is read in it.
    let read = vec![(40, INT, part(3, 0)), (42, ANY, call(1, &[40]))];
    let arm = all(again(3), ret(30));
    let other = all(vec![(41, S, call(0, &[0]))], ret(41));
    let got = lines(&simple(&with_s, all(read, iff(2, arm, other)), S));
    assert!(!got.iter().any(|l| l.contains("ctor")), "{got:?}");
    // A tuple of as many elements, and no more.
    let body = with(parts(0, 2, elem), PAIR, tuple(&[20, 21]));
    assert_eq!(lines(&simple(&[(0, TRIPLE)], body, PAIR)).len(), 4);
}

#[test]
fn what_nothing_reads_is_not_done() {
    let params = [(0, S), (1, INT), (2, ANY), (3, FLOAT), (4, STRING)];
    for (rhs, ty, goes) in [
        (constant(0), INT, true),
        (Atom::Nil, ANY, true),
        (Atom::Bool(true), BOOL, true),
        (Atom::Load(Load::SelfClosure), ANY, true),
        (made(s(), &[1, 2]), S, true),
        (update(0, s(), &[(0, 1)]), S, true),
        (tuple(&[1, 2]), PAIR, true),
        (part(0, 1), ANY, true),
        (prim(PrimOp::FloatDiv, &[3, 3]), FLOAT, true),
        (prim(PrimOp::IntLt, &[1, 1]), BOOL, true),
        (prim(PrimOp::Eq, &[2, 2]), BOOL, true),
        (prim(PrimOp::MakeArray, &[2]), ANY, true),
        (
            Atom::Closure {
                func_idx: FuncIdx(0),
                captures: locals(&[2]),
            },
            ANY,
            true,
        ),
        // A big one may find no room.
        (prim(PrimOp::IntAdd, &[1, 1]), INT, false),
        (prim(PrimOp::IntMul, &[1, 1]), INT, false),
        (prim(PrimOp::IntNeg, &[1]), INT, false),
        (prim(PrimOp::Add, &[1, 1]), INT, false),
        (prim(PrimOp::StringConcat, &[4, 4]), STRING, false),
        (prim(PrimOp::BinaryFromInt, &[1, 1]), BITS, false),
        (call(0, &[2]), ANY, false),
    ] {
        let body = all(vec![(9, ty, rhs.clone())], ret(1));
        let got = simple(&params, body, INT);
        assert_eq!(lines(&got).len(), 2 - usize::from(goes), "{rhs}");
    }
    // What only that read goes with it.
    let body = all(
        vec![(9, PAIR, tuple(&[1, 2])), (10, S, made(s(), &[1, 9]))],
        ret(1),
    );
    assert_eq!(lines(&simple(&params, body, INT)), ["ret %1"]);
}

#[test]
fn a_join_is_where_the_one_jump_to_it_is() {
    // No jump, one, and two.
    let cont = || all(vec![(9, ANY, call(0, &[5, 6]))], ret(9));
    let of = |body| join(0, vec![bind(5, ANY), bind(6, INT)], body, cont());
    let params = [(0, BOOL), (1, ANY), (2, INT)];
    let got = simple(&params, of(ret(1)), ANY);
    assert_eq!(lines(&got), ["ret %1"]);
    let got = simple(&params, of(jump(0, &[1, 2])), ANY);
    assert_eq!(lines(&got), ["let %9 = call fn#0(%1, %2)", "ret %9"]);
    let got = simple(&params, of(iff(0, jump(0, &[1, 2]), ret(1))), ANY);
    let want = [
        "if %0",
        "  let %9 = call fn#0(%1, %2)",
        "  ret %9",
        "else",
        "  ret %1",
    ];
    assert_eq!(lines(&got), want);
    let twice = iff(0, jump(0, &[1, 2]), jump(0, &[1, 2]));
    let got = simple(&params, of(twice), ANY);
    assert!(lines(&got)[0].starts_with("join j0(%5, %6)"));
}

#[test]
fn a_parameter_that_nothing_reads_is_not_passed() {
    let cont = all(vec![(9, ANY, call(0, &[6]))], ret(9));
    let params = [(0, BOOL), (1, ANY), (2, ANY)];
    let made = |id| (id, PAIR, tuple(&[1, 2]));
    let body = iff(
        0,
        all(vec![made(10)], jump(0, &[10, 1])),
        all(vec![made(11)], jump(0, &[11, 2])),
    );
    let body = join(0, vec![bind(5, PAIR), bind(6, ANY)], body, cont);
    let got = simple(&params, body, ANY);
    let want = [
        "join j0(%6) after",
        "  if %0",
        "    jump j0(%1)",
        "  else",
        "    jump j0(%2)",
        "let %9 = call fn#0(%6)",
        "ret %9",
    ];
    assert_eq!(lines(&got), want);
}

/// Where every jump passes a tuple and only its elements are read, they are passed.
#[test]
fn a_tuple_that_is_taken_apart_is_passed_in_parts() {
    let cont = || {
        all(
            vec![
                (7, INT, elem(5, 0)),
                (8, ANY, elem(5, 2)),
                (9, ANY, call(0, &[7, 8, 6])),
            ],
            ret(9),
        )
    };
    let params = [(0, BOOL), (1, ANY), (2, INT), (3, TRIPLE)];
    let triple = |id, b| {
        vec![
            (id, BOOL, Atom::Bool(b)),
            (id + 1, TRIPLE, tuple(&[2, id, 1])),
        ]
    };
    let of = |other| {
        let body = iff(0, all(triple(10, true), jump(0, &[11, 2])), other);
        join(0, vec![bind(5, TRIPLE), bind(6, INT)], body, cont())
    };
    let got = simple(&params, of(all(triple(20, false), jump(0, &[21, 2]))), ANY);
    let text = got.core.body.to_string();
    assert!(
        !text.contains("MakeTuple") && !text.contains("TupleField"),
        "{text}"
    );
    assert_eq!(text.matches("jump j").count(), 2, "{text}");
    assert_eq!(got.done.to_string(), "known part 2, flattened 2, dead 4");
    // A jump that passes what it did not make reads the parts of it there.
    let got = simple(&params, of(jump(0, &[3, 2])), ANY);
    let text = got.core.body.to_string();
    assert!(!text.contains("MakeTuple"), "{text}");
    assert_eq!(text.matches("TupleField").count(), 2, "{text}");
    // Two of those read them once.
    let other = iff(4, jump(0, &[3, 2]), jump(0, &[3, 2]));
    let params_4: Vec<_> = params.into_iter().chain([(4, BOOL)]).collect();
    let text = simple(&params_4, of(other), ANY).core.body.to_string();
    assert_eq!(text.matches("TupleField").count(), 2, "{text}");
    // A part that is read twice is passed once, and one of another type is copied.
    let pair = |id, l| all(vec![(id, PAIR, tuple(&[2, l]))], jump(0, &[id]));
    let reads = vec![
        (7, INT, elem(5, 0)),
        (8, INT, elem(5, 0)),
        (9, S2, elem(5, 1)),
        (20, ANY, call(0, &[7, 8, 9])),
    ];
    let body = join(
        0,
        vec![bind(5, PAIR)],
        iff(0, pair(10, 4), pair(11, 4)),
        all(reads, ret(20)),
    );
    let with_v = [(0, BOOL), (1, ANY), (2, INT), (4, V)];
    let got = lines(&simple(&with_v, body, ANY));
    assert_eq!(got[0].matches('%').count(), 2, "{got:?}");
    assert_eq!(got.iter().filter(|l| l.ends_with("= %4")).count(), 2);
    // Of two parameters only one is taken apart at a time, and neither is mistaken for
    // the other.
    let first = all(vec![(10, TRIPLE, tuple(&[2, 0, 1]))], jump(0, &[10, 3]));
    let second = all(vec![(11, TRIPLE, tuple(&[2, 0, 1]))], jump(0, &[3, 11]));
    let reads = vec![
        (7, INT, elem(5, 0)),
        (8, ANY, elem(6, 2)),
        (9, ANY, call(0, &[7, 8])),
    ];
    let outer = vec![bind(5, TRIPLE), bind(6, TRIPLE)];
    let body = join(0, outer, iff(0, first, second), all(reads, ret(9)));
    let text = simple(&params, body, ANY).core.body.to_string();
    for read in ["TupleField(0)(%3)", "TupleField(2)(%3)"] {
        assert_eq!(text.matches(read).count(), 1, "{text}");
    }
    assert!(!text.contains("MakeTuple"), "{text}");
    // Too many parts are left in their tuple.
    for (n, flat) in [(16u16, true), (17, false), (40, false)] {
        let all_of = vec![2; usize::from(n)];
        let wide = |id| all(vec![(id, ANY, tuple(&all_of))], jump(0, &[id]));
        let reads = (0..n).map(|i| (100 + u32::from(i), INT, elem(5, i)));
        let passed: Vec<u32> = (0..n).map(|i| 100 + u32::from(i)).collect();
        let reads = reads.chain([(99, ANY, call(0, &passed))]).collect();
        let body = iff(0, wide(10), wide(11));
        let body = join(0, vec![bind(5, ANY)], body, all(reads, ret(99)));
        let text = simple(&params, body, ANY).core.body.to_string();
        assert_eq!(!text.contains("MakeTuple"), flat, "{n}");
    }
    // Nothing is made but where every jump passes what it did not make.
    let body = iff(0, jump(0, &[3, 2]), jump(0, &[3, 2]));
    let body = join(0, vec![bind(5, TRIPLE), bind(6, INT)], body, cont());
    assert_eq!(simple(&params, body, ANY).done.to_string(), "nothing");
    // One that is read whole stays.
    let body = iff(
        0,
        all(triple(10, true), jump(0, &[11, 2])),
        all(triple(20, true), jump(0, &[21, 2])),
    );
    let cont = all(
        vec![(7, INT, elem(5, 0)), (9, ANY, call(0, &[7, 5]))],
        ret(9),
    );
    let body = join(0, vec![bind(5, TRIPLE), bind(6, INT)], body, cont);
    let text = simple(&params, body, ANY).core.body.to_string();
    assert_eq!(text.matches("MakeTuple").count(), 2, "{text}");
}

/// What is the other Bool than one that a branch is on is known, however often it was
/// worked out before.
#[test]
fn a_not_that_was_worked_out_before_is_known() {
    let not = |id| (id, BOOL, prim(PrimOp::Not, &[0]));
    let arm = |id| all(vec![not(id), (id + 1, ANY, call(0, &[id]))], ret(id + 1));
    let body = all(
        vec![not(1), (2, ANY, call(1, &[1]))],
        iff(0, arm(10), arm(20)),
    );
    let got = simple(&[(0, BOOL)], body, ANY);
    let text = got.core.body.to_string();
    for known in ["let %10:2 = false", "let %20:2 = true"] {
        assert!(text.contains(known), "{text}");
    }
}

/// A jump with a known Bool goes to the branch, and one with one that is not known asks.
#[test]
fn a_jump_with_a_known_bool_goes_past_the_branch_on_it() {
    let params = [(0, BOOL), (1, BOOL), (2, ANY), (3, ANY), (4, INT)];
    let known = |b, id, j| all(vec![(id, BOOL, Atom::Bool(b))], jump(j, &[id]));
    let body = iff(0, jump(0, &[1]), known(false, 10, 0));
    let cont = iff(
        5,
        all(vec![(20, ANY, call(1, &[]))], ret(20)),
        all(vec![(21, ANY, call(2, &[]))], ret(21)),
    );
    let got = simple(&params, join(0, vec![bind(5, BOOL)], body, cont), ANY);
    let want = [
        "join j1() after",
        "  if %0",
        "    if %1",
        "      let %20 = call fn#1()",
        "      ret %20",
        "    else",
        "      jump j1()",
        "  else",
        "    jump j1()",
        "let %21 = call fn#2()",
        "ret %21",
    ];
    assert_eq!(lines(&got), want);
    // An arm that reads the Bool is not gone to, and the other is.
    let body = iff(0, known(true, 10, 0), known(false, 11, 0));
    let cont = iff(
        5,
        all(vec![(20, ANY, call(1, &[5]))], ret(20)),
        all(vec![(21, ANY, call(2, &[]))], ret(21)),
    );
    let got = simple(&params, join(0, vec![bind(5, BOOL)], body, cont), ANY);
    let want = [
        "if %0",
        "  let %10 = true",
        "  let %20 = call fn#1(%10)",
        "  ret %20",
        "else",
        "  let %21 = call fn#2()",
        "  ret %21",
    ];
    assert_eq!(lines(&got), want);
    // In an arm of an `if` the Bool it is on is known.
    let body = iff(0, jump(0, &[0]), iff(1, jump(0, &[0]), jump(0, &[1])));
    let cont = iff(5, ret(2), ret(3));
    let got = simple(&params, join(0, vec![bind(5, BOOL)], body, cont), ANY);
    let text = lines(&got);
    assert!(!text.iter().any(|l| l.contains("if %5")), "{text:?}");
}

/// A jump with a known constructor goes to what is done for it and takes its fields.
#[test]
fn a_jump_with_a_known_constructor_goes_past_the_switch_on_it() {
    let params = [(0, BOOL), (1, V), (2, ANY), (3, BOOL), (4, INT)];
    let cont = || {
        switch(
            5,
            vec![
                (
                    vec![2],
                    all(
                        vec![
                            (7, INT, part(5, 0)),
                            (8, ANY, part(5, 1)),
                            (9, ANY, call(1, &[7, 8, 6])),
                        ],
                        ret(9),
                    ),
                ),
                (vec![1, 3], all(vec![(10, ANY, call(2, &[6]))], ret(10))),
            ],
            Some(all(vec![(11, ANY, call(3, &[]))], ret(11))),
        )
    };
    let two = |id| all(vec![(id, V, made(v(2), &[4, 2]))], jump(0, &[id, 4]));
    let one = |id| all(vec![(id, V, made(v(1), &[]))], jump(0, &[id, 4]));
    let of = |body| join(0, vec![bind(5, V), bind(6, INT)], body, cont());
    let got = simple(&params, of(iff(0, two(20), one(21))), ANY);
    let want = [
        "if %0",
        "  let %9 = call fn#1(%4, %2, %4)",
        "  ret %9",
        "else",
        "  let %10 = call fn#2(%4)",
        "  ret %10",
    ];
    assert_eq!(lines(&got), want);
    // The jump that passes what is not known is left, and nothing is done twice.
    let body = iff(0, two(20), iff(3, one(21), jump(0, &[1, 4])));
    let got = simple(&params, of(body), ANY);
    let text = got.core.body.to_string();
    for f in 1..4 {
        assert_eq!(text.matches(&format!("call fn#{f}(")).count(), 1, "{text}");
    }
    assert!(!text.contains("ctor"), "{text}");
    assert_eq!(text.matches("switch").count(), 1, "{text}");
}

/// Updates in a row are one for each sixteen fields that they set.
#[test]
fn an_update_sets_few_fields() {
    let params = [(0, WIDE), (1, INT)];
    for (n, left) in [(16u16, 1), (17, 2), (32, 2), (33, 3), (40, 3)] {
        let lets = (0..n).map(|i| {
            let base = if i == 0 { 0 } else { 9 + u32::from(i) };
            (10 + u32::from(i), WIDE, update(base, wide(), &[(i, 1)]))
        });
        let got = simple(&params, all(lets.collect(), ret(9 + u32::from(n))), WIDE);
        let text = got.core.body.to_string();
        assert_eq!(text.matches("update").count(), left, "{text}");
        assert_eq!(text.matches(": %1").count(), usize::from(n), "{text}");
    }
}

/// A part is looked for through sixteen updates of what it was read of.
#[test]
fn a_part_is_looked_for_through_few_updates() {
    let params = [(0, WIDE), (1, INT)];
    for (n, found) in [(1u16, true), (16, true), (17, false)] {
        let mut lets = vec![(2, INT, part(0, 39)), (3, ANY, call(0, &[2]))];
        for i in 0..n {
            let base = if i == 0 { 0 } else { 99 + u32::from(i) };
            let id = 100 + u32::from(i);
            lets.push((id, WIDE, update(base, wide(), &[(i, 1)])));
            lets.push((id + 100, ANY, call(1, &[id])));
        }
        lets.push((4, INT, part(99 + u32::from(n), 39)));
        lets.push((5, ANY, call(2, &[4])));
        let text = simple(&params, all(lets, ret(5)), ANY)
            .core
            .body
            .to_string();
        let reads = if found { 1 } else { 2 };
        assert_eq!(text.matches("Field(39)").count(), reads, "{n} {text}");
    }
}

/// A value that is read whole in an arm is passed whole, and the other arms have ways
/// past the switch.
#[test]
fn an_arm_that_reads_the_value_is_not_gone_to() {
    let params = [(0, BOOL), (1, V), (2, ANY), (3, BOOL), (4, INT)];
    let end = |whole: u32, how: u32| match how {
        0 => ret(whole),
        1 => tail_call(Callee::Known(FuncIdx(0)), &[whole]),
        2 => all(vec![(30, V, call(0, &[whole]))], ret(30)),
        3 => jump(1, &[whole]),
        _ => iff(3, ret(1), ret(whole)),
    };
    for how in 0..5 {
        let two = |id| all(vec![(id, V, made(v(2), &[4, 2]))], jump(0, &[id]));
        let one = |id| all(vec![(id, V, made(v(1), &[]))], jump(0, &[id]));
        let cont = switch(5, vec![(vec![2], end(5, how))], Some(jump(1, &[1])));
        let body = iff(0, two(20), one(21));
        let body = join(0, vec![bind(5, V)], body, cont);
        let body = join(1, vec![bind(31, V)], body, ret(31));
        let got = simple(&params, body, V);
        let text = got.core.body.to_string();
        assert_eq!(text.matches("ctor 20.2").count(), 1, "{how} {text}");
        assert!(!text.contains("ctor 20.1"), "{how} {text}");
    }
}

/// A join has few ways past it, and the rest of what is known asks.
#[test]
fn a_join_has_few_ways_past_it() {
    let many = |i: u16| vref(OF_MANY.0, i);
    let arms = (0..6).map(|i: u16| {
        let id = 100 + u32::from(i);
        (vec![i], all(vec![(id, ANY, call(id, &[]))], ret(id)))
    });
    let cases = Cases::Variant {
        ty: OF_MANY,
        arms: arms.collect(),
    };
    let cont = switch_on(5, cases, Some(ret(1)));
    let ints = (0..12).map(|i: u16| {
        let id = 200 + u32::from(i);
        let known = made(many(i % 6), &[]);
        let e = all(vec![(id, MANY, known)], jump(0, &[id]));
        (vec![i64::from(i)], e)
    });
    let body = switch_on(2, Cases::Int(ints.collect()), Some(ret(1)));
    let body = join(0, vec![bind(5, MANY)], body, cont);
    let (pool, shapes, mut consts) = (pool(), shapes(), consts());
    let around = Around {
        pool: &pool,
        shapes: &shapes,
        quiet: QUIET,
    };
    let params = vec![bind(1, ANY), bind(2, INT)];
    let mut f = lowered(func(params, body, ANY));
    let mut first = None;
    let mut each = |core: &CoreFn, _: &TiVec<LocalId, RTy>| {
        first.get_or_insert_with(|| core.body.to_string());
    };
    walks(around, &mut consts, &mut f, Body::Function, None, &mut each);
    let text = first.expect("it is walked once");
    assert_eq!(text.matches("join").count(), 5, "{text}");
    assert_eq!(text.matches("switch %5").count(), 1, "{text}");
    for i in 0..6 {
        let call = format!("call fn#{}(", 100 + i);
        assert_eq!(text.matches(&call).count(), 1, "{text}");
    }
}

/// A switch on a constant goes on with what is done for it, and with the rest where it is
/// none of the cases.
#[test]
fn a_switch_on_a_constant_is_taken_out() {
    let arm = |id: u32| all(vec![(id, ANY, call(id, &[]))], ret(id));
    let cases = |of: u32| -> [Cases; 3] {
        // 0, 1 and 8 are constants 0 to 2, 0.0 is constant 3 and "ab" is constant 4.
        let ints = vec![(vec![7, 1], arm(10)), (vec![8], arm(11))];
        let other = f64::from(of) + 1.0;
        let floats = vec![
            (vec![FloatKey::new(other)], arm(10)),
            (vec![FloatKey::new(0.0)], arm(11)),
        ];
        let texts = vec![(vec![ConstId(8)], arm(10)), (vec![ConstId(4)], arm(11))];
        [Cases::Int(ints), Cases::Float(floats), Cases::Text(texts)]
    };
    let taken = |c: u32, ty: RTy, cases: Cases, default: Option<CoreExpr>| {
        let body = all(vec![(1, ty, constant(c))], switch_on(1, cases, default));
        let got = simple(&[], body, ANY);
        let done = got.done.to_string();
        (lines(&got)[0].clone(), done)
    };
    let [ints, floats, texts] = cases(0);
    let one = "known variant 1, dead 1";
    for (c, ty, of, want) in [
        (1, INT, ints.clone(), 10),
        (2, INT, ints.clone(), 11),
        (0, INT, ints.clone(), 12),
        (3, FLOAT, floats.clone(), 11),
        // The two zeros are one key.
        (12, FLOAT, floats.clone(), 11),
        (4, STRING, texts.clone(), 11),
        (8, STRING, texts.clone(), 10),
        (9, STRING, texts.clone(), 12),
    ] {
        let (line, done) = taken(c, ty, of, Some(arm(12)));
        assert_eq!(line, format!("let %{want} = call fn#{want}()"));
        assert_eq!(done, one);
    }
    // One that is a constant of another kind says nothing.
    let (line, done) = taken(3, INT, ints, Some(arm(12)));
    assert_eq!((line.as_str(), done.as_str()), ("let %1 = c3", "nothing"));
    let (line, done) = taken(1, FLOAT, floats, Some(arm(12)));
    assert_eq!((line.as_str(), done.as_str()), ("let %1 = c1", "nothing"));
    let (line, done) = taken(1, STRING, texts, Some(arm(12)));
    assert_eq!((line.as_str(), done.as_str()), ("let %1 = c1", "nothing"));
}

/// What a case says of an Int is not asked again in it, and neither is what there being no case for
/// it says. It is when something that only another answer reads may be seen to end.
#[test]
fn a_known_int_is_not_asked_for() {
    let asks = |arms: &[(&[i64], u32)], other: u32| {
        let arms = arms.iter().map(|(keys, l)| (keys.to_vec(), ret(*l)));
        switch_on(0, Cases::Int(arms.collect()), Some(ret(other)))
    };
    let again = || asks(&[(&[0], 1), (&[7, 8], 2)], 3);
    let more = || asks(&[(&[5], 1)], 3);
    let cases = Cases::Int(vec![
        (vec![0], again()),
        (vec![7], again()),
        (vec![8, 9], again()),
        (vec![1], again()),
    ]);
    let body = |other| switch_on(0, cases.clone(), Some(other));
    let params = [(0, INT), (1, ANY), (2, ANY), (3, ANY)];
    let simple = |body| {
        let params = params.iter().map(|(id, ty)| bind(*id, *ty)).collect();
        simple_as(func(params, body, ANY), Body::Settled)
    };
    let got = simple(body(again()));
    let asked = [
        "    switch %0",
        "      | 0 ->",
        "        ret %1",
        "      | 7, 8 ->",
        "        ret %2",
        "      | _ ->",
        "        ret %3",
    ];
    let mut want = vec![
        "switch %0",
        "  | 0 ->",
        "    ret %1",
        "  | 7 ->",
        "    ret %2",
        "  | 8, 9 ->",
    ];
    want.extend(asked);
    want.extend(["  | 1 ->", "    ret %3", "  | _ ->", "    ret %3"]);
    assert_eq!(lines(&got), want);
    assert_eq!(got.done.to_string(), "known variant 4");
    // Not while there is something to put in it, or it may be put in something.
    let got = simple_as(
        func(
            params.iter().map(|(id, ty)| bind(*id, *ty)).collect(),
            body(again()),
            ANY,
        ),
        Body::Function,
    );
    assert_eq!(got.done.to_string(), "nothing");
    // It may be another that is asked for.
    let got = simple(body(more()));
    assert_eq!(
        lines(&got).last().map(String::as_str),
        Some("        ret %3")
    );
    assert_eq!(got.done.to_string(), "known variant 3");
    // What is said of none is said of all that are asked for further on.
    let both = switch_on(
        0,
        Cases::Int(vec![(vec![5], ret(1))]),
        Some(asks(&[(&[0], 1), (&[5], 2)], 3)),
    );
    let got = simple(body(both));
    let text = lines(&got).join("\n");
    assert_eq!(text.matches("switch %0").count(), 3, "{text}");
    assert_eq!(got.done.to_string(), "known variant 4");
    // One that is known is no reason to leave out another.
    let one = asks(&[(&[0], 1), (&[5], 2)], 3);
    let got = simple(body(one));
    assert_eq!(got.done.to_string(), "known variant 3");
    // Nothing is gone past where that ends something that can be seen.
    let (pool, shapes, mut consts) = (pool(), shapes(), consts());
    let around = Around {
        pool: &pool,
        shapes: &shapes,
        quiet: &|ty| Ok(ty != ANY),
    };
    let params = params.iter().map(|(id, ty)| bind(*id, *ty)).collect();
    let mut f = lowered(func(params, body(again()), ANY));
    let done = simplify(around, &mut consts, &mut f, Body::Settled, None);
    let Ok(Outcome::Done(done)) = done else {
        panic!("it is short");
    };
    assert_eq!(done.rules.to_string(), "nothing");
    // What the answer itself reads does not end for it.
    let (mut f, loud) = (lowered(func(Vec::new(), ret(0), ANY)), local(2));
    f.locals = [INT, INT, ANY, INT].into_iter().collect();
    for (n, goes) in [(0, false), (7, true), (1, false)] {
        let outer = Cases::Int(vec![(vec![n], again())]);
        f.core.params = [(0, INT), (1, INT), (2, ANY), (3, INT)]
            .map(|(l, ty)| bind(l, ty))
            .to_vec();
        f.core.body = switch_on(0, outer, Some(ret(3)));
        let done = simplify(around, &mut consts, &mut f, Body::Settled, None);
        let Ok(Outcome::Done(done)) = done else {
            panic!("it is short");
        };
        let gone = done.rules.times(Rule::KnownVariant) == 1;
        assert_eq!(gone, goes, "{n} reads {loud}");
    }
}

/// Where only constants are between a join and the branch on what it gives, they go in
/// front of it, and its jumps go past the branch. Anything else stays where it is.
#[test]
fn constants_are_in_front_of_a_join() {
    let gives = |id: u32| {
        let some = all(vec![(id, V, made(v(2), &[2, 1]))], jump(0, &[id]));
        let none = all(vec![(id + 1, V, made(v(1), &[]))], jump(0, &[id + 1]));
        iff(0, some, none)
    };
    let params = [(0, BOOL), (1, ANY), (2, INT)];
    let between = [
        (30, INT, constant(1)),
        (31, BOOL, Atom::Bool(true)),
        (32, ANY, Atom::Nil),
    ];
    let reads = |more: Vec<(u32, RTy, Atom)>, branch: CoreExpr| {
        let lets = between.iter().cloned().chain(more).collect();
        let body = join(0, vec![bind(5, V)], gives(10), all(lets, branch));
        simple(&params, body, ANY)
    };
    let arm = |id: u32, of: &[u32]| all(vec![(id, ANY, call(id, of))], ret(id));
    let branch = || {
        let first = all(vec![(40, INT, part(5, 0))], arm(41, &[40, 30, 31]));
        switch(5, vec![(vec![2], first)], Some(arm(42, &[30, 32])))
    };
    let got = reads(vec![], branch());
    let text = got.core.body.to_string();
    assert!(!text.contains("ctor"), "{text}");
    assert!(got.done.to_string().contains("threaded 2"), "{text}");
    // So is the branch in the body of the next join.
    let inner = join(
        1,
        vec![bind(50, ANY)],
        switch(
            5,
            vec![(
                vec![2],
                all(
                    vec![(40, INT, part(5, 0)), (41, ANY, call(41, &[40, 30]))],
                    jump(1, &[41]),
                ),
            )],
            Some(all(vec![(42, ANY, call(42, &[31]))], jump(1, &[42]))),
        ),
        arm(43, &[50, 32]),
    );
    let got = reads(vec![], inner);
    assert!(!got.core.body.to_string().contains("ctor"));
    // What does anything, reads what the join gives, or is another's branch, stays.
    for more in [
        vec![(33, ANY, call(33, &[]))],
        vec![(33, INT, prim(PrimOp::IntAdd, &[2, 2]))],
    ] {
        let got = reads(more, branch());
        assert!(got.core.body.to_string().contains("ctor"));
    }
    let other = switch(
        3,
        vec![(vec![2], arm(44, &[5, 30]))],
        Some(arm(45, &[5, 32])),
    );
    let lets = between.to_vec();
    let body = join(0, vec![bind(5, V)], gives(10), all(lets, other));
    let with_v: Vec<_> = params.into_iter().chain([(3, V)]).collect();
    let got = simple(&with_v, body, ANY);
    assert!(lines(&got)[0].starts_with("join j0"));
    assert!(!got.done.to_string().contains("moved"));
    // So does what is in front of a join that branches on something else.
    let other = join(
        1,
        vec![bind(50, V)],
        iff(
            0,
            jump(1, &[5]),
            all(vec![(51, V, call(51, &[]))], jump(1, &[51])),
        ),
        arm(43, &[50, 30]),
    );
    let got = reads(vec![], other);
    assert!(!got.done.to_string().contains("moved"));
}

/// There are no ways past a switch of many cases.
#[test]
fn a_switch_of_many_cases_is_not_gone_past() {
    for (n, gone_past) in [(64u16, true), (65, false)] {
        let arms = (0..n).map(|i| {
            let id = 100 + u32::from(i);
            (vec![i], all(vec![(id, ANY, call(id, &[]))], ret(id)))
        });
        let cases = Cases::Variant {
            ty: OF_MANY,
            arms: arms.collect(),
        };
        let cont = switch_on(5, cases, Some(ret(1)));
        let first = made(vref(OF_MANY.0, 0), &[]);
        let known = all(vec![(6, MANY, first)], jump(0, &[6]));
        let body = join(0, vec![bind(5, MANY)], iff(0, known, jump(0, &[2])), cont);
        let params = [(0, BOOL), (1, ANY), (2, MANY)];
        let done = simple(&params, body, ANY).done.to_string();
        assert_eq!(done.contains("threaded 1"), gone_past, "{n} {done}");
    }
}

/// An arm that reads the value whole is looked through for that once, however many jumps
/// would go there, and the arm that a jump cannot go to is no way for any.
#[test]
fn an_arm_is_looked_through_once() {
    let n = 30_000u32;
    let cases = (0..n).map(|i| {
        let id = 1_000_000 + i;
        let e = all(vec![(id, V, made(v(2), &[2, 1]))], jump(0, &[id]));
        (vec![i64::from(i)], e)
    });
    let body = switch_on(2, Cases::Int(cases.collect()), Some(ret(1)));
    // It takes long to look through.
    let lets = (0..1000).map(|i| (10 + i, ANY, call(0, &[1; 1000])));
    let lets = lets.chain([(9, ANY, call(1, &[5]))]);
    let arm = all(lets.collect(), ret(9));
    let cont = switch(5, vec![(vec![2], arm)], Some(ret(1)));
    let (pool, shapes, mut consts) = (pool(), shapes(), consts());
    let around = Around {
        pool: &pool,
        shapes: &shapes,
        quiet: QUIET,
    };
    let params = vec![bind(1, ANY), bind(2, INT)];
    let mut f = lowered(func(params, join(0, vec![bind(5, V)], body, cont), ANY));
    let outcome = simplify(around, &mut consts, &mut f, Body::Function, None);
    let Ok(Outcome::Done(Done { rules: done, .. })) = outcome else {
        panic!("it is well made");
    };
    assert_eq!(done.to_string(), "nothing");
}

/// Joins in the bodies of joins get little deeper for the ways past them.
#[test]
fn ways_past_joins_are_no_deep_nest() {
    let large = std::thread::Builder::new().stack_size(64 << 20);
    let run = large.spawn(|| {
        let mut body = ret(0);
        for i in 0..100 {
            let at = 100 + 20 * i;
            let asked = |id| (id, BOOL, call(0, &[]));
            let known = |id, b| all(vec![(id, BOOL, Atom::Bool(b))], jump(i, &[id]));
            let either = iff(at + 1, jump(i, &[at + 2]), jump(i, &[at + 3]));
            let either = all(vec![asked(at + 1), asked(at + 2), asked(at + 3)], either);
            let either = iff(at + 4, known(at + 5, false), either);
            let either = iff(at + 6, known(at + 7, true), either);
            let starts = all(
                vec![asked(at), asked(at + 4), asked(at + 6)],
                iff(at, body, either),
            );
            let done = |id| all(vec![(id, ANY, call(1, &[]))], ret(id));
            let cont = iff(at + 8, done(at + 9), done(at + 10));
            body = join(i, vec![bind(at + 8, BOOL)], starts, cont);
        }
        let deepest = |text: &str| {
            let deep = text.lines().map(|l| l.len() - l.trim_start().len());
            deep.max().unwrap_or(0) / 2
        };
        let was = deepest(&body.to_string());
        let got = simple(&[(0, ANY)], body, ANY);
        let now = deepest(&got.core.body.to_string());
        assert!(now <= was + 8, "{was} {now}");
    });
    run.expect("a thread").join().expect("it ends");
}

/// A join's parameters are held from where the first jump writes them.
#[test]
fn a_joins_parameters_are_held() {
    let ids: Vec<u32> = (100..200).collect();
    let params: Vec<CoreBind> = ids.iter().map(|l| bind(*l, ANY)).collect();
    let body = jump(0, &vec![0; ids.len()]);
    let cont = all(vec![(1, ANY, call(0, &ids))], ret(1));
    let f = func(vec![bind(0, ANY)], join(0, params, body, cont), ANY);
    assert_eq!(super::held::most(&f), 101);
}

/// A join whose value the body of another branches on goes in there, so that it is seen
/// that the one goes on with the other.
#[test]
fn a_join_goes_in_the_body_that_branches_on_it() {
    let params = [(0, BOOL), (1, BOOL), (2, ANY), (3, ANY)];
    let known = |b, id| all(vec![(id, BOOL, Atom::Bool(b))], jump(0, &[id]));
    let inner = iff(0, jump(0, &[1]), known(true, 10));
    let outer = iff(5, jump(1, &[2]), jump(1, &[3]));
    let rest = all(vec![(9, ANY, call(0, &[6]))], ret(9));
    let body = join(
        0,
        vec![bind(5, BOOL)],
        inner,
        join(1, vec![bind(6, ANY)], outer, rest),
    );
    let got = simple(&params, body, ANY);
    let text = lines(&got);
    assert!(text[0].starts_with("join j1(%6)"), "{text:?}");
    assert!(got.done.to_string().contains("moved 1"), "{}", got.done);
    assert!(
        !text
            .iter()
            .any(|l| l.contains("= true") || l.contains("%5")),
        "{text:?}"
    );
    // Not when it is read behind that.
    let inner = iff(0, jump(0, &[1]), known(true, 10));
    let outer = iff(5, jump(1, &[2]), jump(1, &[3]));
    let rest = all(vec![(9, ANY, call(0, &[6, 5]))], ret(9));
    let body = join(
        0,
        vec![bind(5, BOOL)],
        inner,
        join(1, vec![bind(6, ANY)], outer, rest),
    );
    let got = simple(&params, body, ANY);
    assert!(lines(&got)[0].starts_with("join j0(%5)"));
    assert!(!got.done.to_string().contains("moved"), "{}", got.done);
    // It is counted where nothing else is done.
    let inner = iff(0, jump(0, &[1]), jump(0, &[7]));
    let outer = iff(5, jump(1, &[2]), jump(1, &[3]));
    let rest = all(vec![(9, ANY, call(0, &[6]))], ret(9));
    let body = join(
        0,
        vec![bind(5, BOOL)],
        inner,
        join(1, vec![bind(6, ANY)], outer, rest),
    );
    let params = [(0, BOOL), (1, BOOL), (2, ANY), (3, ANY), (7, BOOL)];
    let got = simple(&params, body, ANY);
    let text = lines(&got);
    assert!(text[0].starts_with("join j1(%6)"), "{text:?}");
    assert_eq!(text[1], "  join j0(%5) after");
}

/// A jump to a jump goes where that does, unless a branch goes straight to it. What it
/// writes is there once then.
#[test]
fn a_jump_to_a_jump_goes_where_that_does() {
    let params = [(0, BOOL), (1, ANY), (2, ANY), (3, BOOL), (4, BOOL)];
    let around = |inner, further: &[u32]| {
        let rest = all(vec![(9, ANY, call(0, &[6, 7]))], ret(9));
        let inner = join(1, vec![bind(5, ANY)], inner, jump(0, further));
        let body = iff(3, inner, jump(0, &[1, 1]));
        let outer = vec![bind(6, ANY), bind(7, ANY)];
        simple(&params, join(0, outer, body, rest), ANY)
    };
    let made = |id, f| all(vec![(id, ANY, call(f, &[]))], jump(1, &[id]));
    let last = || iff(4, jump(1, &[2]), made(10, 1));
    let got = around(iff(0, made(11, 2), last()), &[2, 5]);
    let text = got.core.body.to_string();
    assert_eq!(text.matches("join").count(), 1, "{text}");
    for passed in ["%2, %2", "%2, %10", "%2, %11"] {
        assert!(text.contains(&format!("jump j0({passed})")), "{text}");
    }
    assert_eq!(got.done.to_string(), "threaded 3, dead 1");
    // The one that is in the arm of an `If` that it goes to when it is not so, in the
    // case of a switch, or where a probe finds nothing. The arm it runs on into does not
    // count, and nor does one that does something first.
    let many = |i: u16| {
        let v = (vec![i64::from(i)], jump(1, &[2]));
        switch_on(1, Cases::Int(vec![v]), Some(made(12, 3)))
    };
    let get = |hit, miss| probe(ProbeOp::ArrayGet, &[1, 2], None, hit, miss);
    let hit = || all(vec![(13, ANY, call(4, &[]))], jump(1, &[13]));
    for (inner, stays) in [
        (iff(0, last(), jump(1, &[1])), true),
        (iff(0, last(), many(3)), true),
        (iff(0, last(), get(hit(), jump(1, &[1]))), true),
        (iff(0, last(), get(jump(1, &[1]), hit())), false),
    ] {
        let got = around(inner, &[2, 5]);
        let text = got.core.body.to_string();
        let joins = if stays { 2 } else { 1 };
        assert_eq!(text.matches("join").count(), joins, "{text}");
        assert_eq!(text.matches("jump j0(%2, %5)").count(), joins - 1, "{text}");
    }
    // Nothing is written where nothing is passed.
    let rest = all(vec![(9, ANY, call(0, &[]))], ret(9));
    let inner = iff(0, jump(1, &[]), iff(4, ret(1), jump(1, &[])));
    let inner = join(1, vec![], inner, jump(0, &[]));
    let body = join(0, vec![], iff(3, inner, jump(0, &[])), rest);
    let text = simple(&params, body, ANY).core.body.to_string();
    assert_eq!(text.matches("join").count(), 1, "{text}");
    // A branch goes as far as joins that only jump send it.
    for other in [ret(1), jump(8, &[2])] {
        let inner = iff(0, iff(3, last(), other), jump(8, &[1]));
        let inner = join(8, vec![bind(20, ANY)], inner, jump(1, &[20]));
        let text = around(inner, &[2, 5]).core.body.to_string();
        assert_eq!(text.matches("jump j0(%2, %5)").count(), 1, "{text}");
    }
}

/// A jump to a jump that a branch goes straight to goes on where that gets it past what
/// the join behind does, and the others go there together.
#[test]
fn a_jump_to_a_jump_goes_past_what_is_behind_it() {
    let params = [(0, BOOL), (1, BOOL), (2, ANY), (3, ANY), (4, BOOL)];
    let known = |b, id| all(vec![(id, BOOL, Atom::Bool(b))], jump(1, &[id]));
    let either = iff(1, known(true, 10), jump(1, &[1]));
    let inner = iff(0, either, iff(4, jump(1, &[4]), jump(1, &[8])));
    let inner = join(1, vec![bind(5, BOOL)], inner, jump(0, &[5, 2]));
    let arm = |id, f| all(vec![(id, ANY, call(f, &[7]))], ret(id));
    let cont = iff(6, arm(20, 1), arm(21, 2));
    let outer = vec![bind(6, BOOL), bind(7, ANY)];
    let body = iff(3, inner, jump(0, &[1, 3]));
    let params = params.into_iter().chain([(8, BOOL)]).collect::<Vec<_>>();
    let got = simple(&params, join(0, outer, body, cont), ANY);
    let text = got.core.body.to_string();
    // `%1` is false and `%4` is true where they are passed, and nothing is known of `%8`.
    assert!(!text.contains("= true") && !text.contains("%5"), "{text}");
    assert_eq!(text.matches("if %6").count(), 1, "{text}");
    assert!(text.contains("jump j0(%8, %2)"), "{text}");
    for f in 1..3 {
        assert_eq!(text.matches(&format!("call fn#{f}(")).count(), 1, "{text}");
    }
}

#[test]
fn a_binary_of_constants_is_one() {
    let of = |lets: Vec<(u32, RTy, Atom)>, last| {
        let got = simple(&[(0, BITS)], all(lets, ret(last)), BITS);
        (lines(&got), got)
    };
    let int = |id, c| (id, INT, constant(c));
    let bits = |id, n, w| (id, BITS, prim(PrimOp::BinaryFromInt, &[n, w]));
    // 8 and 1 in 8 bits each, and then "ab".
    let lets = vec![
        int(1, 2),
        int(2, 1),
        bits(3, 1, 1),
        bits(4, 2, 1),
        (5, STRING, constant(4)),
        (6, BITS, prim(PrimOp::BinaryFromString, &[5])),
        (7, BITS, prim(PrimOp::BinaryConcatMany, &[3, 4, 6])),
    ];
    let (text, got) = of(lets, 7);
    assert_eq!(text.len(), 2);
    let want = Const::Binary {
        bytes: vec![8, 1, b'a', b'b'],
        bit_len: 32,
    };
    let last = got.consts.all().last();
    assert_eq!(last, Some(&want));
    // Those beside one that is not known are put together.
    let lets = vec![
        int(1, 2),
        int(2, 1),
        bits(3, 1, 1),
        bits(4, 2, 1),
        (7, BITS, prim(PrimOp::BinaryConcatMany, &[3, 4, 0, 4, 3])),
    ];
    let (text, _) = of(lets, 7);
    assert_eq!(text.len(), 4, "{text:?}");
    assert!(
        text[2].starts_with("let %7 = BinaryConcatMany("),
        "{text:?}"
    );
    // Up to 4,096 bits of them are one, as a text or as pieces.
    let text_of = |id, c| {
        vec![
            (id, STRING, constant(c)),
            (id + 1, BITS, prim(PrimOp::BinaryFromString, &[id])),
        ]
    };
    for (c, one) in [(8, true), (9, false)] {
        assert_eq!(
            of(text_of(1, c), 2).1.done.to_string().contains("bits"),
            one
        );
    }
    for (second, one) in [(10, true), (11, false)] {
        let mut lets = text_of(1, 10);
        lets.extend(text_of(3, second));
        lets.push((7, BITS, prim(PrimOp::BinaryConcatMany, &[2, 4])));
        let (text, got) = of(lets, 7);
        assert_eq!(text.len() == 2, one, "{text:?}");
        let last = got.consts.all().last();
        let Some(Const::Binary { bytes, bit_len }) = last else {
            panic!("{last:?}");
        };
        let want = if one { 512 } else { 257 };
        assert_eq!((bytes.len(), *bit_len), (want, 8 * want as u64));
    }
    // A width that is too big stops the run, and is left to.
    let lets = vec![int(1, 7), int(2, 1), bits(3, 2, 1)];
    assert_eq!(of(lets, 3).0.len(), 4);
}

#[test]
fn the_bits_of_a_constant_are_those_of_an_int() {
    let bits = |n, w| super::forward::int_bits(n, w);
    let binary = |bytes: &[u8], bit_len| {
        Some(Const::Binary {
            bytes: bytes.to_vec(),
            bit_len,
        })
    };
    assert_eq!(bits(5, 0), binary(&[], 0));
    assert_eq!(bits(5, -3), None);
    assert_eq!(bits(5, 3), binary(&[0b1010_0000], 3));
    assert_eq!(bits(-1, 9), binary(&[0xFF, 0x80], 9));
    assert_eq!(bits(0x1234, 8), binary(&[0x34], 8));
    assert_eq!(
        bits(-2, 64),
        binary(&[255, 255, 255, 255, 255, 255, 255, 254], 64)
    );
    assert_eq!(bits(1, 65), None);
    // However they come to be beside each other.
    for a in 0..20u32 {
        for b in 0..20u32 {
            let (x, y) = (0x1_2B5C & ((1 << a) - 1), 0x2_9D3A & ((1 << b) - 1));
            let parts = (bits(x, a.into()).unwrap(), bits(y, b.into()).unwrap());
            let got = super::forward::joined_bits(&parts.0, &parts.1);
            let want = bits(x << b | y, (a + b).into());
            assert_eq!(got, want, "{a} {b}");
        }
    }
}

/// A function that would hold too many values is to be left alone.
#[test]
fn a_function_that_would_hold_too_much_is_full() {
    let of = |n: u32| {
        // Two tuples, which are read once both are made.
        let mut lets = Vec::new();
        for t in 0..2 {
            let first = 1000 * (t + 1);
            let elems: Vec<u32> = (first..first + n).collect();
            lets.extend(elems.iter().map(|l| (*l, ANY, call(0, &[]))));
            lets.push((t + 1, PAIR, tuple(&elems)));
        }
        for t in 0..2 {
            let at = u32::try_from(t).unwrap();
            let reads = (0..n).map(|i| {
                let i16 = u16::try_from(i).unwrap();
                (5000 + 1000 * at + i, ANY, elem(at + 1, i16))
            });
            lets.extend(reads);
        }
        let all_reads: Vec<u32> = (0..2 * n).map(|i| 5000 + 1000 * (i / n) + i % n).collect();
        lets.push((9999, ANY, call(1, &all_reads)));
        func(vec![], all(lets, ret(9999)), ANY)
    };
    let outcome = |n| {
        let (pool, shapes, mut consts) = (pool(), shapes(), consts());
        let around = Around {
            pool: &pool,
            shapes: &shapes,
            quiet: QUIET,
        };
        let mut f = lowered(of(n));
        simplify(around, &mut consts, &mut f, Body::Function, None).expect("it is well made")
    };
    assert!(matches!(outcome(90), Outcome::Done(_)));
    assert!(matches!(outcome(110), Outcome::Full { .. }));
}

/// A long spine, long chains of joins and a deep nest take a little stack, and no more
/// for being simplified.
#[test]
fn no_stack_is_used_for_a_functions_length() {
    let small = std::thread::Builder::new().stack_size(512 * 1024);
    let run = small.spawn(|| {
        let n = 20_000;
        // Each join is gone into by one jump, and gives a tuple.
        let mut rest = ret(0);
        for i in 0..n {
            let at = 10 * (i + 1);
            let body = all(
                vec![
                    (at, ANY, call(0, &[0])),
                    (at + 1, INT, call(1, &[])),
                    (at + 2, PAIR, tuple(&[at + 1, at])),
                ],
                jump(i, &[at + 2]),
            );
            let reads = vec![
                (at + 4, INT, elem(at + 3, 0)),
                (at + 5, ANY, elem(at + 3, 1)),
                (at + 6, ANY, call(2, &[at + 4, at + 5])),
            ];
            rest = join(i, vec![bind(at + 3, PAIR)], body, all(reads, rest));
        }
        let (pool, shapes, mut consts) = (pool(), shapes(), consts());
        let around = Around {
            pool: &pool,
            shapes: &shapes,
            quiet: QUIET,
        };
        let mut f = lowered(func(vec![bind(0, ANY)], rest, ANY));
        let outcome = simplify(around, &mut consts, &mut f, Body::Function, None);
        let Ok(Outcome::Done(Done { rules: done, .. })) = outcome else {
            panic!("it is well made");
        };
        let mut e = f.core.body;
        let mut lines = 0;
        // Taken apart by hand, since a `Box` drops what is in it from inside.
        while let Ok((_, rest)) = crate::spine::peel(e) {
            lines += 1;
            e = rest;
        }
        assert_eq!(lines, 3 * n, "{done}");
    });
    run.expect("a thread").join().expect("it ends");
}

/// However many joins one jump goes to each, they are not nested deeper than passes can
/// go.
#[test]
fn what_is_put_at_a_jump_is_no_deep_nest() {
    let large = std::thread::Builder::new().stack_size(64 << 20);
    let run = large.spawn(|| {
        let mut rest = ret(0);
        for i in 0..2000 {
            let at = 10 + i;
            let body = all(
                vec![(at, BOOL, call(0, &[]))],
                iff(at, jump(i, &[]), ret(0)),
            );
            rest = join(i, vec![], body, rest);
        }
        let got = simple(&[(0, ANY)], rest, ANY);
        let depth = lines(&got)
            .iter()
            .map(|l| l.len() - l.trim_start().len())
            .max();
        let depth = depth.unwrap_or(0) / 2;
        assert!(
            (32..=usize::try_from(DEEP).unwrap() + 2).contains(&depth),
            "{depth}"
        );
    });
    run.expect("a thread").join().expect("it ends");
}

#[test]
fn a_function_that_is_not_well_made_is_refused() {
    let (pool, shapes) = (pool(), shapes());
    let around = Around {
        pool: &pool,
        shapes: &shapes,
        quiet: QUIET,
    };
    // One with a jump that nothing takes, or that passes something else than what is taken.
    let refused = |f: &mut Lowered| {
        let mut consts = super::tests::consts();
        let got = simplify(around, &mut consts, f, Body::Function, None);
        got.err().expect("it is refused")
    };
    let body = join(0, vec![bind(1, ANY)], jump(0, &[0, 0]), ret(1));
    let mut f = lowered(func(vec![bind(0, ANY)], body, ANY));
    assert_eq!(
        refused(&mut f),
        InternalLinkError::JumpArgs(JoinId(0)).into()
    );
    let mut f = lowered(func(vec![bind(0, ANY)], jump(3, &[0]), ANY));
    assert_eq!(
        refused(&mut f),
        InternalLinkError::UnboundJoin(JoinId(3)).into()
    );
    // So is one that has no number left for a join.
    let cont = iff(1, ret(0), ret(2));
    let known = |id, b| all(vec![(id, BOOL, Atom::Bool(b))], jump(0, &[id]));
    let body = join(
        0,
        vec![bind(1, BOOL)],
        iff(3, known(4, true), known(5, false)),
        cont,
    );
    let params = vec![bind(0, ANY), bind(2, ANY), bind(3, BOOL)];
    let mut f = lowered(func(params, body, ANY));
    f.joins = u32::MAX;
    assert_eq!(refused(&mut f), LinkError::TooMany(Table::Joins));
    // So is one with a local that has no type.
    let body = all(vec![(1, ANY, Atom::Local(local(77)))], ret(1));
    let mut f = lowered(func(vec![bind(0, ANY)], body, ANY));
    let untyped = InternalLinkError::UntypedLocal(local(77));
    assert_eq!(refused(&mut f), untyped.into());
}

/// A probe's arms know what is in front of it, and not what is in each other.
#[test]
fn the_arms_of_a_probe_know_what_is_in_front() {
    let params = [(0, S), (1, ANY), (2, INT)];
    let arm = |id| {
        all(
            vec![(id, ANY, part(0, 1)), (id + 1, ANY, call(0, &[id]))],
            ret(id + 1),
        )
    };
    let asked = |first: bool| {
        let probe = probe(
            ProbeOp::ArrayGet,
            &[1, 2],
            Some(bind(3, ANY)),
            arm(10),
            arm(20),
        );
        match first {
            true => all(vec![(5, ANY, part(0, 1)), (6, ANY, call(1, &[5]))], probe),
            false => probe,
        }
    };
    for (first, reads) in [(true, 1), (false, 2)] {
        let got = simple(&params, asked(first), ANY);
        assert_eq!(got.core.body.to_string().matches("Field(").count(), reads);
    }
}

/// Workers are made once every body is final, so the simplifier refuses a body that calls one or
/// gives back parts.
#[test]
fn a_body_with_parts_is_refused() {
    let (pool, shapes, mut consts) = (pool(), shapes(), consts());
    let call_parts = CoreExpr::LetParts {
        binds: vec![bind(1, INT), bind(2, INT)],
        callee: Callee::Known(FuncIdx(0)),
        args: vec![local(0)],
        body: Box::new(ret(1)),
    };
    let give_back = CoreExpr::RetParts(vec![local(0), local(0)]);
    for body in [call_parts, give_back] {
        let around = Around {
            pool: &pool,
            shapes: &shapes,
            quiet: QUIET,
        };
        let mut f = lowered(func(vec![bind(0, INT)], body, INT));
        let got = simplify(around, &mut consts, &mut f, Body::Function, None);
        let too_soon = LinkError::from(InternalLinkError::PartsTooSoon);
        assert_eq!(got.err(), Some(too_soon));
    }
}
