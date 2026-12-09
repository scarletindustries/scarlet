use super::*;
use crate::core_ir::{
    Abi, CaptureIdx, ConstId, FloatKey, Intrinsic, Origin, Simplified, TypeNames, VariantNames,
};
use crate::rty::{PrimIds, ResolvedPool};

type Expr = CoreExpr<Counted>;

const CELL: RTy = RTy(0);
const WORD: RTy = RTy(1);
const PAIR: RTy = RTy(2);
const VAR: RTy = RTy(3);
/// The type with constructors of three fields, of none, of two and of none.
const T: TypeId = TypeId(7);
/// One with a single constructor, of two fields, one with a single constructor of none, and one
/// that the program says nothing of.
const RECORD: RTy = RTy(4);
const UNIT: RTy = RTy(5);
const OTHER: RTy = RTy(6);
/// A tuple of a cell and a word, and one of nine cells.
const MIXED: RTy = RTy(7);
const NINE: RTy = RTy(8);
/// A tuple of one cell.
const SINGLE: RTy = RTy(9);

fn program(params: &[RTy], body: Expr) -> Program {
    let mut pool = ResolvedPool::new(PrimIds::default());
    assert_eq!(pool.mk_con(T, Repr::Counted, &[]), Ok(CELL));
    assert_eq!(pool.mk_con(TypeId(8), Repr::Word, &[]), Ok(WORD));
    assert_eq!(pool.mk_tuple(&[CELL, CELL]), Ok(PAIR));
    assert_eq!(pool.mk_bound(0), Ok(VAR));
    assert_eq!(pool.mk_con(TypeId(9), Repr::Counted, &[]), Ok(RECORD));
    assert_eq!(pool.mk_con(TypeId(10), Repr::Counted, &[]), Ok(UNIT));
    assert_eq!(pool.mk_con(TypeId(11), Repr::Counted, &[]), Ok(OTHER));
    assert_eq!(pool.mk_tuple(&[CELL, WORD]), Ok(MIXED));
    assert_eq!(pool.mk_tuple(&[CELL; 9]), Ok(NINE));
    assert_eq!(pool.mk_tuple(&[CELL]), Ok(SINGLE));
    let params = params.iter().zip(0..).map(|(ty, i)| bind(i, *ty)).collect();
    let function = |params, body| LoweredFn {
        module: "m".to_string(),
        name: "f".to_string(),
        core: CoreFn {
            params,
            body,
            ret_ty: CELL,
            results: Results::One,
        },
        simplified: Simplified::default(),
        holds: BTreeSet::new(),
        origin: Origin::Source,
        within: Default::default(),
        borrows: None,
    };
    let variant = |n: usize| VariantNames {
        name: "V".to_string(),
        fields: (0..n).map(|i| i.to_string()).collect(),
    };
    let names = |variants: &[usize]| TypeNames {
        name: "T".to_string(),
        variants: variants.iter().copied().map(variant).collect(),
    };
    let v = v(0);
    Program {
        fns: [
            function(params, body),
            function(vec![bind(0, CELL), bind(1, CELL)], CoreExpr::NoArm),
        ]
        .into_iter()
        .collect(),
        consts: Vec::new(),
        inits: Vec::new(),
        toplevel: function(Vec::new(), CoreExpr::NoArm),
        main: None,
        globals: 0,
        types: [
            (T, names(&[3, 0, 2, 0])),
            (TypeId(9), names(&[2])),
            (TypeId(10), names(&[0])),
        ]
        .into(),
        abi: Abi {
            some: v,
            none: v,
            ok: v,
            err: v,
            radix: None,
            io: None,
            json: None,
            http: None,
            address: None,
            net: None,
            tls: None,
        },
        pool,
    }
}

/// What is wrong with a function of `params` that does `body`.
fn wrong(params: &[RTy], body: Expr) -> Option<Wrong> {
    let program = program(params, body);
    verify(&program).err().map(|why| why.wrong)
}

fn bind(id: u32, ty: RTy) -> CoreBind {
    CoreBind::new(LocalId(id), ty)
}

fn l(id: u32) -> LocalId {
    LocalId(id)
}

fn give(id: u32) -> Use {
    Use::give(l(id))
}

fn lend(id: u32) -> Use {
    Use::lend(l(id))
}

fn copy(id: u32) -> Use {
    Use::copy(l(id))
}

fn v(variant_idx: u16) -> VariantRef {
    VariantRef {
        type_id: T,
        variant_idx,
    }
}

fn ret(id: u32) -> Expr {
    CoreExpr::Ret(give(id))
}

fn bound(id: u32, ty: RTy, rhs: Atom<Counted>, body: Expr) -> Expr {
    CoreExpr::Let {
        bind: bind(id, ty),
        rhs,
        body: Box::new(body),
    }
}

fn drop(ids: &[u32], body: Expr) -> Expr {
    CoreExpr::Drop {
        rc: (),
        locals: ids.iter().copied().map(LocalId).collect(),
        body: Box::new(body),
    }
}

fn prim(op: PrimOp, args: &[Use]) -> Atom<Counted> {
    let args = args.to_vec();
    Atom::PrimOp { op, args }
}

fn tuple(args: &[Use]) -> Atom<Counted> {
    prim(PrimOp::MakeTuple, args)
}

fn call(args: &[Use]) -> Atom<Counted> {
    Atom::Call {
        callee: Callee::Known(FuncIdx(1)),
        args: args.to_vec(),
    }
}

fn iff(cond: u32, then: Expr, els: Expr) -> Expr {
    CoreExpr::If {
        cond: lend(cond),
        then: Box::new(then),
        els: Box::new(els),
    }
}

fn join(id: u32, params: &[(u32, RTy)], body: Expr, cont: Expr) -> Expr {
    CoreExpr::Join {
        id: JoinId(id),
        params: params.iter().map(|(id, ty)| bind(*id, *ty)).collect(),
        cont: Box::new(cont),
        body: Box::new(body),
    }
}

fn jump(to: u32, args: &[Use]) -> Expr {
    CoreExpr::Jump {
        to: JoinId(to),
        args: args.to_vec(),
    }
}

fn switch(scrut: u32, arms: Vec<(Vec<u16>, Expr)>, default: Option<Expr>) -> Expr {
    CoreExpr::Switch {
        scrut: lend(scrut),
        cases: Cases::Variant { ty: T, arms },
        default: default.map(Box::new),
    }
}

fn probe(op: ProbeOp, args: &[Use], binds: &[Option<u32>], hit: Expr, miss: Expr) -> Expr {
    CoreExpr::Probe {
        op,
        args: args.to_vec(),
        binds: binds.iter().map(|b| b.map(|b| bind(b, CELL))).collect(),
        hit: Box::new(hit),
        miss: Box::new(miss),
    }
}

fn open(cell: u32, variant: u16, fields: &[(u16, u32)], body: Expr) -> Expr {
    CoreExpr::Open {
        rc: (),
        cell: l(cell),
        whole: Whole::Ctor(v(variant)),
        fields: fields.iter().map(|(i, b)| (*i, bind(*b, CELL))).collect(),
        body: Box::new(body),
    }
}

/// A looking place is lent to or given to, and a keeping one is given to or copied to.
#[test]
fn a_mark_is_one_that_its_place_takes() {
    let looks = |x: Use, rest| bound(1, CELL, prim(PrimOp::ArrayLen, &[x]), rest);
    let rest = || drop(&[1], ret(0));
    assert_eq!(wrong(&[CELL], looks(lend(0), rest())), None);
    let given = looks(give(0), ret(1));
    assert_eq!(wrong(&[CELL], given), None);
    let marked = |x, takes| Some(Wrong::Marked(x, takes));
    assert_eq!(
        wrong(&[CELL], looks(copy(0), rest())),
        marked(copy(0), Takes::Looks)
    );
    let shares = |x: Use| bound(1, CELL, prim(PrimOp::ToString, &[x]), drop(&[0], ret(1)));
    assert_eq!(wrong(&[CELL], shares(lend(0))), None);
    assert_eq!(
        wrong(&[CELL], shares(copy(0))),
        marked(copy(0), Takes::Shares)
    );
    let keeps = |x: Use, rest| bound(1, CELL, tuple(&[x]), rest);
    assert_eq!(wrong(&[CELL], keeps(copy(0), rest())), None);
    assert_eq!(wrong(&[CELL], keeps(give(0), ret(1))), None);
    assert_eq!(
        wrong(&[CELL], keeps(lend(0), rest())),
        marked(lend(0), Takes::Keeps)
    );
    // What is returned, passed and jumped with is kept.
    let lent = || vec![lend(0)];
    assert_eq!(
        wrong(&[CELL], CoreExpr::Ret(lend(0))),
        marked(lend(0), Takes::Keeps)
    );
    let tail = |args| CoreExpr::TailCall {
        callee: Callee::Self_,
        args,
    };
    assert_eq!(wrong(&[CELL], tail(lent())), marked(lend(0), Takes::Keeps));
    assert_eq!(wrong(&[CELL], tail(vec![give(0)])), None);
    let joined = join(0, &[(1, CELL)], jump(0, &lent()), ret(1));
    assert_eq!(wrong(&[CELL], joined), marked(lend(0), Takes::Keeps));
    // A test only looks, and what a way of it gives up it gives up for itself.
    let test = |x: Use| CoreExpr::If {
        cond: x,
        then: Box::new(ret(0)),
        els: Box::new(ret(0)),
    };
    assert_eq!(wrong(&[CELL], test(lend(0))), None);
    for x in [give(0), copy(0)] {
        assert_eq!(wrong(&[CELL], test(x)), marked(x, Takes::Looks));
        let get = [lend(0), x];
        let asks = probe(ProbeOp::ArrayGet, &get, &[None], ret(0), ret(0));
        assert_eq!(wrong(&[CELL], asks), marked(x, Takes::Looks));
    }
}

/// Every local is bound in one place, and named only where it is in scope.
#[test]
fn a_local_is_bound_once_and_named_in_its_scope() {
    let made = |id, rest| bound(id, CELL, Atom::Nil, rest);
    assert_eq!(wrong(&[], made(1, ret(1))), None);
    assert_eq!(wrong(&[], ret(1)), Some(Wrong::OutOfScope(l(1))));
    let twice = made(1, made(1, ret(1)));
    assert_eq!(wrong(&[], twice), Some(Wrong::BoundTwice(l(1))));
    assert_eq!(
        wrong(&[CELL], made(0, ret(0))),
        Some(Wrong::BoundTwice(l(0)))
    );
    // In one branch and the other, and in one and read in the other.
    let both = iff(0, made(1, ret(1)), made(1, ret(1)));
    assert_eq!(wrong(&[WORD], both), Some(Wrong::BoundTwice(l(1))));
    let other = iff(0, made(1, ret(1)), ret(1));
    assert_eq!(wrong(&[WORD], other), Some(Wrong::OutOfScope(l(1))));
    // In the body of a join and read behind it.
    let behind = join(0, &[], made(1, drop(&[1], jump(0, &[]))), ret(1));
    assert_eq!(wrong(&[], behind), Some(Wrong::OutOfScope(l(1))));
    // One and the same number in two functions is two locals.
    let mut two = program(&[], made(1, ret(1)));
    let again = two.fns.get(FuncIdx(0)).expect("it is there").clone();
    two.inits.push(again);
    assert!(verify(&two).is_ok());
}

/// What is given or dropped is named no more, and of the operands of one node that are one
/// local only the last may be given.
#[test]
fn what_has_ended_is_named_no_more() {
    let ended = |id| Some(Wrong::Ended(l(id)));
    let pair = |a, b, rest| bound(1, CELL, tuple(&[a, b]), rest);
    assert_eq!(wrong(&[CELL], pair(copy(0), give(0), ret(1))), None);
    assert_eq!(wrong(&[CELL], pair(give(0), give(0), ret(1))), ended(0));
    assert_eq!(wrong(&[CELL], pair(give(0), copy(0), ret(1))), ended(0));
    let mul = |a, b| bound(1, CELL, prim(PrimOp::IntMul, &[a, b]), ret(1));
    assert_eq!(wrong(&[CELL], mul(lend(0), give(0))), None);
    assert_eq!(wrong(&[CELL], mul(give(0), lend(0))), ended(0));
    let first = pair(copy(0), give(0), drop(&[1], ret(0)));
    assert_eq!(wrong(&[CELL], first), ended(0));
    let not_owned = Some(Wrong::NotOwned(l(0)));
    let drops = |ids: &[u32]| drop(ids, bound(1, CELL, Atom::Nil, ret(1)));
    assert_eq!(wrong(&[CELL], drops(&[0])), None);
    assert_eq!(wrong(&[CELL], drops(&[0, 0])), not_owned);
    assert_eq!(wrong(&[CELL], drop(&[0], drops(&[0]))), not_owned);
    assert_eq!(wrong(&[CELL], drop(&[0], ret(0))), ended(0));
    // A variable's value may be a cell, and a value of a type with none is never dropped.
    assert_eq!(wrong(&[VAR], drops(&[0])), None);
    assert_eq!(wrong(&[WORD], drops(&[0])), not_owned);
    // What is called comes in front of what it is called with.
    let value = |f, arg| {
        let callee = Callee::Local(f);
        let args = vec![arg];
        bound(1, CELL, Atom::Call { callee, args }, ret(1))
    };
    assert_eq!(wrong(&[CELL], value(copy(0), give(0))), None);
    assert_eq!(wrong(&[CELL], value(give(0), copy(0))), ended(0));
    // The base of an update comes in front of what it sets.
    let update = |base, set| {
        let sets = vec![(1, set)];
        let variant = v(0);
        let update = Atom::Update {
            base,
            variant,
            sets,
        };
        bound(1, CELL, update, ret(1))
    };
    assert_eq!(wrong(&[CELL], update(copy(0), give(0))), None);
    assert_eq!(wrong(&[CELL], update(give(0), copy(0))), ended(0));
}

/// A value whose type has no cells has no reference, so nothing is asked of how it is
/// passed, but that a place that looks is lent to.
#[test]
fn nothing_is_counted_of_a_word() {
    let pair = |a, b, rest| bound(1, CELL, tuple(&[a, b]), rest);
    for (a, b) in [(give(0), give(0)), (give(0), copy(0)), (copy(0), copy(0))] {
        let again = bound(2, CELL, tuple(&[give(0), give(1)]), ret(2));
        assert_eq!(wrong(&[WORD], pair(a, b, again)), None);
    }
    let not = |x| bound(1, WORD, prim(PrimOp::Not, &[x]), ret(0));
    assert_eq!(wrong(&[WORD], not(lend(0))), None);
    assert_eq!(
        wrong(&[WORD], not(copy(0))),
        Some(Wrong::Marked(copy(0), Takes::Looks))
    );
}

/// At an end nothing is left, whatever the end is.
#[test]
fn nothing_is_left_where_a_function_ends() {
    let left = |id| Some(Wrong::Left(l(id)));
    assert_eq!(wrong(&[CELL, CELL], ret(0)), left(1));
    assert_eq!(wrong(&[CELL, WORD], ret(0)), None);
    assert_eq!(wrong(&[CELL, CELL], drop(&[1], ret(0))), None);
    assert_eq!(wrong(&[CELL], CoreExpr::Ret(copy(0))), left(0));
    let tail = |args: &[Use]| CoreExpr::TailCall {
        callee: Callee::Known(FuncIdx(1)),
        args: args.to_vec(),
    };
    assert_eq!(wrong(&[CELL, CELL], tail(&[give(0), give(1)])), None);
    assert_eq!(wrong(&[CELL, CELL], tail(&[copy(0), give(0)])), left(1));
    assert_eq!(wrong(&[CELL], tail(&[copy(0), copy(0)])), left(0));
    // A run that stops has given up nothing.
    assert_eq!(wrong(&[CELL], CoreExpr::NoArm), None);
    // Each way for itself.
    let some = iff(1, drop(&[0], ret(1)), ret(0));
    assert_eq!(wrong(&[CELL, WORD], some), None);
    let some = iff(1, ret(1), ret(0));
    assert_eq!(wrong(&[CELL, WORD], some), left(0));
    // A result that nothing reads.
    let unread = |rest| bound(1, CELL, call(&[give(0), copy(0)]), rest);
    assert_eq!(wrong(&[CELL], unread(ret(0))), Some(Wrong::Ended(l(0))));
    let unread = |rest| bound(1, CELL, call(&[copy(0), copy(0)]), rest);
    assert_eq!(wrong(&[CELL], unread(ret(0))), left(1));
    assert_eq!(wrong(&[CELL], unread(drop(&[1], ret(0)))), None);
}

/// Every jump to a join leaves the same, and its continuation goes on with that.
#[test]
fn every_jump_to_a_join_leaves_the_same() {
    let two = |then, els, cont| {
        let body = join(0, &[], iff(1, then, els), cont);
        wrong(&[CELL, WORD], body)
    };
    let go = || jump(0, &[]);
    let differ = Some(Wrong::JumpsDiffer(JoinId(0)));
    assert_eq!(two(go(), go(), ret(0)), None);
    assert_eq!(two(drop(&[0], go()), drop(&[0], go()), ret(1)), None);
    assert_eq!(two(drop(&[0], go()), go(), ret(1)), differ);
    assert_eq!(two(go(), drop(&[0], go()), ret(0)), differ);
    assert_eq!(two(go(), go(), ret(1)), Some(Wrong::Left(l(0))));
    let ended = Some(Wrong::Ended(l(0)));
    assert_eq!(two(drop(&[0], go()), drop(&[0], go()), ret(0)), ended);
    // What the body made is left by no jump, and a way that ends is no matter.
    let made = |rest| bound(2, CELL, Atom::Nil, rest);
    assert_eq!(two(made(go()), go(), ret(0)), Some(Wrong::Left(l(2))));
    assert_eq!(two(made(drop(&[2], go())), go(), ret(0)), None);
    assert_eq!(two(ret(0), go(), ret(0)), None);
    assert_eq!(two(CoreExpr::NoArm, go(), ret(0)), None);
    // One local for another is the same number and is not the same.
    let one_each = |a: u32, b: u32| {
        let body = iff(2, drop(&[a], go()), drop(&[b], go()));
        wrong(&[CELL, CELL, WORD], join(0, &[], body, ret(1)))
    };
    assert_eq!(one_each(0, 0), None);
    assert_eq!(one_each(0, 1), differ);
    // Arguments are kept, and what is passed on may be held too.
    let args = |args: &[Use], cont| {
        let body = join(0, &[(5, CELL)], jump(0, args), cont);
        wrong(&[CELL], body)
    };
    assert_eq!(args(&[give(0)], ret(5)), None);
    assert_eq!(args(&[copy(0)], drop(&[5], ret(0))), None);
    assert_eq!(args(&[copy(0)], ret(5)), Some(Wrong::Left(l(0))));
    assert_eq!(args(&[], ret(5)), Some(Wrong::JumpArgs(JoinId(0))));
    let two = [copy(0), give(0)];
    assert_eq!(args(&two, ret(5)), Some(Wrong::JumpArgs(JoinId(0))));
}

/// A jump past a join leaves what the one further out takes, and nothing of what was made
/// between.
#[test]
fn a_jump_may_go_past_a_join() {
    let body = |inner_made: Expr, inner: Expr| {
        let inner = join(1, &[], iff(1, inner_made, inner), drop(&[0], jump(0, &[])));
        join(0, &[], bound(2, CELL, Atom::Nil, inner), ret(1))
    };
    let of = |past: Expr, inner: Expr| wrong(&[CELL, WORD], body(past, inner));
    let out = |ids: &[u32]| drop(ids, jump(0, &[]));
    let on = |ids: &[u32]| drop(ids, jump(1, &[]));
    assert_eq!(of(out(&[0, 2]), on(&[2])), None);
    // The inner join's continuation is checked first, so that is what differs.
    let differ = Some(Wrong::JumpsDiffer(JoinId(0)));
    assert_eq!(of(out(&[2]), on(&[2])), differ);
    assert_eq!(of(out(&[0]), on(&[2])), Some(Wrong::Left(l(2))));
    assert_eq!(of(out(&[0, 2]), jump(1, &[])), Some(Wrong::Left(l(2))));
}

/// A jump goes forward, to a join that is around it.
#[test]
fn a_jump_names_a_join_around_it() {
    let none = Some(Wrong::NoJoin(JoinId(3)));
    let go = || jump(3, &[]);
    assert_eq!(wrong(&[], go()), none);
    assert_eq!(wrong(&[], join(3, &[], go(), go())), none);
    let beside = join(4, &[], join(3, &[], jump(4, &[]), jump(4, &[])), go());
    assert_eq!(wrong(&[], beside), none);
    let twice = join(3, &[], join(3, &[], go(), go()), CoreExpr::NoArm);
    assert_eq!(wrong(&[], twice), Some(Wrong::JoinTwice(JoinId(3))));
    // Nothing runs a continuation that nothing jumps to.
    assert_eq!(wrong(&[CELL], join(3, &[], ret(0), ret(77))), None);
}

/// A constructor with no fields is no cell in the case that says so, and behind the join it
/// may be one again.
#[test]
fn a_plain_scrutinee_ends_or_not() {
    let of = |body| wrong(&[CELL, WORD], body);
    let arms = |plain: Expr, other: Expr| switch(0, vec![(vec![1, 3], plain)], Some(other));
    assert_eq!(of(arms(ret(1), drop(&[0], ret(1)))), None);
    assert_eq!(of(arms(ret(0), drop(&[0], ret(1)))), None);
    assert_eq!(of(arms(drop(&[0], ret(1)), drop(&[0], ret(1)))), None);
    assert_eq!(of(arms(ret(1), ret(1))), Some(Wrong::Left(l(0))));
    // Two of them, one of which has fields, are not.
    let mixed = switch(0, vec![(vec![1, 0], ret(1))], Some(drop(&[0], ret(1))));
    assert_eq!(of(mixed), Some(Wrong::Left(l(0))));
    // What no case names.
    let rest = |arms: &[u16], last: Expr| {
        let arms = arms.iter().map(|v| (vec![*v], drop(&[0], ret(1))));
        switch(0, arms.collect(), Some(last))
    };
    assert_eq!(of(rest(&[0, 2], ret(1))), None);
    assert_eq!(of(rest(&[0], ret(1))), Some(Wrong::Left(l(0))));
    // Past a join: by one jump it has ended, and by the other it is plain.
    let go = || jump(0, &[]);
    for (a, b) in [
        (go(), drop(&[0], go())),
        (drop(&[0], go()), drop(&[0], go())),
    ] {
        assert_eq!(of(join(0, &[], arms(a, b), ret(1))), None);
    }
    // By every jump it is plain, or it is kept by the other.
    let only = arms(go(), CoreExpr::NoArm);
    assert_eq!(of(join(0, &[], only, ret(1))), None);
    let kept = join(0, &[], arms(go(), go()), ret(0));
    assert_eq!(of(kept), None);
    let kept = join(0, &[], arms(go(), go()), ret(1));
    assert_eq!(of(kept), Some(Wrong::Left(l(0))));
    let turned = switch(0, vec![(vec![0, 2], go())], Some(go()));
    assert_eq!(of(join(0, &[], turned, ret(0))), None);
    let three = switch(
        0,
        vec![(vec![1], go()), (vec![0], drop(&[0], go()))],
        Some(go()),
    );
    let differ = Some(Wrong::JumpsDiffer(JoinId(0)));
    assert_eq!(of(join(0, &[], three, ret(1))), differ);
}

/// A case that a switch around it leaves nothing for is never run.
#[test]
fn a_case_that_cannot_be_is_passed_over() {
    let of = |outer: &[u16], inner: &[u16]| {
        let inner = switch(0, vec![(inner.to_vec(), ret(77))], Some(drop(&[0], ret(1))));
        let last = drop(&[0], ret(1));
        wrong(
            &[CELL, WORD],
            switch(0, vec![(outer.to_vec(), inner)], Some(last)),
        )
    };
    let scope = Some(Wrong::OutOfScope(l(77)));
    assert_eq!(of(&[0], &[2]), None);
    assert_eq!(of(&[0, 1], &[2, 3]), None);
    assert_eq!(of(&[0, 1], &[2, 1]), scope);
    let in_default = |inner: &[u16]| {
        let inner = switch(0, vec![(inner.to_vec(), ret(77))], Some(drop(&[0], ret(1))));
        let first = vec![(vec![0, 1], drop(&[0], ret(1)))];
        wrong(&[CELL, WORD], switch(0, first, Some(inner)))
    };
    assert_eq!(in_default(&[0]), None);
    assert_eq!(in_default(&[2]), scope);
}

/// A cell is taken apart where the frame holds it and a case says which constructor it is.
#[test]
fn a_cell_is_taken_apart_as_what_it_is() {
    let of = |arm: Vec<u16>, body: Expr| {
        let arms = vec![(arm, body)];
        wrong(
            &[CELL],
            switch(0, arms, Some(drop(&[0], bound(9, CELL, Atom::Nil, ret(9))))),
        )
    };
    let opened = |v| Some(Wrong::Opened(l(0), Whole::Ctor(super::tests::v(v))));
    assert_eq!(
        of(vec![0], open(0, 0, &[(0, 1), (2, 2)], drop(&[2], ret(1)))),
        None
    );
    assert_eq!(
        of(vec![0], open(0, 0, &[(0, 1), (2, 2)], ret(1))),
        Some(Wrong::Left(l(2)))
    );
    assert_eq!(of(vec![0], open(0, 2, &[(0, 1)], ret(1))), opened(2));
    assert_eq!(of(vec![0, 2], open(0, 0, &[(0, 1)], ret(1))), opened(0));
    assert_eq!(wrong(&[CELL], open(0, 0, &[(0, 1)], ret(1))), opened(0));
    for fields in [&[][..], &[(3, 1)], &[(1, 1), (0, 2)], &[(1, 1), (1, 2)]] {
        assert_eq!(of(vec![0], open(0, 0, fields, ret(1))), opened(0));
    }
    let twice = open(0, 0, &[(0, 1)], open(0, 0, &[(1, 2)], ret(1)));
    assert_eq!(of(vec![0], twice), Some(Wrong::NotOwned(l(0))));
    let after = open(0, 0, &[(0, 1)], drop(&[1], ret(0)));
    assert_eq!(of(vec![0], after), Some(Wrong::Ended(l(0))));
    // A part that the constructor has not, and one that a tuple has not.
    let part = |i| bound(1, CELL, prim(PrimOp::Field(i), &[give(0)]), ret(1));
    assert_eq!(of(vec![2], part(1)), None);
    assert_eq!(of(vec![2], part(2)), Some(Wrong::NoPart(l(0), 2)));
    // What no case says is not asked.
    assert_eq!(of(vec![0, 2], part(2)), None);
    let elem = |i| bound(1, CELL, prim(PrimOp::TupleField(i), &[give(0)]), ret(1));
    assert_eq!(wrong(&[PAIR], elem(1)), None);
    assert_eq!(wrong(&[PAIR], elem(2)), Some(Wrong::NoPart(l(0), 2)));
    assert_eq!(wrong(&[VAR], elem(2)), None);
}

/// A value whose type has one constructor is taken apart as that, with no case around it.
#[test]
fn a_cell_is_taken_apart_as_the_one_thing_it_can_be() {
    let as_a = |ty: RTy, whole: Whole, fields: &[(u16, u32)]| {
        let names: Vec<Use> = fields.iter().map(|(_, b)| give(*b)).collect();
        let fields = fields.iter().map(|(i, b)| (*i, bind(*b, CELL)));
        let body = CoreExpr::Open {
            rc: (),
            cell: l(0),
            whole,
            fields: fields.collect(),
            body: Box::new(bound(9, PAIR, tuple(&names), ret(9))),
        };
        (wrong(&[ty], body), Wrong::Opened(l(0), whole))
    };
    let open = |ty: RTy, id: i32, variant_idx: u16, fields: &[(u16, u32)]| {
        let variant = VariantRef {
            type_id: TypeId(id),
            variant_idx,
        };
        as_a(ty, Whole::Ctor(variant), fields)
    };
    let tuple_of = |ty: RTy, len: usize, fields: &[(u16, u32)]| as_a(ty, Whole::Tuple(len), fields);
    let fine = |(got, _): (Option<Wrong>, Wrong)| assert_eq!(got, None);
    let refused = |(got, why): (Option<Wrong>, Wrong)| assert_eq!(got, Some(why));
    fine(open(RECORD, 9, 0, &[(0, 1), (1, 2)]));
    fine(open(RECORD, 9, 0, &[(1, 2)]));
    // It has no such field, or no such constructor, or it is of another type.
    refused(open(RECORD, 9, 0, &[(0, 1), (2, 2)]));
    refused(open(RECORD, 9, 0, &[]));
    refused(open(RECORD, 9, 1, &[(0, 1)]));
    refused(open(RECORD, 7, 0, &[(0, 1)]));
    refused(open(UNIT, 10, 0, &[(0, 1)]));
    refused(open(OTHER, 11, 0, &[(0, 1)]));
    refused(open(VAR, 9, 0, &[(0, 1)]));
    refused(open(PAIR, 9, 0, &[(0, 1)]));
    // A tuple is one of as many elements as its type says.
    fine(tuple_of(PAIR, 2, &[(0, 1), (1, 2)]));
    fine(tuple_of(PAIR, 2, &[(1, 2)]));
    fine(tuple_of(NINE, 9, &[(8, 1)]));
    refused(tuple_of(PAIR, 2, &[(2, 1)]));
    refused(tuple_of(PAIR, 2, &[]));
    refused(tuple_of(PAIR, 2, &[(1, 1), (0, 2)]));
    refused(tuple_of(PAIR, 3, &[(0, 1)]));
    refused(tuple_of(PAIR, 1, &[(0, 1)]));
    refused(tuple_of(RECORD, 2, &[(0, 1)]));
    refused(tuple_of(VAR, 2, &[(0, 1)]));
    // With several constructors only a case says which it is.
    refused(open(CELL, 7, 0, &[(0, 1)]));
    // It ends there, and what is lent is not the frame's to take apart.
    let record = VariantRef {
        type_id: TypeId(9),
        variant_idx: 0,
    };
    let opened = |body: Expr| CoreExpr::Open {
        rc: (),
        cell: l(0),
        whole: Whole::Ctor(record),
        fields: vec![(0, bind(1, CELL))],
        body: Box::new(body),
    };
    assert_eq!(
        wrong(&[RECORD], opened(drop(&[0], ret(1)))),
        Some(Wrong::NotOwned(l(0)))
    );
    let lent = lending(&[RECORD], &[0], opened(ret(1)));
    let got = verify(&lent).err().map(|why| why.wrong);
    assert_eq!(got, Some(Wrong::NotOwned(l(0))));
}

/// A probe takes what it keeps on a hit, in order, and a miss leaves it.
#[test]
fn a_probe_takes_what_it_keeps_on_a_hit() {
    let set = |args: &[Use], hit, miss| {
        let body = probe(ProbeOp::ArraySet, args, &[Some(4)], hit, miss);
        wrong(&[CELL, WORD, CELL], body)
    };
    let given = [give(0), lend(1), give(2)];
    assert_eq!(set(&given, ret(4), drop(&[2], ret(0))), None);
    assert_eq!(set(&given, ret(4), ret(0)), Some(Wrong::Left(l(2))));
    let ended = Some(Wrong::Ended(l(0)));
    assert_eq!(set(&given, drop(&[4], ret(0)), drop(&[2], ret(0))), ended);
    let copied = [copy(0), lend(1), give(2)];
    assert_eq!(set(&copied, drop(&[4], ret(0)), drop(&[2], ret(0))), None);
    assert_eq!(
        set(&copied, ret(4), drop(&[2], ret(0))),
        Some(Wrong::Left(l(0)))
    );
    let lent = [lend(0), lend(1), give(2)];
    let marked = Some(Wrong::Marked(lend(0), Takes::Keeps));
    assert_eq!(set(&lent, ret(4), ret(0)), marked);
    // What was found is there on a hit alone.
    let scope = Some(Wrong::OutOfScope(l(4)));
    assert_eq!(set(&given, ret(4), drop(&[0, 2], ret(4))), scope);
    // It looks at an operand behind one that it keeps.
    let slice = |args: &[Use]| {
        let op = ProbeOp::ArraySlice;
        wrong(&[CELL], probe(op, args, &[Some(4)], ret(4), ret(0)))
    };
    assert_eq!(slice(&[give(0), lend(0), lend(0)]), ended);
    let swap = |args: &[Use], found: &[Option<u32>]| {
        let op = ProbeOp::ArraySwap;
        wrong(&[CELL, WORD], probe(op, args, found, ret(4), ret(0)))
    };
    let (xs, at) = (give(0), lend(1));
    assert_eq!(swap(&[xs, at, at], &[Some(4)]), None);
    let marked = Some(Wrong::Marked(lend(0), Takes::Keeps));
    assert_eq!(swap(&[lend(0), at, at], &[Some(4)]), marked);
    let odd = Some(Wrong::Probe(ProbeOp::ArraySwap));
    assert_eq!(swap(&[xs, at], &[Some(4)]), odd);
    assert_eq!(swap(&[xs, at, at], &[Some(4), None]), odd);
    let (op, args) = (ProbeOp::ArrayGet, [lend(0), lend(1)]);
    let get = |found: &[Option<u32>]| probe(op, &args, found, drop(&[0], ret(1)), ret(0));
    assert_eq!(wrong(&[CELL, WORD], get(&[None])), None);
    for found in [&[][..], &[None, None]] {
        assert_eq!(wrong(&[CELL, WORD], get(found)), Some(Wrong::Probe(op)));
    }
    let split = |len, more, from, n: usize| {
        let op = ProbeOp::ArraySplit { len, more, from };
        let body = probe(op, &[give(0)], &vec![None; n], CoreExpr::NoArm, ret(0));
        wrong(&[CELL], body).is_none()
    };
    assert!(split(2, false, 0, 2) && split(2, true, 0, 3) && split(0, false, 0, 0));
    assert!(!split(2, false, 1, 2) && !split(2, true, 0, 4) && !split(0, true, 0, 0));
    assert!(!split(3, false, u32::MAX, 1));
}

/// The cases of a switch are its type's, each once and none left out.
#[test]
fn a_switch_has_each_case_once() {
    let of = |arms: &[&[u16]], default: bool| {
        let arms = arms.iter().map(|v| (v.to_vec(), drop(&[0], ret(1))));
        let default = default.then(|| drop(&[0], ret(1)));
        wrong(&[CELL, WORD], switch(0, arms.collect(), default))
    };
    let cases = Some(Wrong::Cases(l(0)));
    assert_eq!(of(&[&[0, 1], &[2], &[3]], false), None);
    assert_eq!(of(&[&[0]], true), None);
    assert_eq!(of(&[], true), None);
    assert_eq!(of(&[&[0], &[1], &[2]], false), cases);
    assert_eq!(of(&[&[0], &[0]], true), cases);
    assert_eq!(of(&[&[0, 0]], true), cases);
    assert_eq!(of(&[&[0], &[]], true), cases);
    assert_eq!(of(&[&[4]], true), cases);
    assert_eq!(of(&[], false), cases);
    let on = |cases: Cases<Expr>, default: bool| {
        let default = default.then(|| Box::new(drop(&[0], ret(1))));
        let body = CoreExpr::Switch {
            scrut: lend(0),
            cases,
            default,
        };
        wrong(&[CELL, WORD], body)
    };
    let arm = || drop(&[0], ret(1));
    let ints = |a, b| Cases::Int(vec![(vec![a], arm()), (vec![b], arm())]);
    assert_eq!(on(ints(1, 2), true), None);
    assert_eq!(on(ints(1, 2), false), cases);
    assert_eq!(on(ints(1, 1), true), cases);
    let keys = [0.0, -0.0].map(FloatKey::new).to_vec();
    assert_eq!(on(Cases::Float(vec![(keys, arm())]), true), cases);
    let texts = Cases::Text(vec![(vec![ConstId(3), ConstId(3)], arm())]);
    assert_eq!(on(texts, true), cases);
    // A type that the program does not list.
    let other = Cases::Variant {
        ty: TypeId(99),
        arms: vec![(vec![0], arm())],
    };
    assert_eq!(on(other, true), cases);
    // A default that nothing is left for is not run.
    let arms = |last| switch(0, vec![(vec![0, 1, 2, 3], drop(&[0], ret(1)))], Some(last));
    assert_eq!(wrong(&[CELL, WORD], arms(ret(77))), None);
}

/// A call by name passes what its function takes, and a closure is of a function there is.
#[test]
fn a_call_passes_what_is_taken() {
    let callee = Callee::Known(FuncIdx(1));
    let of = |callee, n: u32| {
        let args = (0..n).map(copy).collect();
        let body = bound(
            9,
            CELL,
            Atom::Call { callee, args },
            drop(&[0, 1, 2], ret(9)),
        );
        wrong(&[CELL, CELL, CELL], body)
    };
    assert_eq!(of(callee, 2), None);
    assert_eq!(of(callee, 1), Some(Wrong::Call(callee)));
    assert_eq!(of(Callee::Self_, 3), None);
    assert_eq!(of(Callee::Self_, 2), Some(Wrong::Call(Callee::Self_)));
    let none = Callee::Known(FuncIdx(9));
    assert_eq!(of(none, 0), Some(Wrong::Call(none)));
    let value = Callee::Local(copy(0));
    assert_eq!(of(value, 3), None);
    let closure = |f| {
        let captures = vec![give(0)];
        let func_idx = FuncIdx(f);
        bound(1, CELL, Atom::Closure { func_idx, captures }, ret(1))
    };
    assert_eq!(wrong(&[CELL], closure(1)), None);
    assert_eq!(
        wrong(&[CELL], closure(5)),
        Some(Wrong::NoFunction(FuncIdx(5)))
    );
    // A toplevel cannot call itself.
    let mut top = program(&[], CoreExpr::NoArm);
    top.toplevel.core.body = CoreExpr::TailCall {
        callee: Callee::Self_,
        args: Vec::new(),
    };
    let why = verify(&top).expect_err("it is refused");
    assert_eq!(why.wrong, Wrong::Call(Callee::Self_));
}

/// A global is set in a toplevel, once in the whole program, and keeps what it is given.
#[test]
fn a_global_is_set_once_in_a_toplevel() {
    let set = |slot, x, rest| CoreExpr::SetGlobal {
        slot: GlobalSlot(slot),
        value: x,
        body: Box::new(rest),
    };
    let made = |rest| bound(0, CELL, Atom::Nil, rest);
    let nil = || bound(1, CELL, Atom::Nil, ret(1));
    let twice = |slot: i32, x, rest: Expr| {
        let mut program = program(&[], CoreExpr::NoArm);
        let mut init = program.toplevel.clone();
        init.core.body = made(set(3, give(0), nil()));
        program.inits.push(init);
        program.toplevel.core.body = made(set(slot, x, rest));
        verify(&program).err().map(|why| why.wrong)
    };
    let again = Some(Wrong::Global(GlobalSlot(3)));
    assert_eq!(twice(4, give(0), nil()), None);
    assert_eq!(twice(4, copy(0), ret(0)), None);
    assert_eq!(twice(4, copy(0), nil()), Some(Wrong::Left(l(0))));
    assert_eq!(twice(3, give(0), nil()), again);
    let marked = Some(Wrong::Marked(lend(0), Takes::Keeps));
    assert_eq!(twice(4, lend(0), ret(0)), marked);
    assert_eq!(wrong(&[], made(set(3, give(0), nil()))), again);
}

/// A mistake says which function it is in, and the walk goes over every one.
#[test]
fn a_mistake_is_named() {
    let mut named = program(&[CELL], ret(0));
    named.inits.push(named.toplevel.clone());
    let bad = || {
        bound(
            1,
            CELL,
            Atom::Load(Load::Capture(crate::core_ir::CaptureIdx(0))),
            CoreExpr::NoArm,
        )
    };
    assert!(verify(&named).is_ok());
    named.toplevel.module = "other".to_string();
    named.toplevel.core.body = bound(1, CELL, Atom::Nil, CoreExpr::Ret(copy(1)));
    let why = verify(&named).expect_err("it is refused");
    assert_eq!(
        why.to_string(),
        "other.f: %1 is never given up on a way to an end"
    );
    named.toplevel.core.body = bad();
    assert!(verify(&named).is_ok());
    named.inits[0].core.body = ret(5);
    let why = verify(&named).expect_err("it is refused");
    assert_eq!(why.to_string(), "m.f: %5 is not in scope");
    assert_eq!(
        verify(&program(&[RTy(99)], ret(0))).err().map(|w| w.wrong),
        Some(Wrong::Foreign(ForeignRTy(RTy(99))))
    );
    // An argument that is not the type's.
    let set = Atom::Intrinsic {
        intrinsic: Intrinsic::MapSet,
        args: vec![give(0), copy(1), lend(1)],
    };
    let why = wrong(&[CELL, CELL], bound(2, CELL, set, ret(2)));
    let why = why.expect("it is refused").to_string();
    assert_eq!(why, "%1 is lent to a place that keeps it");
}

/// A long body, a long chain of joins and branches deep in one another take no stack, and
/// what each takes grows with how long it is.
#[test]
fn a_walk_takes_no_stack_and_a_time_that_grows_with_the_function() {
    let small = std::thread::Builder::new().stack_size(512 * 1024);
    let run = small.spawn(|| {
        for n in [1_000u32, 100_000] {
            // Every branch of a chain of joins gives up one value and makes another, with
            // as many held over them all.
            let held: Vec<u32> = (2..200).collect();
            let last = held.iter().map(|id| copy(*id)).collect::<Vec<_>>();
            let mut rest = drop(&held, ret(1));
            rest = bound(0, CELL, tuple(&last), drop(&[0], rest));
            for i in 0..n {
                let at = 1_000 + 3 * i;
                let made = |id, to| bound(id, CELL, Atom::Nil, jump(to, &[give(id)]));
                let body = iff(1, made(at, i), made(at + 1, i));
                rest = join(i, &[(at + 2, CELL)], body, drop(&[at + 2], rest));
            }
            for id in held {
                rest = bound(id, CELL, Atom::Nil, rest);
            }
            rest = bound(1, WORD, Atom::Nil, rest);
            let program = program(&[], rest);
            assert!(verify(&program).is_ok());
            // It is deeper as a tree than the stack.
            std::mem::forget(program);
        }
        // Branches in branches, each of which jumps out of all the joins around it.
        for n in [100u32, 10_000] {
            let mut body = jump(0, &[]);
            for i in (1..n).rev() {
                let inner = iff(0, jump(0, &[]), body);
                body = join(i, &[], inner, jump(0, &[]));
            }
            let body = join(0, &[], body, ret(0));
            let program = program(&[WORD], body);
            assert!(verify(&program).is_ok());
            std::mem::forget(program);
        }
    });
    run.expect("a thread").join().expect("it ends");
}

/// A program with a function `fn#3` of `params` that does `body` and that `lent` of them are lent
/// to. `fn#0` is what it is a version of, and `fn#2` is `fn#1` with its first parameter lent.
fn lending(params: &[RTy], lent: &[usize], body: Expr) -> Program {
    let mut p = program(params, CoreExpr::NoArm);
    let of = |of: u32, lent: &[usize]| {
        Some(Borrows {
            of: FuncIdx(of),
            lent: lent.iter().copied().fold(Lent::NONE, Lent::with),
        })
    };
    let version = |p: &Program, f: u32| p.fns.get(FuncIdx(f)).cloned().expect("it is there");
    let mut second = version(&p, 1);
    second.borrows = of(1, &[0]);
    let mut third = version(&p, 0);
    third.borrows = of(0, lent);
    third.core.body = body;
    assert_eq!(p.fns.push(second), Ok(FuncIdx(2)));
    assert_eq!(p.fns.push(third), Ok(FuncIdx(3)));
    p
}

/// What is wrong with a function of two cells that does `body` and that its first is lent to.
fn wrong_lent(body: Expr) -> Option<Wrong> {
    let program = lending(&[CELL, CELL], &[0], body);
    verify(&program).err().map(|why| why.wrong)
}

/// What is wrong with a function of two cells that it holds both of, in the same program.
fn wrong_beside(body: Expr) -> Option<Wrong> {
    let mut program = lending(&[CELL, CELL], &[0], ret(1));
    let first = program.fns.get_mut(FuncIdx(0)).expect("it is there");
    first.core.body = body;
    verify(&program).err().map(|why| why.wrong)
}

fn call_of(f: u32, args: &[Use]) -> Atom<Counted> {
    Atom::Call {
        callee: Callee::Known(FuncIdx(f)),
        args: args.to_vec(),
    }
}

fn part(op: PrimOp, id: u32) -> Atom<Counted> {
    prim(op, &[Use::part(l(id))])
}

/// What is lent may be looked at and copied. It is not the frame's to give, to drop or to open,
/// and nothing is left of it.
#[test]
fn what_is_lent_is_not_the_frames() {
    assert_eq!(wrong_lent(ret(1)), None);
    let looked = bound(
        2,
        CELL,
        prim(PrimOp::ArrayLen, &[lend(0)]),
        drop(&[2], ret(1)),
    );
    assert_eq!(wrong_lent(looked), None);
    let copied = bound(2, PAIR, tuple(&[copy(0), give(1)]), ret(2));
    assert_eq!(wrong_lent(copied), None);
    assert_eq!(
        wrong_lent(drop(&[1], CoreExpr::Ret(copy(0)))),
        None,
        "a reference of its own is returned"
    );
    assert_eq!(wrong_lent(drop(&[1], ret(0))), Some(Wrong::NotOwned(l(0))));
    assert_eq!(wrong_lent(drop(&[0], ret(1))), Some(Wrong::NotOwned(l(0))));
    let given = bound(2, PAIR, tuple(&[give(0), give(1)]), ret(2));
    assert_eq!(wrong_lent(given), Some(Wrong::NotOwned(l(0))));
    let ended = bound(
        2,
        CELL,
        prim(PrimOp::ArrayLen, &[give(0)]),
        drop(&[2], ret(1)),
    );
    assert_eq!(wrong_lent(ended), Some(Wrong::NotOwned(l(0))));
    let opened = open(0, 0, &[(0, 2)], drop(&[2], ret(1)));
    let opened = switch(0, vec![(vec![0], opened)], Some(ret(1)));
    assert_eq!(wrong_lent(opened), Some(Wrong::NotOwned(l(0))));
    // A case for no cell makes nothing the frame's.
    let plain = |end| switch(0, vec![(vec![1, 3], end)], Some(ret(1)));
    assert_eq!(wrong_lent(plain(ret(1))), None);
    assert_eq!(
        wrong_lent(plain(drop(&[0], ret(1)))),
        Some(Wrong::NotOwned(l(0)))
    );
    let set = probe(
        ProbeOp::ArraySet,
        &[give(0), lend(1), copy(1)],
        &[None],
        ret(1),
        ret(1),
    );
    assert_eq!(wrong_lent(set), Some(Wrong::NotOwned(l(0))));
    // What has no cells is nothing to lend.
    let word = lending(
        &[WORD, CELL],
        &[0],
        bound(2, PAIR, tuple(&[give(0), give(1)]), ret(2)),
    );
    assert!(verify(&word).is_ok());
}

/// A part is read without a reference of what is lent and of nothing else, and it is lent then.
#[test]
fn a_part_is_lent_by_what_is_lent() {
    let read = |of, end| bound(2, CELL, part(PrimOp::Field(0), of), end);
    assert_eq!(wrong_lent(read(0, ret(1))), None);
    assert_eq!(wrong_lent(read(1, ret(1))), Some(Wrong::NotLent(l(1))));
    assert_eq!(wrong(&[CELL], read(0, ret(0))), Some(Wrong::NotLent(l(0))));
    assert_eq!(
        wrong_lent(read(0, drop(&[1], ret(2)))),
        Some(Wrong::NotOwned(l(2)))
    );
    assert_eq!(
        wrong_lent(read(0, drop(&[2], ret(1)))),
        Some(Wrong::NotOwned(l(2)))
    );
    // A part of a part.
    let inner = |end| read(0, bound(3, CELL, part(PrimOp::Field(1), 2), end));
    assert_eq!(wrong_lent(inner(ret(1))), None);
    assert_eq!(
        wrong_lent(inner(drop(&[3], ret(1)))),
        Some(Wrong::NotOwned(l(3)))
    );
    // One with a reference of its own is the frame's.
    let own = |end| bound(2, CELL, prim(PrimOp::Field(0), &[lend(0)]), end);
    assert_eq!(wrong_lent(own(drop(&[1], ret(2)))), None);
    assert_eq!(wrong_lent(own(ret(1))), Some(Wrong::Left(l(2))));
    // What has no cells is read as it is.
    let word = read_word(Use::part(l(0)));
    assert_eq!(
        wrong_lent(word),
        Some(Wrong::Marked(Use::part(l(0)), Takes::Looks))
    );
    assert_eq!(wrong_lent(read_word(lend(0))), None);
    // Only a read of a part can be of one, and only of a part that there is.
    let other = bound(2, CELL, part(PrimOp::ArrayLen, 0), drop(&[2], ret(1)));
    let marked = Wrong::Marked(Use::part(l(0)), Takes::Looks);
    assert_eq!(wrong_lent(other), Some(marked));
    let past = read(0, bound(3, CELL, part(PrimOp::Field(3), 0), ret(1)));
    let past = switch(0, vec![(vec![0], past)], Some(ret(1)));
    assert_eq!(wrong_lent(past), Some(Wrong::NoPart(l(0), 3)));
    let pair = |i| {
        let body = bound(2, CELL, part(PrimOp::TupleField(i), 0), ret(1));
        let program = lending(&[PAIR, CELL], &[0], body);
        verify(&program).err().map(|why| why.wrong)
    };
    assert_eq!(pair(1), None);
    assert_eq!(pair(2), Some(Wrong::NoPart(l(0), 2)));
    for at in [
        CoreExpr::Ret(Use::part(l(0))),
        bound(2, CELL, call(&[Use::part(l(0)), give(1)]), ret(2)),
        bound(2, CELL, call_of(2, &[Use::part(l(0)), give(1)]), ret(2)),
        iff_part(),
    ] {
        assert!(matches!(wrong_lent(at), Some(Wrong::Marked(..))));
    }
}

fn read_word(of: Use) -> Expr {
    bound(2, WORD, prim(PrimOp::Field(0), &[of]), ret(1))
}

fn iff_part() -> Expr {
    CoreExpr::If {
        cond: Use::part(l(0)),
        then: Box::new(ret(1)),
        els: Box::new(ret(1)),
    }
}

/// A call lends what is still there behind it, for the parameters that are lent to the callee and
/// no others.
#[test]
fn a_call_lends_what_is_there_behind_it() {
    let then = |args: &[Use], end| bound(2, CELL, call_of(2, args), end);
    assert_eq!(
        wrong_beside(then(&[lend(0), give(1)], drop(&[2], ret(0)))),
        None
    );
    assert_eq!(
        wrong_beside(then(&[lend(0), copy(0)], drop(&[0, 1], ret(2)))),
        None
    );
    assert_eq!(
        wrong_beside(then(&[lend(0), give(0)], drop(&[1], ret(2)))),
        Some(Wrong::Ended(l(0))),
        "it is lent and given"
    );
    assert_eq!(
        wrong_beside(then(&[lend(0), give(1)], ret(2))),
        Some(Wrong::Left(l(0)))
    );
    for pass in [give(0), copy(0)] {
        let wrong = wrong_beside(then(&[pass, give(1)], drop(&[0], ret(2))));
        assert_eq!(wrong, Some(Wrong::Marked(pass, Takes::Looks)));
    }
    let kept = then(&[lend(0), lend(1)], drop(&[0, 1], ret(2)));
    assert_eq!(
        wrong_beside(kept),
        Some(Wrong::Marked(lend(1), Takes::Keeps))
    );
    let own = bound(2, CELL, call_of(1, &[lend(0), give(1)]), drop(&[0], ret(2)));
    assert_eq!(
        wrong_beside(own),
        Some(Wrong::Marked(lend(0), Takes::Keeps))
    );
    // What is lent to the frame is lent on, to itself too, and a part of it.
    assert_eq!(wrong_lent(then(&[lend(0), give(1)], ret(2))), None);
    let itself = Atom::Call {
        callee: Callee::Self_,
        args: vec![lend(0), give(1)],
    };
    assert_eq!(wrong_lent(bound(2, CELL, itself, ret(2))), None);
    let on = then(&[lend(3), give(1)], ret(2));
    let on = bound(3, CELL, part(PrimOp::Field(0), 0), on);
    assert_eq!(wrong_lent(on), None);
}

/// A tail call lends what is lent to the frame, and nothing that the frame holds.
#[test]
fn a_tail_call_lends_nothing_of_the_frames() {
    let tail = |callee, args: &[Use]| CoreExpr::TailCall {
        callee,
        args: args.to_vec(),
    };
    let second = Callee::Known(FuncIdx(2));
    assert_eq!(wrong_lent(tail(second, &[lend(0), give(1)])), None);
    assert_eq!(wrong_lent(tail(Callee::Self_, &[lend(0), give(1)])), None);
    let own = wrong_lent(tail(second, &[lend(1), copy(0)]));
    assert_eq!(own, Some(Wrong::Left(l(1))));
    let kept = wrong_beside(tail(second, &[lend(0), give(1)]));
    assert_eq!(kept, Some(Wrong::Left(l(0))));
    let given = wrong_lent(tail(Callee::Known(FuncIdx(1)), &[give(0), give(1)]));
    assert_eq!(given, Some(Wrong::NotOwned(l(0))));
    let both = |args: &[Use]| {
        let program = lending(&[CELL, CELL], &[0, 1], tail(Callee::Self_, args));
        verify(&program).err().map(|why| why.wrong)
    };
    assert_eq!(both(&[lend(1), lend(0)]), None);
    assert_eq!(both(&[lend(1), lend(1)]), Some(Wrong::LentTwice(l(1))));
    // A call that is none may lend one value twice, and a tail call may lend it and copy it.
    let twice = Atom::Call {
        callee: Callee::Self_,
        args: vec![lend(0), lend(0)],
    };
    let twice = lending(&[CELL, CELL], &[0, 1], bound(2, CELL, twice, ret(2)));
    assert!(verify(&twice).is_ok());
    assert_eq!(
        wrong_lent(drop(&[1], tail(second, &[lend(0), copy(0)]))),
        None
    );
}

/// A function that something is lent to is called by name, and runs as no closure.
#[test]
fn a_version_is_no_closure() {
    let closure = |func_idx| Atom::Closure {
        func_idx,
        captures: Vec::new(),
    };
    let of = |f| wrong_lent(bound(2, CELL, closure(FuncIdx(f)), drop(&[1], ret(2))));
    assert_eq!(of(1), None);
    assert_eq!(of(2), Some(Wrong::LentTo(FuncIdx(2))));
    assert_eq!(of(3), Some(Wrong::LentTo(FuncIdx(3))));
    for load in [Load::SelfClosure, Load::Capture(CaptureIdx(0))] {
        let read = |load| bound(2, CELL, Atom::Load(load), drop(&[1], ret(2)));
        assert_eq!(wrong_lent(read(load)), Some(Wrong::NoClosure));
    }
}

/// A version has the parameters of what it is a version of, which is none itself, and some of
/// them are lent to it.
#[test]
fn a_version_is_of_something_else_and_is_lent_something() {
    let of = |of: u32, lent: &[usize]| {
        let mut p = lending(&[CELL, CELL], &[0], ret(1));
        let borrows = Borrows {
            of: FuncIdx(of),
            lent: lent.iter().copied().fold(Lent::NONE, Lent::with),
        };
        p.fns.get_mut(FuncIdx(3)).expect("it is there").borrows = Some(borrows);
        verify(&p).err().map(|why| why.wrong)
    };
    let wrong = |of| Some(Wrong::Version(FuncIdx(of)));
    assert_eq!(of(0, &[0]), None);
    assert_eq!(of(0, &[]), wrong(0));
    assert_eq!(of(0, &[0, 2]), wrong(0));
    assert_eq!(of(2, &[0]), wrong(2));
    assert_eq!(of(3, &[0]), wrong(3));
    assert_eq!(of(9, &[0]), wrong(9));
    // One of another number.
    let mut p = lending(&[CELL, CELL], &[0], ret(1));
    let first = p.fns.get_mut(FuncIdx(0)).expect("it is there");
    first.core.params.pop();
    assert_eq!(verify(&p).err().map(|why| why.wrong), wrong(0));
}

/// The first 64 parameters have a place in a [`Lent`], and no others.
#[test]
fn a_set_of_lent_parameters_has_the_first_64() {
    let all = (0..70).fold(Lent::NONE, Lent::with);
    assert_eq!(all.count(), 64);
    assert!((0..64).all(|i| all.has(i)) && !all.has(64) && !all.has(usize::MAX));
    assert_eq!(Lent::NONE.with(64), Lent::NONE);
    assert!(Lent::NONE.none() && !all.none());
    let some = Lent::NONE.with(0).with(63);
    assert_eq!((some.count(), some.without(63)), (2, Lent::NONE.with(0)));
    assert!(some.within(all) && !all.within(some) && Lent::NONE.within(some));
    assert!(some.has(63) && !some.has(62));
}

/// A program whose second function gives back the parts of a pair of cells, and whose first is
/// `body` over `params`.
fn with_worker(params: &[RTy], body: Expr) -> Program {
    let mut p = program(params, body);
    let worker = p.fns.get_mut(FuncIdx(1)).expect("it is there");
    worker.core.ret_ty = PAIR;
    worker.core.results = Results::Parts(vec![CELL, CELL]);
    worker.core.body = CoreExpr::RetParts(vec![give(0), give(1)]);
    p
}

fn parts(binds: &[(u32, RTy)], callee: Callee<Counted>, args: &[Use], body: Expr) -> Expr {
    CoreExpr::LetParts {
        binds: binds.iter().map(|(id, ty)| bind(*id, *ty)).collect(),
        callee,
        args: args.to_vec(),
        body: Box::new(body),
    }
}

/// A call takes back as many values as its callee gives, and as the frame holds each.
#[test]
fn a_call_takes_back_what_its_callee_gives() {
    let worker = Callee::Known(FuncIdx(1));
    let of = |body| {
        verify(&with_worker(&[CELL, CELL], body))
            .err()
            .map(|why| why.wrong)
    };
    let two = |callee| {
        parts(
            &[(2, CELL), (3, CELL)],
            callee,
            &[copy(0), copy(1)],
            drop(&[0, 1, 3], ret(2)),
        )
    };
    assert_eq!(of(two(worker)), None);
    let one = bound(2, CELL, call(&[copy(0), copy(1)]), drop(&[0, 1], ret(2)));
    assert_eq!(of(one), Some(Wrong::Results(worker)));
    let three = parts(
        &[(2, CELL), (3, CELL), (4, CELL)],
        worker,
        &[copy(0), copy(1)],
        drop(&[0, 1, 3, 4], ret(2)),
    );
    assert_eq!(of(three), Some(Wrong::Results(worker)));
    let other_kind = parts(
        &[(2, CELL), (3, WORD)],
        worker,
        &[copy(0), copy(1)],
        drop(&[0, 1], ret(2)),
    );
    assert_eq!(of(other_kind), Some(Wrong::Results(worker)));
    let value = Callee::Local(copy(0));
    assert_eq!(of(two(value)), Some(Wrong::Results(value)));
    // A function that gives one value has no parts to take.
    let one_value = program(&[CELL, CELL], two(worker));
    let why = verify(&one_value).err().map(|why| why.wrong);
    assert_eq!(why, Some(Wrong::Results(worker)));
    let goes_on = CoreExpr::TailCall {
        callee: worker,
        args: vec![give(0), give(1)],
    };
    assert_eq!(of(goes_on), Some(Wrong::Results(worker)));
    let closure = Atom::Closure {
        func_idx: FuncIdx(1),
        captures: Vec::new(),
    };
    let made = bound(2, CELL, closure, drop(&[0, 1], ret(2)));
    assert_eq!(of(made), Some(Wrong::Worker(FuncIdx(1))));
}

/// A function that gives back parts returns each, and only it does, from a tuple that has them.
#[test]
fn a_function_gives_back_what_it_says() {
    let of = |ret_ty, results, body| {
        let mut p = with_worker(&[CELL, CELL], body);
        let first = p.fns.get_mut(FuncIdx(0)).expect("it is there");
        first.core.ret_ty = ret_ty;
        first.core.results = results;
        verify(&p).err().map(|why| why.wrong)
    };
    let pair = || Results::Parts(vec![CELL, CELL]);
    let back = |xs: &[Use]| CoreExpr::RetParts(xs.to_vec());
    assert_eq!(of(PAIR, pair(), back(&[give(0), give(1)])), None);
    assert_eq!(of(PAIR, pair(), back(&[give(1), give(0)])), None);
    assert_eq!(
        of(PAIR, pair(), back(&[copy(0), give(0)])),
        Some(Wrong::Left(l(1)))
    );
    assert_eq!(
        of(PAIR, pair(), back(&[lend(0), give(1)])),
        Some(Wrong::Marked(lend(0), Takes::Keeps))
    );
    assert_eq!(of(PAIR, pair(), drop(&[1], ret(0))), Some(Wrong::Returns));
    assert_eq!(
        of(PAIR, pair(), back(&[give(0), give(1), give(0)])),
        Some(Wrong::Returns)
    );
    assert_eq!(
        of(CELL, Results::One, back(&[give(0), give(1)])),
        Some(Wrong::Returns)
    );
    // The parts are those of the tuple it would build, and there are few enough.
    let mixed = Results::Parts(vec![CELL, WORD]);
    assert_eq!(
        of(PAIR, mixed.clone(), back(&[give(0), give(1)])),
        Some(Wrong::Returns)
    );
    // Each part it gives back is held as the kind it says.
    assert_eq!(
        of(MIXED, mixed.clone(), back(&[give(0), give(1)])),
        Some(Wrong::Returns)
    );
    let mut p = with_worker(&[CELL, WORD], back(&[give(0), give(1)]));
    let first = p.fns.get_mut(FuncIdx(0)).expect("it is there");
    first.core.ret_ty = MIXED;
    first.core.results = mixed;
    assert_eq!(verify(&p).err().map(|why| why.wrong), None);
    let nine = Results::Parts(vec![CELL; 9]);
    let all: Vec<Use> = (0..9).map(give).collect();
    let mut p = with_worker(&[CELL; 9], back(&all));
    let first = p.fns.get_mut(FuncIdx(0)).expect("it is there");
    first.core.ret_ty = NINE;
    first.core.results = nine;
    assert_eq!(verify(&p).err().map(|why| why.wrong), Some(Wrong::Returns));
    let one = Results::Parts(vec![CELL]);
    assert_eq!(
        of(SINGLE, one, drop(&[1], back(&[give(0)]))),
        Some(Wrong::Returns)
    );
    // A worker goes on as a worker, and as no function that gives one value.
    let worker = Callee::Known(FuncIdx(1));
    let goes_on = |callee| CoreExpr::TailCall {
        callee,
        args: vec![give(0), give(1)],
    };
    assert_eq!(of(PAIR, pair(), goes_on(worker)), None);
    assert_eq!(of(PAIR, pair(), goes_on(Callee::Self_)), None);
    let value = Callee::Local(give(0));
    let by_value = CoreExpr::TailCall {
        callee: value,
        args: vec![give(1)],
    };
    assert_eq!(of(PAIR, pair(), by_value), Some(Wrong::Results(value)));
    // A toplevel gives one value.
    let mut top = program(&[], CoreExpr::NoArm);
    top.toplevel.core.ret_ty = PAIR;
    top.toplevel.core.results = pair();
    let why = verify(&top).expect_err("it is refused");
    assert_eq!(why.wrong, Wrong::Returns);
}

/// What runs in the place of a function gives back what it does, and so does a version of one.
#[test]
fn what_runs_in_the_place_of_a_worker_gives_back_the_same() {
    let p = with_worker(&[CELL, CELL], drop(&[0, 1], CoreExpr::NoArm));
    let verified = verify(&p).expect("it is right");
    let worker = p.fns.get(FuncIdx(1)).expect("it is there");
    let mut other = worker.core.clone();
    assert_eq!(verified.in_place_of(worker, Body::Function, &other), Ok(()));
    other.results = Results::Parts(vec![CELL, WORD]);
    let why = verified.in_place_of(worker, Body::Function, &other);
    assert_eq!(why.map_err(|why| why.wrong), Err(Wrong::Returns));
    other.results = Results::One;
    other.body = drop(&[0, 1], CoreExpr::NoArm);
    let why = verified.in_place_of(worker, Body::Function, &other);
    assert_eq!(why.map_err(|why| why.wrong), Err(Wrong::Returns));
    let mut p = lending(&[CELL, CELL], &[0], ret(1));
    let version = p.fns.get_mut(FuncIdx(3)).expect("it is there");
    version.core.ret_ty = PAIR;
    version.core.results = Results::Parts(vec![CELL, CELL]);
    version.core.body = CoreExpr::RetParts(vec![lend(0), give(1)]);
    let why = verify(&p).err().map(|why| why.wrong);
    assert_eq!(why, Some(Wrong::Version(FuncIdx(0))));
}
