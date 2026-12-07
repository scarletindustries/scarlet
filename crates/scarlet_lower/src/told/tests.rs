use super::*;
use crate::testkit::{bind, bound, func, iff, join, jump, local, ret, switch_on, tail_call};
use crate::{Callee, Cases, CoreFn, FuncIdx, GlobalSlot, Level};

const T: RTy = RTy(0);
/// A type whose values may be seen to end.
const LOUD: RTy = RTy(1);

// `rc` moves nothing in a longer function, so it is not to become one.
const _: () = assert!(LOCALS < rc::LOCALS);

fn call(args: &[u32]) -> Atom {
    Atom::Call {
        callee: Callee::Known(FuncIdx(0)),
        args: args.iter().copied().map(LocalId).collect(),
    }
}

/// A switch on the Int `scrut` with an arm for each of 0 and 1 and one for the others.
fn three(scrut: u32, arms: [CoreExpr; 3]) -> CoreExpr {
    let [a, b, c] = arms;
    let cases = Cases::Int(vec![(vec![0], a), (vec![1], b)]);
    switch_on(scrut, cases, Some(c))
}

/// The ways to j0 part on %0, each with a value for %9.
fn ways() -> CoreExpr {
    let way = |id: u32| bound(bind(id, T), call(&[id]), jump(0, &[id]));
    three(0, [way(10), way(11), way(12)])
}

/// What is behind j0, which asks for %0 again.
fn behind() -> CoreExpr {
    let arm = |id: u32| bound(bind(id, T), call(&[9, 20]), ret(id));
    bound(
        bind(20, T),
        call(&[9]),
        three(0, [arm(21), arm(22), arm(23)]),
    )
}

fn joined(body: CoreExpr, cont: CoreExpr) -> CoreExpr {
    join(0, vec![bind(9, T)], body, cont)
}

fn lowered(body: CoreExpr) -> Lowered {
    Lowered {
        core: func(vec![bind(0, T), bind(1, T)], body, T),
        locals: (0..60).map(|_| T).collect(),
        joins: 200,
        walked_back: false,
        within: Default::default(),
    }
}

/// `body` with what is told, and whether there was anything.
fn told(body: CoreExpr) -> (Lowered, bool) {
    let mut f = lowered(body);
    let asks = asks_again(&f.core.body);
    let copied = copy(&mut f, &mut |ty| Ok(ty != LOUD)).expect("it is well made");
    assert!(asks || !copied, "{}", f.core);
    (f, copied)
}

/// Whether every local and every join of `f` is bound once, and jumped to where it is.
fn bound_once(f: &CoreFn) -> bool {
    let (mut locals, mut joins) = (BTreeSet::new(), BTreeSet::new());
    let mut once = f.params.iter().all(|p| locals.insert(p.id));
    nodes::each_ref(&f.body, &mut |e| {
        nodes::binds(e, &mut |b| once &= locals.insert(b.id));
        if let CoreExpr::Join { id, .. } = e {
            once &= joins.insert(*id);
        }
    });
    nodes::each_ref(&f.body, &mut |e| {
        nodes::reads(e, &mut |l| once &= locals.contains(&l));
        if let CoreExpr::Jump { to, .. } = e {
            once &= joins.contains(to);
        }
    });
    once
}

fn times(f: &Lowered, what: &str) -> usize {
    f.core.to_string().matches(what).count()
}

/// Each way gets what is behind the join, with names of its own, and the join is there no more.
#[test]
fn each_way_gets_what_is_behind_the_join() {
    let own = |e: &mut CoreExpr| {
        if let CoreExpr::Let {
            rhs: Atom::Call { args, .. },
            ..
        } = e
        {
            args.clear();
        }
    };
    // What the ways are given is their own.
    let mut starts = ways();
    nodes::each(&mut starts, &mut |e| own(e));
    let (f, copied) = told(joined(starts.clone(), behind()));
    assert!(copied);
    assert!(bound_once(&f.core), "{}", f.core);
    assert_eq!((times(&f, "join"), times(&f, "switch %0")), (0, 4));
    assert_eq!(times(&f, "ret "), 9);
    // Each passes its own on, and the function that a line is in goes with it.
    for way in [10, 11, 12] {
        assert_eq!(times(&f, &format!(" = %{way}\n")), 1, "{}", f.core);
    }
    let mut f = lowered(joined(starts, behind()));
    f.within.insert(local(22), vec![Level::Func(FuncIdx(7))]);
    copy(&mut f, &mut |_| Ok(true)).expect("it is well made");
    assert_eq!(f.within.len(), 3);
    // Joins behind it are copied too.
    let inner = join(
        5,
        vec![bind(30, T)],
        iff(0, jump(5, &[1]), jump(5, &[9])),
        ret(30),
    );
    let parts = iff(0, jump(0, &[1]), jump(0, &[0]));
    let (f, copied) = told(joined(parts, inner));
    assert!(copied && bound_once(&f.core), "{}", f.core);
}

/// Nothing is copied when the question behind the join is another, or is of what only the body
/// has, when one way leads to it, or when something behind it may be seen to end.
#[test]
fn what_is_behind_stays_when_nothing_is_gained() {
    let mut starts = ways();
    nodes::each(&mut starts, &mut |e| {
        if let CoreExpr::Let {
            rhs: Atom::Call { args, .. },
            ..
        } = e
        {
            args.clear();
        }
    });
    let other = three(1, [ret(9), ret(1), ret(0)]);
    let only = iff(0, jump(0, &[1]), ret(1));
    let own = bound(
        bind(13, T),
        Atom::prim(PrimOp::IntEq, vec![local(0), local(1)]),
        iff(13, jump(0, &[0]), jump(0, &[1])),
    );
    let asks_own = iff(13, ret(9), ret(1));
    let sets = CoreExpr::SetGlobal {
        slot: GlobalSlot(0),
        value: local(9),
        body: Box::new(behind()),
    };
    for (body, cont) in [
        (starts.clone(), other),
        (only, behind()),
        (own, asks_own),
        (jump(0, &[1]), behind()),
        (starts.clone(), sets),
        (starts.clone(), ret(9)),
    ] {
        let (f, copied) = told(joined(body, cont));
        assert!(!copied && times(&f, "join j0") == 1, "{}", f.core);
    }
    // What is read, what is bound and what the join is given.
    for loud in [1, 9, 20, 22] {
        let cont = bound(bind(40, T), call(&[1]), behind());
        let mut f = lowered(joined(starts.clone(), cont));
        if let Some(ty) = f.locals.get_mut(local(loud)) {
            *ty = LOUD;
        }
        let copied = copy(&mut f, &mut |ty| Ok(ty != LOUD)).expect("it is well made");
        assert!(!copied, "{loud}");
    }
    // A part of what is read behind it is read in front of it too, or it is updated there.
    let part = |l: u32| Atom::prim(PrimOp::Field(0), vec![local(l)]);
    let updated = Atom::Update {
        base: local(1),
        variant: crate::testkit::variant(),
        sets: vec![(0, local(0))],
    };
    for (first, goes) in [
        (part(1), false),
        (Atom::prim(PrimOp::TupleField(0), vec![local(1)]), false),
        (updated, false),
        (part(0), true),
        (call(&[1]), true),
    ] {
        let cont = bound(bind(40, T), part(1), behind());
        let body = bound(bind(41, T), part(1), starts.clone());
        let (f, copied) = told(bound(bind(42, T), first, joined(body, cont)));
        assert_eq!(copied, goes, "{}", f.core);
    }
    // A question that cannot be answered is an error.
    let mut f = lowered(joined(starts.clone(), behind()));
    f.locals = (0..20).map(|_| T).collect();
    assert!(copy(&mut f, &mut |_| Ok(true)).is_err());
}

/// So much is copied and no more: what is behind one join, and all that a function gets.
#[test]
fn there_is_an_end_to_what_is_copied() {
    let long = |n: usize| {
        let end = iff(0, ret(9), ret(1));
        (0..n).fold(end, |rest, _| bound(bind(1, T), call(&[9]), rest))
    };
    let parts = || iff(0, jump(0, &[1]), jump(0, &[0]));
    // The question and its two answers are three nodes.
    for (n, goes) in [(0, true), (BEHIND - 3, true), (BEHIND - 2, false)] {
        assert_eq!(told(joined(parts(), long(n))).1, goes, "{n}");
    }
    // Three more are copied in a function that has room for the names of three more.
    for (n, goes) in [(LOCALS - 3, true), (LOCALS - 2, false)] {
        let mut f = lowered(joined(parts(), long(0)));
        f.locals = (0..n).map(|_| T).collect();
        let copied = copy(&mut f, &mut |_| Ok(true)).expect("it is well made");
        assert_eq!(copied, goes, "{n}");
    }
    // A body that is long is not looked at.
    let body = |n: usize| {
        let rest = (0..n).fold(jump(0, &[1]), |rest, _| bound(bind(1, T), call(&[0]), rest));
        iff(0, rest, jump(0, &[0]))
    };
    for (n, goes) in [(BODY - 3, true), (BODY - 2, false)] {
        assert_eq!(told(joined(body(n), long(0))).1, goes, "{n}");
    }
    // One of many joins in a row gets its share, and so do those behind it, until there is no more.
    let n = 40;
    let mut e = tail_call(Callee::Known(FuncIdx(0)), &[0]);
    for id in (0..n).rev() {
        let cont = join(
            100 + id,
            vec![],
            iff(0, jump(100 + id, &[]), jump(100 + id, &[])),
            e,
        );
        e = join(id, vec![], iff(0, jump(id, &[]), jump(id, &[])), cont);
    }
    let mut before = 0;
    nodes::each_ref(&e, &mut |_| before += 1);
    let mut f = lowered(e);
    copy(&mut f, &mut |_| Ok(true)).expect("it is well made");
    let mut after = 0;
    nodes::each_ref(&f.core.body, &mut |_| after += 1);
    assert!(after <= before + MORE, "{before} {after}");
}
