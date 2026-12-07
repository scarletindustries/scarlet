use super::*;
use crate::testkit::{
    bind, bound, ctor, func, iff, join, jump, local, probe, ret, switch, tail_call,
};
use crate::{GlobalSlot, ProbeOp};

const ANY: RTy = RTy(0);

fn shape(f: u32, captures: Vec<Option<Shape>>) -> Shape {
    Shape {
        func: FuncIdx(f),
        captures,
    }
}

fn origin(param: usize, path: &[usize]) -> Origin {
    let path = path.to_vec();
    Origin { param, path }
}

#[test]
fn a_shape_says_what_is_in_it() {
    let inner = shape(3, vec![None, Some(shape(4, vec![]))]);
    let of = shape(2, vec![Some(inner), None, Some(shape(5, vec![]))]);
    assert_eq!(of.depth(), 3);
    assert_eq!(of.funcs(), [2, 3, 4, 5].map(FuncIdx));
    assert_eq!(of.cut(1), shape(2, vec![None, None, None]));
}

#[test]
fn a_shape_is_cut() {
    let of = |depth: usize| {
        (1..depth).fold(shape(1, vec![None]), |of, _| shape(1, vec![Some(of), None]))
    };
    for (deep, at, left) in [
        (1, 1, 1),
        (2, 1, 1),
        (4, 3, 3),
        (6, 3, 3),
        (3, 6, 3),
        (2, 0, 1),
    ] {
        let cut = of(deep).cut(at);
        assert_eq!((cut.depth(), cut.func), (left, FuncIdx(1)), "{deep} {at}");
    }
}

/// What was not known may come to be, where the copy took it from.
#[test]
fn what_is_known_is_put_where_it_came_from() {
    let mut with = vec![(1, shape(2, vec![None, Some(shape(3, vec![None]))]))];
    note(&mut with, &origin(1, &[0]), shape(4, vec![]));
    note(&mut with, &origin(1, &[1, 0]), shape(5, vec![None]));
    note(&mut with, &origin(3, &[]), shape(6, vec![]));
    note(&mut with, &origin(0, &[]), shape(7, vec![]));
    let third = Some(shape(3, vec![Some(shape(5, vec![None]))]));
    let first = shape(2, vec![Some(shape(4, vec![])), third]);
    let want = vec![(0, shape(7, vec![])), (1, first), (3, shape(6, vec![]))];
    assert_eq!(with, want);
    // There is nothing at these.
    for path in [&[2][..], &[0, 0], &[1, 0, 0, 0]] {
        note(&mut with, &origin(1, path), shape(8, vec![]));
        assert_eq!(with, want, "{path:?}");
    }
}

/// `f` with a parameter that it calls with what is in front of it, and passes on.
fn turning(lines: u32) -> CoreFn {
    let called = Atom::Call {
        callee: Callee::Local(local(0)),
        args: vec![local(1)],
    };
    let again = tail_call(Callee::Self_, &[0, 2]);
    let body = iff(1, ret(1), bound(bind(2, ANY), called, again));
    let body = (0..lines).fold(body, |body, i| bound(bind(10 + i, ANY), Atom::Nil, body));
    func(vec![bind(0, ANY), bind(1, ANY)], body, ANY)
}

#[test]
fn a_long_function_is_not_copied() {
    let turns = |lines| Turns::of(&turning(lines), FuncIdx(0));
    // It is four lines itself.
    let of = turns(996).expect("it is short enough");
    let calls = Calls {
        times: 1,
        goes_on: true,
    };
    assert_eq!((of.params, of.deep), (vec![Some(calls), None], false));
    assert!(turns(997).is_none());
}

#[test]
fn what_a_copy_still_binds_is_found() {
    let inner = bound(bind(5, ANY), ctor(&[]), jump(0, &[5]));
    let body = join(
        0,
        vec![bind(6, ANY)],
        iff(1, inner, jump(0, &[1])),
        bound(bind(7, ANY), ctor(&[]), ret(7)),
    );
    let f = func(vec![bind(1, ANY)], body, ANY);
    let bound = [5, 6, 7, 1].map(|l| binds(&f, &[local(9), local(l)]));
    assert_eq!(bound, [true, false, true, false]);
    assert!(!binds(&f, &[]));
}

/// Nothing but a call of it and a call of the function may name a parameter, wherever that
/// is.
#[test]
fn every_other_use_of_a_parameter_is_seen() {
    let of = |end: CoreExpr| {
        let mut f = turning(0);
        let CoreExpr::If { then, .. } = &mut f.body else {
            panic!("it branches")
        };
        **then = end;
        Turns::of(&f, FuncIdx(0)).is_some()
    };
    assert!(of(ret(1)));
    assert!(!of(ret(0)));
    assert!(of(iff(1, ret(1), ret(1))) && !of(iff(0, ret(1), ret(1))));
    assert!(of(iff(1, ret(1), jump(0, &[1]))) && !of(iff(1, ret(1), jump(0, &[0]))));
    let arms = |scrut, end| switch(scrut, vec![(vec![0], ret(1))], Some(end));
    assert!(of(arms(1, ret(1))) && !of(arms(0, ret(1))) && !of(arms(1, ret(0))));
    let asks = |l| probe(ProbeOp::ArrayGet, &[l, 1], None, ret(1), ret(1));
    assert!(of(asks(1)) && !of(asks(0)));
    let joins = |l| join(0, vec![bind(20, ANY)], jump(0, &[1]), ret(l));
    assert!(of(joins(1)) && !of(joins(0)));
    let sets = |value| CoreExpr::SetGlobal {
        slot: GlobalSlot(0),
        value: local(value),
        body: Box::new(ret(1)),
    };
    assert!(of(sets(1)) && !of(sets(0)));
    let line = |rhs| of(bound(bind(20, ANY), rhs, ret(1)));
    assert!(line(ctor(&[1])) && !line(ctor(&[0])));
    assert!(!line(Atom::Local(local(0))));
    let closure = |f: u32, l| Atom::Closure {
        func_idx: FuncIdx(f),
        captures: vec![local(l)],
    };
    assert!(line(closure(1, 1)) && !line(closure(1, 0)) && !line(closure(0, 1)));
    assert!(!line(Atom::Load(Load::SelfClosure)));
    assert!(!line(Atom::Load(Load::Capture(CaptureIdx(0)))));
    assert!(line(Atom::Load(Load::Global(GlobalSlot(0)))));
    let call = |callee, args: &[u32]| Atom::Call {
        callee,
        args: args.iter().copied().map(LocalId).collect(),
    };
    let (known, value) = (Callee::Known(FuncIdx(1)), Callee::Local(local(1)));
    assert!(line(call(known, &[1])) && !line(call(known, &[0])));
    assert!(line(call(value, &[1])) && !line(call(value, &[0])));
    assert!(of(tail_call(known, &[1])) && !of(tail_call(known, &[1, 0])));
    // It calls itself here too, by its name.
    let itself = Callee::Known(FuncIdx(0));
    assert!(of(tail_call(itself, &[0, 1])) && !of(tail_call(itself, &[1, 0])));
    // One that does not call itself.
    let params = vec![bind(0, ANY), bind(1, ANY)];
    let f = func(params, tail_call(Callee::Local(local(0)), &[1]), ANY);
    assert!(Turns::of(&f, FuncIdx(0)).is_none());
}

/// What calls the first parameter so often and then calls `f` itself so often.
fn turn(calls: u32, turns: u32, end: CoreExpr) -> CoreExpr {
    let call = |callee| Atom::Call {
        callee,
        args: vec![local(0), local(1)],
    };
    let of = |callee, first: u32, n: u32, end| {
        (0..n).fold(end, |end, i| bound(bind(first + i, ANY), call(callee), end))
    };
    let end = of(Callee::Self_, 60, turns, end);
    of(Callee::Local(local(0)), 70, calls, end)
}

/// The worst way through a function says whether a copy of it is worth what it takes.
#[test]
fn each_way_has_to_call_the_lambda_often_enough() {
    // How many values more than it leaves out a copy of a function that does `body` may take.
    let most = |body: CoreExpr| {
        let params = vec![bind(0, ANY), bind(1, ANY)];
        let core = func(params, body, ANY);
        let body = Lowered {
            core,
            locals: TiVec::new(),
            joins: 0,
            walked_back: false,
            within: Default::default(),
        };
        let turns = Turns {
            params: vec![],
            deep: true,
        };
        let of = Of {
            body: &body,
            turns: &turns,
        };
        let pays = |more: usize| {
            let with = [(0, shape(2, vec![None; more.saturating_add(1)]))];
            pays(&of, FuncIdx(0), &with)
        };
        let most = (0..10).take_while(|more| pays(*more)).last();
        assert!((0..10).all(|more| pays(more) == most.is_some_and(|most| more <= most)));
        most
    };
    let any = Some(9);
    assert_eq!(most(ret(1)), any);
    assert_eq!(most(turn(3, 0, ret(1))), any);
    let none = Some(0);
    let one = || turn(1, 1, ret(1));
    assert_eq!(most(turn(0, 1, ret(1))), none);
    assert_eq!(most(one()), Some(2));
    assert_eq!(most(turn(2, 1, ret(1))), Some(4));
    assert_eq!(most(turn(1, 2, ret(1))), Some(1));
    assert_eq!(most(turn(1, 3, ret(1))), none);
    // A call that is the last is one of the lambda too, and one of itself is no matter.
    let last = |f| tail_call(Callee::Local(local(f)), &[1]);
    assert_eq!(most(turn(0, 1, last(0))), Some(2));
    assert_eq!(most(turn(0, 1, last(1))), none);
    assert_eq!(most(turn(1, 1, tail_call(Callee::Self_, &[0, 1]))), Some(2));
    let known = Callee::Known(FuncIdx(0));
    let by_name = Atom::Call {
        callee: known,
        args: vec![local(0), local(1)],
    };
    assert_eq!(most(bound(bind(5, ANY), by_name, ret(1))), none);
    assert_eq!(most(tail_call(known, &[0, 1])), any);
    // Either way counts, wherever it branches. One that stops does not.
    let quiet = || turn(0, 1, ret(1));
    for (a, b, want) in [
        (one(), one(), Some(2)),
        (one(), quiet(), none),
        (quiet(), one(), none),
        (one(), ret(1), Some(2)),
        (one(), CoreExpr::NoArm, Some(2)),
    ] {
        assert_eq!(most(iff(1, a.clone(), b.clone())), want);
        let arms = |a, b| switch(1, vec![(vec![0], a), (vec![1], b)], None);
        assert_eq!(most(arms(a.clone(), b.clone())), want);
        let default = switch(1, vec![(vec![0], a.clone())], Some(b.clone()));
        assert_eq!(most(default), want);
        assert_eq!(most(probe(ProbeOp::ArrayGet, &[1, 1], None, a, b)), want);
    }
    // So does what is in front of the branch.
    let in_front = |end| turn(1, 0, end);
    assert_eq!(most(in_front(iff(1, quiet(), quiet()))), Some(2));
    let arms = || switch(1, vec![(vec![0], quiet())], Some(quiet()));
    assert_eq!(most(in_front(arms())), Some(2));
    let asks = || probe(ProbeOp::ArrayGet, &[1, 1], None, quiet(), quiet());
    assert_eq!(most(in_front(asks())), Some(2));
    // The way to a join goes on behind it, and the worst one counts, in any order.
    let into = |calls, turns| turn(calls, turns, jump(0, &[1]));
    let joins = |a, b, cont| join(0, vec![bind(20, ANY)], iff(1, a, b), cont);
    assert_eq!(most(joins(into(1, 0), into(1, 0), quiet())), Some(2));
    assert_eq!(most(joins(into(1, 0), into(0, 0), quiet())), none);
    assert_eq!(most(joins(into(0, 0), into(1, 0), quiet())), none);
    assert_eq!(most(joins(into(1, 1), into(2, 0), quiet())), Some(1));
    assert_eq!(most(joins(into(0, 1), into(0, 1), last(0))), Some(2));
    assert_eq!(most(joins(one(), ret(1), quiet())), Some(2));
    // A join in the body of another, and in the continuation of one.
    let inner = join(
        1,
        vec![bind(21, ANY)],
        jump(1, &[1]),
        turn(1, 0, jump(0, &[1])),
    );
    let outer = join(0, vec![bind(20, ANY)], inner, quiet());
    assert_eq!(most(outer), Some(2));
    let inner = join(1, vec![bind(21, ANY)], jump(1, &[20]), turn(0, 1, ret(1)));
    let outer = join(0, vec![bind(20, ANY)], into(1, 1), inner);
    assert_eq!(most(outer), Some(1));
    // What does nothing is passed by.
    assert_eq!(most(bound(bind(5, ANY), ctor(&[]), one())), Some(2));
}

/// What a copy takes for a lambda is all that is not known of it.
#[test]
fn a_shape_says_what_a_copy_takes() {
    let inner = shape(3, vec![None, Some(shape(4, vec![])), None]);
    assert_eq!(shape(2, vec![]).takes(), 0);
    assert_eq!(shape(2, vec![None; 3]).takes(), 3);
    assert_eq!(shape(2, vec![Some(inner), None]).takes(), 3);
}
