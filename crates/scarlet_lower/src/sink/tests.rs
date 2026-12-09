use super::*;
use crate::testkit::{bind, bound, ctor, func, iff, join, jump, probe, ret, switch_on};
use crate::{Callee, Cases, ConstId, FuncIdx, GlobalSlot, ProbeOp};

const T: RTy = RTy(0);
/// A type whose values may be seen to end. The locals from 50 on have it.
const LOUD: RTy = RTy(1);

/// What is made of `body`.
fn sunk(body: CoreExpr) -> String {
    let ty = |l| if l < 50 { T } else { LOUD };
    let mut f = Lowered {
        core: func(vec![bind(0, T), bind(1, T), bind(2, T)], body, T),
        locals: (0..60).map(ty).collect(),
        joins: 10,
        walked_back: false,
        within: Default::default(),
    };
    sink(&mut f, &mut |ty| Ok(ty != LOUD)).expect("it is well made");
    f.core.to_string()
}

fn same(body: CoreExpr) -> String {
    func(vec![bind(0, T), bind(1, T), bind(2, T)], body, T).to_string()
}

/// `let id = rhs` in front of `body`.
fn line(id: u32, rhs: Atom, body: CoreExpr) -> CoreExpr {
    bound(bind(id, T), rhs, body)
}

fn op(op: PrimOp, args: &[u32]) -> Atom {
    let args = args.iter().copied().map(LocalId).collect();
    Atom::PrimOp { op, args }
}

fn call(args: &[u32]) -> Atom {
    Atom::Call {
        callee: Callee::Known(FuncIdx(0)),
        args: args.iter().copied().map(LocalId).collect(),
    }
}

/// A cell that one way on reads is made there, whichever that is and whatever the branch asks.
#[test]
fn a_cell_is_made_where_it_is_read() {
    let cell = |rest| line(5, ctor(&[1]), rest);
    assert_eq!(
        sunk(cell(iff(0, ret(5), ret(2)))),
        same(iff(0, cell(ret(5)), ret(2)))
    );
    assert_eq!(
        sunk(cell(iff(0, ret(2), ret(5)))),
        same(iff(0, ret(2), cell(ret(5))))
    );
    let ask = |hit, miss| probe(ProbeOp::ArrayGet, &[0, 2], Some(bind(6, T)), hit, miss);
    assert_eq!(
        sunk(cell(ask(ret(6), ret(5)))),
        same(ask(ret(6), cell(ret(5))))
    );
    assert_eq!(
        sunk(cell(ask(ret(5), ret(2)))),
        same(ask(cell(ret(5)), ret(2)))
    );
    let three = |a, b, c| {
        let cases = Cases::Int(vec![(vec![0], a), (vec![1], b)]);
        switch_on(0, cases, Some(c))
    };
    assert_eq!(
        sunk(cell(three(ret(1), ret(5), ret(2)))),
        same(three(ret(1), cell(ret(5)), ret(2)))
    );
    assert_eq!(
        sunk(cell(three(ret(1), ret(2), ret(5)))),
        same(three(ret(1), ret(2), cell(ret(5))))
    );
    // Wherever in that way it is read, and wherever the branch is.
    let deep = |rest| iff(2, iff(1, ret(1), rest), ret(0));
    assert_eq!(
        sunk(deep(cell(iff(0, ret(2), line(6, call(&[5]), ret(6)))))),
        same(deep(iff(0, ret(2), cell(line(6, call(&[5]), ret(6))))))
    );
    let pair = |rest| line(5, op(PrimOp::MakeTuple, &[1, 1]), rest);
    assert_eq!(
        sunk(pair(iff(0, ret(5), ret(2)))),
        same(iff(0, pair(ret(5)), ret(2)))
    );
}

/// The constants that it alone reads go with it, and so does a cell that it alone holds.
#[test]
fn what_it_is_made_of_goes_with_it() {
    let nothing = |id, rest| line(id, ctor(&[]), rest);
    let number = |id, rest| line(id, Atom::Const(ConstId(0)), rest);
    let all = |rest| {
        nothing(
            6,
            number(7, line(8, ctor(&[6, 1]), line(5, ctor(&[8, 7]), rest))),
        )
    };
    assert_eq!(
        sunk(all(iff(0, ret(2), ret(5)))),
        same(iff(0, ret(2), all(ret(5))))
    );
    // One that something else reads stays, and so does one that no cell reads.
    let cell = |rest| line(5, ctor(&[1, 6]), rest);
    assert_eq!(
        sunk(nothing(6, cell(iff(0, ret(6), ret(5))))),
        same(nothing(6, iff(0, ret(6), cell(ret(5)))))
    );
    let alone = nothing(6, iff(0, ret(6), ret(2)));
    assert_eq!(sunk(nothing(6, iff(0, ret(6), ret(2)))), same(alone));
}

/// One that several ways on read, or none, or the branch itself, stays where it is.
#[test]
fn a_cell_that_is_read_elsewhere_stays() {
    let cell = |rest| line(5, ctor(&[1]), rest);
    let stays = |make: &dyn Fn() -> CoreExpr| assert_eq!(sunk(make()), same(make()));
    stays(&|| cell(iff(0, ret(5), ret(5))));
    stays(&|| cell(iff(0, ret(1), ret(2))));
    stays(&|| cell(iff(5, ret(5), ret(2))));
    stays(&|| cell(probe(ProbeOp::ArrayGet, &[5, 2], None, ret(5), ret(2))));
    stays(&|| cell(ret(5)));
    let cases = || Cases::Int(vec![(vec![0], ret(5))]);
    stays(&|| cell(switch_on(0, cases(), None)));
    // What is between reads it.
    stays(&|| cell(line(6, op(PrimOp::Field(0), &[5]), iff(6, ret(5), ret(2)))));
    // Both ways go on where it is read.
    stays(&|| cell(join(0, vec![], iff(0, jump(0, &[]), jump(0, &[])), ret(5))));
}

/// It is moved past what only works something out, and past nothing that does more.
#[test]
fn a_cell_is_not_moved_past_a_call() {
    let cell = |rest| line(5, ctor(&[1]), rest);
    let asks = |rest| line(6, op(PrimOp::IntEq, &[0, 2]), rest);
    assert_eq!(
        sunk(cell(asks(iff(6, ret(5), ret(2))))),
        same(asks(iff(6, cell(ret(5)), ret(2))))
    );
    let stays = |make: &dyn Fn() -> CoreExpr| assert_eq!(sunk(make()), same(make()));
    stays(&|| cell(line(6, call(&[0]), iff(6, ret(5), ret(2)))));
    stays(&|| cell(line(6, op(PrimOp::IntAdd, &[0, 2]), iff(6, ret(5), ret(2)))));
    stays(&|| {
        cell(CoreExpr::SetGlobal {
            slot: GlobalSlot(0),
            value: LocalId(2),
            body: Box::new(iff(0, ret(5), ret(2))),
        })
    });
    stays(&|| {
        cell(join(
            0,
            vec![bind(7, T)],
            jump(0, &[2]),
            iff(7, ret(5), ret(2)),
        ))
    });
}

/// Where one cell moves, those in front of it that may not are left where they are.
#[test]
fn a_cell_does_not_take_others_along() {
    let cell = |id, rest| line(id, ctor(&[1]), rest);
    let moves = |before: &dyn Fn(CoreExpr) -> CoreExpr, a: u32, b: u32| {
        assert_eq!(
            sunk(before(cell(9, iff(0, join_of(a, 9), ret(b))))),
            same(before(iff(0, cell(9, join_of(a, 9)), ret(b))))
        );
    };
    // One that a call is behind.
    moves(&|rest| cell(5, line(6, call(&[0]), rest)), 5, 6);
    // One that a line which stays reads.
    let reads = |rest| cell(5, line(6, op(PrimOp::Field(0), &[5]), rest));
    moves(&reads, 5, 6);
    // A constant that no cell reads.
    moves(&|rest| line(6, ctor(&[]), rest), 6, 2);
}

/// A call that reads both `a` and `b`.
fn join_of(a: u32, b: u32) -> CoreExpr {
    line(20, call(&[a, b]), ret(20))
}

/// It is not moved where more would be held for it than it was itself, nor where something may be seen to
/// end.
#[test]
fn a_cell_of_several_values_stays() {
    let cell = |of: &[u32], rest| line(5, ctor(of), rest);
    let stays = |of: &[u32], rest: &dyn Fn() -> CoreExpr| {
        assert_eq!(sunk(cell(of, rest())), same(cell(of, rest())));
    };
    stays(&[1, 2], &|| iff(0, ret(5), ret(0)));
    // It is held there anyway, for another way or to be asked.
    for (of, els) in [(&[1, 2], 2), (&[1, 0], 2), (&[1, 1], 2)] {
        assert_eq!(
            sunk(cell(of, iff(0, ret(5), ret(els)))),
            same(iff(0, cell(of, ret(5)), ret(els)))
        );
    }
    stays(&[50], &|| iff(0, ret(5), ret(2)));
    stays(&[50, 1], &|| iff(0, ret(5), ret(1)));
    // A read in between ends before the branch.
    let asks = |rest| line(6, op(PrimOp::IntEq, &[1, 2]), rest);
    stays(&[1, 2], &|| asks(iff(6, ret(5), ret(0))));
}

/// Only constructors and tuples are moved.
#[test]
fn nothing_else_is_moved() {
    let captures = || vec![LocalId(1)];
    let closure = || Atom::Closure {
        func_idx: FuncIdx(0),
        captures: captures(),
    };
    for make in [
        &closure as &dyn Fn() -> Atom,
        &|| op(PrimOp::MakeArray, &[1]),
        &|| op(PrimOp::Field(0), &[1]),
        &|| call(&[1]),
        &|| ctor(&[]),
    ] {
        let all = || line(5, make(), iff(0, ret(5), ret(2)));
        assert_eq!(sunk(all()), same(all()));
    }
}

/// A chain of `n` branches in which `last` is all that comes behind the last one. `first` is in front of
/// each.
fn chain(n: u32, first: &dyn Fn(u32, CoreExpr) -> CoreExpr, last: CoreExpr) -> CoreExpr {
    (0..n).rev().fold(last, |e, i| first(i, iff(0, ret(2), e)))
}

/// A cell goes to the last branch that it can, however many are in front of that.
#[test]
fn a_cell_goes_past_many_branches() {
    let cell = |rest| line(5, ctor(&[1]), rest);
    let none = |_, e| e;
    for n in [1, 2, 7, 300] {
        assert_eq!(
            sunk(cell(chain(n, &none, ret(5)))),
            same(chain(n, &none, cell(ret(5))))
        );
    }
    // Behind a branch that several ways on from it read it.
    let both = || iff(1, ret(5), iff(0, ret(5), ret(2)));
    let fork = |a, b| iff(0, a, iff(1, ret(1), b));
    assert_eq!(
        sunk(cell(fork(ret(2), both()))),
        same(fork(ret(2), cell(both())))
    );
    assert_eq!(
        sunk(cell(fork(both(), ret(2)))),
        same(fork(cell(both()), ret(2)))
    );
    assert_eq!(
        sunk(cell(fork(ret(5), ret(5)))),
        same(cell(fork(ret(5), ret(5))))
    );
}

/// What a cell that was moved is made of is read where it was moved to.
#[test]
fn what_a_moved_cell_reads_is_not_moved_past_it() {
    let inner = |rest| line(5, ctor(&[1]), rest);
    let outer = |rest| line(6, ctor(&[5]), rest);
    // `5` is read by `6` in one way on from the second branch and in the other by itself.
    let all = |second| iff(0, ret(2), inner(second));
    assert_eq!(
        sunk(inner(outer(iff(0, ret(2), iff(1, ret(6), ret(5)))))),
        same(all(iff(1, outer(ret(6)), ret(5))))
    );
}

/// At most so many lines in front of a branch are looked at, those straight in front of it, so the pass
/// takes no longer for a long row of them than for a short one.
#[test]
fn few_lines_are_looked_at() {
    let loads = |n: u32, rest| (0..n).fold(rest, |e, i| line(10 + i, op(PrimOp::Not, &[2]), e));
    let cell = |rest| line(5, ctor(&[1]), rest);
    let branch = |a, b| iff(0, a, b);
    let most = u32::try_from(MOST).expect("a few");
    assert_eq!(
        sunk(cell(loads(most - 1, branch(ret(5), ret(2))))),
        same(loads(most - 1, branch(cell(ret(5)), ret(2))))
    );
    let stays = || cell(loads(most, branch(ret(5), ret(2))));
    assert_eq!(sunk(stays()), same(stays()));
}

/// Each block of a function is numbered once, with those in it behind it.
#[test]
fn blocks_are_in_order() {
    let body = iff(
        0,
        join(0, vec![], jump(0, &[]), iff(1, ret(1), ret(2))),
        ret(0),
    );
    let all = Reads::of(&body);
    let texts: Vec<_> = blocks(&body).map(|e| same(e.clone())).collect();
    assert_eq!(texts.len(), all.ends.len());
    let sizes = blocks(&body).map(|e| blocks(e).count());
    let ends: Vec<usize> = sizes.enumerate().map(|(at, n)| at + n).collect();
    assert_eq!(all.ends, ends);
    for (at, block) in blocks(&body).enumerate() {
        let mut next = at + 1;
        for way in after(block) {
            assert_eq!(same(way.clone()), texts[next]);
            next = all.end(next);
        }
        assert_eq!(next, all.end(at));
    }
}

/// What [`copy`] makes of `body`, and whether it was asked to.
fn copied(body: CoreExpr) -> Option<String> {
    let ty = |l| if l < 50 { T } else { LOUD };
    let may = may_copy(&body);
    let mut f = Lowered {
        core: func(vec![bind(0, T), bind(1, T), bind(2, T)], body, T),
        locals: (0..60).map(ty).collect(),
        joins: 10,
        walked_back: false,
        within: Default::default(),
    };
    let copied = copy(&mut f, &mut |ty| Ok(ty != LOUD)).expect("it is well made");
    assert!(may || !copied);
    copied.then(|| f.core.to_string())
}

/// `let id` be an update of `base` that sets its first field to %1, in front of `body`.
fn update(id: u32, base: u32, body: CoreExpr) -> CoreExpr {
    let rhs = Atom::Update {
        base: LocalId(base),
        variant: crate::testkit::variant(),
        sets: vec![(0, LocalId(1))],
    };
    line(id, rhs, body)
}

/// A cell that one way updates and another reads is made in each, under a name of its own.
#[test]
fn a_cell_that_is_updated_is_made_in_each_way() {
    let cell = |id, rest| line(id, ctor(&[1, 2]), rest);
    let updates = |of| update(6, of, ret(6));
    let got = copied(cell(5, iff(0, updates(5), ret(5))));
    let want = iff(0, cell(5, updates(5)), cell(60, ret(60)));
    assert_eq!(got, Some(same(want)));
    let got = copied(cell(5, iff(0, ret(5), updates(5))));
    let want = iff(0, cell(5, ret(5)), cell(60, updates(60)));
    assert_eq!(got, Some(same(want)));
    // Both do.
    let more = |of| update(7, of, ret(7));
    let got = copied(cell(5, iff(0, updates(5), more(5))));
    let want = iff(0, cell(5, updates(5)), cell(60, more(60)));
    assert_eq!(got, Some(same(want)));
    // A way that does not read it does not make it.
    let three = |a, b, c| {
        let cases = Cases::Int(vec![(vec![0], a), (vec![1], b)]);
        switch_on(0, cases, Some(c))
    };
    let got = copied(cell(5, three(ret(5), ret(2), updates(5))));
    let want = three(cell(5, ret(5)), ret(2), cell(60, updates(60)));
    assert_eq!(got, Some(same(want)));
    // What works something out may be in between, and a probe may be the branch.
    let asks = |rest| line(8, op(PrimOp::IntEq, &[0, 2]), rest);
    let ask = |hit, miss| probe(ProbeOp::ArrayGet, &[0, 2], Some(bind(9, T)), hit, miss);
    let got = copied(cell(5, asks(ask(updates(5), ret(5)))));
    let want = asks(ask(cell(5, updates(5)), cell(60, ret(60))));
    assert_eq!(got, Some(same(want)));
    // So it is at the next branch that it comes to.
    let got = copied(cell(5, iff(0, ret(5), iff(1, updates(5), ret(5)))));
    let inner = iff(1, cell(60, updates(60)), cell(61, ret(61)));
    assert_eq!(got, Some(same(iff(0, cell(5, ret(5)), inner))));
}

#[test]
fn some_cells_are_not_copied() {
    let cell = |rest| line(5, ctor(&[1, 2]), rest);
    let updates = || update(6, 5, ret(6));
    let stays = |body: CoreExpr| assert_eq!(copied(body), None);
    // One way reads it, or nothing updates it, or what does reads it for something else too.
    stays(cell(iff(0, updates(), ret(2))));
    stays(cell(iff(0, ret(5), ret(5))));
    stays(cell(iff(0, update(6, 5, join_of(5, 6)), ret(5))));
    let own = Atom::Update {
        base: LocalId(5),
        variant: crate::testkit::variant(),
        sets: vec![(0, LocalId(5))],
    };
    stays(cell(iff(0, line(6, own, ret(6)), ret(5))));
    // The branch asks of it, or something in between reads it or does more than work something out.
    stays(cell(iff(5, updates(), ret(5))));
    stays(cell(line(
        7,
        op(PrimOp::Field(0), &[5]),
        iff(0, updates(), ret(5)),
    )));
    stays(cell(line(7, call(&[0]), iff(0, updates(), ret(5)))));
    // It holds what may be seen to end, or is no constructor.
    stays(line(5, ctor(&[1, 50]), iff(0, updates(), ret(5))));
    stays(line(5, call(&[1]), iff(0, updates(), ret(5))));
    // It comes to no branch.
    stays(cell(updates()));
    stays(cell(join(
        0,
        vec![],
        iff(0, jump(0, &[]), jump(0, &[])),
        updates(),
    )));
}

/// What the cell is made of is held up to the update, so a call may not be in front of that.
#[test]
fn a_cell_is_not_copied_where_it_is_updated_behind_a_call() {
    let cell = |rest| line(5, ctor(&[1, 2]), rest);
    let updates = || update(6, 5, ret(6));
    let goes = |way: CoreExpr| copied(cell(iff(0, way, ret(5)))).is_some();
    let calls = |rest| line(20, call(&[2]), rest);
    assert!(goes(updates()));
    assert!(goes(update(6, 5, calls(ret(6)))));
    assert!(!goes(calls(updates())));
    let parts = |rest| CoreExpr::LetParts {
        binds: vec![bind(20, T), bind(21, T)],
        callee: Callee::Known(FuncIdx(0)),
        args: vec![LocalId(2)],
        body: Box::new(rest),
    };
    assert!(!goes(parts(updates())));
    assert!(goes(join(0, vec![], jump(0, &[]), updates())));
    assert!(!goes(join(0, vec![], calls(jump(0, &[])), updates())));
    assert!(goes(join(
        0,
        vec![],
        update(6, 5, jump(0, &[])),
        calls(ret(2))
    )));
    // It may be where it is not updated, and where one way does that every other is looked at too.
    let other = |way| copied(cell(iff(0, updates(), way))).is_some();
    assert!(other(calls(ret(5))));
    assert!(!other(calls(update(7, 5, ret(7)))));
}

/// So many ways on, so long a way and so many cells, and no more.
#[test]
fn few_cells_are_copied() {
    let cell = |id, rest| line(id, ctor(&[1, 2]), rest);
    let cases = |n: i64| {
        let arms = (0..n).map(|i| (vec![i], ret(5))).collect();
        let cases = Cases::Int(arms);
        cell(5, switch_on(0, cases, Some(update(6, 5, ret(6)))))
    };
    let most = i64::try_from(WAYS).expect("a few");
    assert!(copied(cases(most - 1)).is_some());
    assert_eq!(copied(cases(most)), None);
    let long = |n: usize| {
        let lines = (0..n).map(|i| 100 + u32::try_from(i).expect("a few"));
        let way = lines.fold(ret(5), |e, id| line(id, op(PrimOp::Not, &[2]), e));
        cell(5, iff(0, update(6, 5, ret(6)), way))
    };
    assert!(copied(long(NODES - 1)).is_some());
    assert_eq!(copied(long(NODES)), None);
    // Each of them is behind the branch of the one in front.
    let many = |n: u32| {
        (0..n).fold(ret(2), |e, i| {
            let id = 200 + 10 * i;
            cell(
                id,
                iff(0, update(id + 1, id, ret(id + 1)), join_then(id, id + 2, e)),
            )
        })
    };
    let made = |n: u32| {
        let text = copied(many(n)).expect("the first is");
        text.matches("= ctor").count()
    };
    let most = u32::try_from(CELLS).expect("a few");
    assert_eq!(made(3), 6);
    // One is looked at again in the way that it was copied to.
    let all = made(most + 20);
    assert!(
        all < usize::try_from(most + 20 + most).expect("a few"),
        "{all}"
    );
    assert!(all > usize::try_from(most + 20).expect("a few"), "{all}");
}

/// A call with `a`, which gives `id`, in front of `rest`.
fn join_then(a: u32, id: u32, rest: CoreExpr) -> CoreExpr {
    line(id, call(&[a]), rest)
}
