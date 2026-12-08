use super::*;
use crate::testkit::{
    bind, bound, ctor, field, func, iff, join, jump, probe, ret, switch, tail_call,
};
use crate::{CaptureIdx, GlobalSlot, ProbeOp};
use scarlet_ir::TypeId;
use scarlet_ir::intrinsic::Intrinsic;
use scarlet_ir::rty::{PrimIds, RTy};

/// A pool with a type of cells, `Int` and a type with no cells.
fn pool() -> (ResolvedPool, RTy, RTy, RTy) {
    let mut p = ResolvedPool::new(PrimIds::default());
    let cell = p.mk_con(TypeId(7), Repr::Counted, &[]).unwrap();
    let int = p.mk_con(p.prims().int, Repr::Counted, &[]).unwrap();
    let word = p.mk_con(TypeId(8), Repr::Word, &[]).unwrap();
    (p, cell, int, word)
}

fn lending(pool: &ResolvedPool, fns: &[CoreFn]) -> Lending {
    Lending::new(pool, fns.iter().map(Ok), &Default::default()).unwrap()
}

fn of(params: &[usize]) -> Lent {
    params.iter().copied().fold(Lent::NONE, Lent::with)
}

fn known(f: u32) -> Callee {
    Callee::Known(FuncIdx(f))
}

fn call(callee: Callee, args: &[u32]) -> Atom {
    let args = args.iter().copied().map(LocalId).collect();
    Atom::Call { callee, args }
}

/// What the only function of a program can be lent, when its body is `body` and it has a cell in
/// `%0`, another in `%1` and an Int in `%2`.
fn lendable(body: impl FnOnce(RTy) -> CoreExpr) -> Lent {
    let (p, cell, int, _) = pool();
    let params = vec![bind(0, cell), bind(1, cell), bind(2, int)];
    let f = func(params, body(cell), int);
    lending(&p, &[f]).lendable(FuncIdx(0))
}

#[test]
fn what_is_only_looked_at_can_be_lent() {
    let both = of(&[0, 1]);
    assert_eq!(lendable(|_| ret(2)), both);
    assert_eq!(lendable(|_| switch(0, vec![(vec![0], ret(2))], None)), both);
    assert_eq!(lendable(|_| iff(0, ret(2), ret(2))), both);
    let looks = |op| move |t| bound(bind(3, t), Atom::prim(op, vec![LocalId(0)]), ret(2));
    assert_eq!(lendable(looks(PrimOp::Field(0))), both);
    assert_eq!(lendable(looks(PrimOp::TupleField(0))), both);
    let found =
        |op, args: &'static [u32]| move |t| probe(op, args, Some(bind(3, t)), ret(2), ret(2));
    assert_eq!(lendable(found(ProbeOp::ArrayGet, &[0, 2])), both);
    assert_eq!(lendable(found(ProbeOp::MapGet, &[0, 1])), both);
}

#[test]
fn what_the_body_keeps_cannot_be_lent() {
    let one = of(&[1]);
    assert_eq!(lendable(|_| ret(0)), one);
    assert_eq!(lendable(|t| bound(bind(3, t), ctor(&[0]), ret(2))), one);
    let named = |t| bound(bind(3, t), Atom::Local(LocalId(0)), ret(2));
    assert_eq!(lendable(named), one);
    for op in [
        PrimOp::MakeTuple,
        PrimOp::MakeArray,
        PrimOp::ArrayAppend,
        PrimOp::ArrayPrepend,
        PrimOp::ArrayConcat,
    ] {
        let array = |t| bound(bind(3, t), Atom::prim(op, vec![LocalId(0)]), ret(2));
        assert_eq!(lendable(array), one, "{op:?}");
    }
    let update = |t| {
        let rhs = Atom::Update {
            base: LocalId(0),
            variant: crate::testkit::variant(),
            sets: vec![(0, LocalId(2))],
        };
        bound(bind(3, t), rhs, ret(2))
    };
    assert_eq!(lendable(update), one);
    let closure = |t| {
        let rhs = Atom::Closure {
            func_idx: FuncIdx(0),
            captures: vec![LocalId(0)],
        };
        bound(bind(3, t), rhs, ret(2))
    };
    assert_eq!(lendable(closure), one);
    let global = |_| CoreExpr::SetGlobal {
        slot: GlobalSlot(0),
        value: LocalId(0),
        body: Box::new(ret(2)),
    };
    assert_eq!(lendable(global), one);
    let joined = |t| join(0, vec![bind(3, t)], jump(0, &[0]), ret(2));
    assert_eq!(lendable(joined), one);
    let set = |t| {
        probe(
            ProbeOp::ArraySet,
            &[0, 2, 2],
            Some(bind(3, t)),
            ret(2),
            ret(2),
        )
    };
    assert_eq!(lendable(set), one);
    let swap = |t| {
        probe(
            ProbeOp::ArraySwap,
            &[0, 2, 2],
            Some(bind(3, t)),
            ret(2),
            ret(2),
        )
    };
    assert_eq!(lendable(swap), one);
    let kept = |t| {
        probe(
            ProbeOp::ArraySet,
            &[1, 2, 0],
            Some(bind(3, t)),
            ret(2),
            ret(2),
        )
    };
    assert_eq!(lendable(kept), Lent::NONE);
    let built = |t| {
        let rhs = Atom::Intrinsic {
            intrinsic: Intrinsic::MapSet,
            args: vec![LocalId(0), LocalId(2), LocalId(2)],
        };
        bound(bind(3, t), rhs, ret(2))
    };
    assert_eq!(lendable(built), one);
}

/// The others can go behind the first part of a join only where nothing else holds that, so to be
/// lent it costs nothing. Every part of it can be, and so can what they are read out of.
#[test]
fn what_is_a_part_of_a_join_can_be_lent() {
    let both = of(&[0, 1]);
    let append = |args| Atom::Intrinsic {
        intrinsic: Intrinsic::BinaryAppend,
        args,
    };
    let prim = |op| move |args| Atom::prim(op, args);
    type Make<'a> = &'a dyn Fn(Vec<LocalId>) -> Atom;
    let joins: [(Make<'_>, usize); 7] = [
        (&prim(PrimOp::StringConcat), 2),
        (&prim(PrimOp::StringConcatMany), 2),
        (&prim(PrimOp::StringConcatMany), 5),
        (&prim(PrimOp::BinaryConcatMany), 2),
        (&prim(PrimOp::BinaryConcatMany), 5),
        (&prim(PrimOp::BinaryAppendInt), 3),
        (&append, 2),
    ];
    let (p, t, int, _) = pool();
    for (op, n) in joins {
        let parts = |from: u32| (from..from + 2).map(LocalId).cycle().take(n).collect();
        let body = |t| bound(bind(3, t), op(parts(0)), ret(3));
        assert_eq!(lendable(body), both, "{}", op(parts(0)));
        // What is made is kept where it goes, and so is a part that something else keeps.
        let stored = |t| {
            bound(
                bind(3, t),
                op(parts(0)),
                bound(bind(4, t), ctor(&[0]), ret(2)),
            )
        };
        assert_eq!(lendable(stored), of(&[1]));
        let made = bound(bind(5, t), op(parts(3)), ret(5));
        let body = field(bind(3, t), 0, 0, field(bind(4, t), 0, 1, made));
        let lends = lending(&p, &[func(vec![bind(0, t), bind(1, int)], body, t)]);
        let version = Version {
            of: FuncIdx(0),
            lent: of(&[0]),
        };
        assert_eq!(lends.lendable(FuncIdx(0)), of(&[0]));
        let all = lends.locals(version).into_iter().map(|l| l.0);
        assert_eq!(all.collect::<Vec<u32>>(), [0, 3, 4]);
    }
}

/// Whoever calls a value gives up what it passes, and the value too.
#[test]
fn what_a_function_value_is_passed_cannot_be_lent() {
    let args = |t| bound(bind(3, t), call(Callee::Local(LocalId(2)), &[0]), ret(2));
    assert_eq!(lendable(args), of(&[1]));
    let callee = |_| tail_call(Callee::Local(LocalId(0)), &[2]);
    assert_eq!(lendable(callee), of(&[1]));
}

/// Only a frame that runs as a closure has one, and a version is called by name.
#[test]
fn a_function_that_reads_its_closure_has_no_version() {
    for load in [Load::Capture(CaptureIdx(0)), Load::SelfClosure] {
        let body = |t| bound(bind(3, t), Atom::Load(load), ret(2));
        assert_eq!(lendable(body), Lent::NONE);
    }
    let body = |t| bound(bind(3, t), Atom::Load(Load::Global(GlobalSlot(0))), ret(2));
    assert_eq!(lendable(body), of(&[0, 1]));
}

#[test]
fn an_int_and_what_has_no_cells_are_never_lent() {
    let (p, cell, int, word) = pool();
    let var = [int, word, cell];
    let params = var.iter().zip(0..).map(|(ty, i)| bind(i, *ty)).collect();
    let lending = lending(&p, &[func(params, ret(0), int)]);
    assert_eq!(lending.lendable(FuncIdx(0)), of(&[2]));
    assert_eq!(lending.lendable(FuncIdx(1)), Lent::NONE);
}

/// A parameter can be lent when every function that it is passed to can be lent it, around every
/// cycle, and not when one of them keeps it.
#[test]
fn a_parameter_is_as_lendable_as_where_it_is_passed() {
    let (p, t, _, _) = pool();
    // Each passes its two to the next, and the last to the first the other way round.
    let cycle = |last: CoreExpr| {
        let params = || vec![bind(0, t), bind(1, t), bind(2, t)];
        let one = |to, args| func(params(), tail_call(known(to), args), t);
        [
            one(1, &[0, 1, 2]),
            one(2, &[0, 1, 2]),
            func(
                params(),
                bound(bind(3, t), call(known(0), &[1, 0, 2]), last),
                t,
            ),
        ]
    };
    let new = || bound(bind(4, t), ctor(&[]), ret(4));
    let lends = lending(&p, &cycle(new()));
    assert!((0..3).all(|f| lends.lendable(FuncIdx(f)) == of(&[0, 1, 2])));
    // One of the two is kept in the last, and so either may be.
    let lends = lending(&p, &cycle(ret(0)));
    assert!((0..3).all(|f| lends.lendable(FuncIdx(f)) == of(&[2])));
    let lends = lending(&p, &cycle(ret(2)));
    assert!((0..3).all(|f| lends.lendable(FuncIdx(f)) == of(&[0, 1])));
    // A call of itself is one of the function it is in.
    let own = |args: &[u32]| {
        let body = bound(bind(3, t), call(Callee::Self_, args), ret(1));
        lending(&p, &[func(vec![bind(0, t), bind(1, t)], body, t)]).lendable(FuncIdx(0))
    };
    assert_eq!(own(&[0, 1]), of(&[0]));
    assert_eq!(own(&[1, 0]), Lent::NONE);
    // There is nothing to ask of a function that there is not.
    let lends = lending(&p, &[func(vec![bind(0, t)], tail_call(known(9), &[0]), t)]);
    assert_eq!(lends.lendable(FuncIdx(0)), Lent::NONE);
}

/// A part is lent with what it is of where nothing keeps it, and so are its parts. An Int and what
/// has no cells are not.
#[test]
fn a_part_that_is_kept_is_not_lent_and_what_it_is_of_is() {
    let (p, t, int, word) = pool();
    let f = |end: CoreExpr| {
        let body = field(bind(2, t), 0, 0, field(bind(3, t), 2, 1, end));
        let body = field(bind(4, int), 0, 1, field(bind(5, word), 0, 2, body));
        func(vec![bind(0, t), bind(1, t)], body, t)
    };
    let new = |end| bound(bind(6, t), ctor(&[]), end);
    let locals = |f: CoreFn, lent: &[usize]| {
        let lending = lending(&p, &[f]);
        assert_eq!(lending.lendable(FuncIdx(0)), of(&[0, 1]));
        let of = Version {
            of: FuncIdx(0),
            lent: of(lent),
        };
        let all = lending.locals(of).into_iter();
        all.map(|l| l.0).collect::<Vec<u32>>()
    };
    let looks = || f(new(ret(6)));
    assert_eq!(locals(looks(), &[0, 1]), [0, 1, 2, 3]);
    assert_eq!(locals(looks(), &[0]), [0, 2, 3]);
    assert_eq!(locals(looks(), &[1]), [1]);
    assert_eq!(locals(looks(), &[]), []);
    // The inner part is kept, or the outer, whose own part is then the frame's.
    assert_eq!(locals(f(ret(3)), &[0]), [0, 2]);
    assert_eq!(locals(f(ret(2)), &[0]), [0]);
    // It is passed where it can be lent, and where it cannot.
    let passed = |args: &[u32]| f(bound(bind(6, t), call(Callee::Self_, args), ret(6)));
    assert_eq!(locals(passed(&[3, 2]), &[0]), [0, 2, 3]);
    let body = field(bind(2, t), 0, 0, tail_call(known(0), &[2]));
    let keeps = func(vec![bind(0, t)], ret(0), t);
    let lends = lending(&p, &[keeps, func(vec![bind(0, t)], body, t)]);
    assert_eq!(lends.lendable(FuncIdx(1)), of(&[0]));
    let version = Version {
        of: FuncIdx(1),
        lent: of(&[0]),
    };
    assert_eq!(lends.locals(version), BTreeSet::from([LocalId(0)]));
}

/// A cell that more than three parts of are read at once is taken apart with one instruction where
/// the frame holds it, so it is not lent. Its parts need not be told apart by what they are.
#[test]
fn a_cell_that_much_is_read_of_at_once_is_not_lent() {
    let one = of(&[1]);
    let both = of(&[0, 1]);
    // Reads of `cell`, the first of them bound to `at`, in front of `end`.
    fn all(t: RTy, cell: u32, at: u32, fields: &[u16], end: CoreExpr) -> CoreExpr {
        let each: Vec<(u32, u16)> = (at..).zip(fields.iter().copied()).collect();
        let each = each.into_iter().rev();
        each.fold(end, |end, (to, n)| field(bind(to, t), cell, n, end))
    }
    fn reads(t: RTy, fields: &[u16], end: CoreExpr) -> CoreExpr {
        all(t, 0, 3, fields, end)
    }
    fn case(body: CoreExpr) -> CoreExpr {
        switch(0, vec![(vec![0], body)], Some(ret(2)))
    }
    assert_eq!(lendable(|t| case(reads(t, &[0, 1, 2], ret(2)))), both);
    assert_eq!(lendable(|t| case(reads(t, &[0, 1, 2, 5], ret(2)))), one);
    let more = |t| case(reads(t, &[0, 1, 2, 3, 4], ret(2)));
    assert_eq!(lendable(more), one);
    // It is so on each way, and what is in the default is a case too.
    let default = |t| {
        switch(
            0,
            vec![(vec![0], ret(2))],
            Some(reads(t, &[3, 2, 1, 0], ret(2))),
        )
    };
    assert_eq!(lendable(default), one);
    let (_, _, int, _) = pool();
    let ints = |_| case(reads(int, &[0, 1, 2, 3], ret(2)));
    assert_eq!(lendable(ints), one);
    // One read twice, or that another line parts from the rest, or on another way.
    let again = |t| case(reads(t, &[0, 1, 2, 1], ret(2)));
    assert_eq!(lendable(again), both);
    let parted = |t| {
        let rest = field(bind(7, t), 0, 3, ret(2));
        case(reads(t, &[0, 1, 2], bound(bind(6, t), ctor(&[]), rest)))
    };
    assert_eq!(lendable(parted), both);
    let ways = |t| {
        let other = field(bind(7, t), 0, 3, field(bind(8, t), 0, 4, ret(2)));
        let first = reads(t, &[0, 1], ret(2));
        switch(0, vec![(vec![0], first), (vec![1], other)], None)
    };
    assert_eq!(lendable(ways), both);
    // Where no case says which constructor it is, it is never taken apart.
    assert_eq!(lendable(|t| reads(t, &[0, 1, 2, 3], ret(2))), both);
    // What a function's cases say of its locals is nothing to the next.
    let (p, t, int, _) = pool();
    let params = || vec![bind(0, t), bind(1, t), bind(2, int)];
    let first = func(params(), case(ret(2)), int);
    let second = func(params(), reads(t, &[0, 1, 2, 3], ret(2)), int);
    assert_eq!(lending(&p, &[first, second]).lendable(FuncIdx(1)), both);
    // Two cells, of which each has few.
    let two = |t| {
        let both = reads(t, &[0, 1, 2], all(t, 1, 7, &[0, 1], ret(2)));
        case(switch(1, vec![(vec![0], both)], Some(ret(2))))
    };
    assert_eq!(lendable(two), both);
    // A part is the frame's own then, and what it is of is lent.
    let (p, t, int, _) = pool();
    let parts = all(t, 2, 3, &[0, 1, 2, 3], ret(1));
    let body = switch(2, vec![(vec![0], parts)], Some(ret(1)));
    let body = case(field(bind(2, t), 0, 0, body));
    let lends = lending(&p, &[func(vec![bind(0, t), bind(1, int)], body, int)]);
    assert_eq!(lends.lendable(FuncIdx(0)), of(&[0]));
    let version = Version {
        of: FuncIdx(0),
        lent: of(&[0]),
    };
    assert_eq!(lends.locals(version), BTreeSet::from([LocalId(0)]));
}

/// A version has the next place, and the same one is asked for again. When there are enough, a
/// call gets the one that is lent most of what it can lend.
#[test]
fn versions_have_places_behind_the_functions() {
    let (p, t, _, _) = pool();
    let params = || (0..5).map(|i| bind(i, t)).collect();
    let itself = || call(Callee::Self_, &[0, 1, 2, 3, 4]);
    let body = || bound(bind(5, t), itself(), ret(5));
    let fns = [func(params(), body(), t), func(params(), body(), t)];
    let mut lending = lending(&p, &fns);
    let own = |f| Version {
        of: FuncIdx(f),
        lent: Lent::NONE,
    };
    assert_eq!(lending.version(FuncIdx(1)), Some(own(1)));
    assert_eq!(lending.version(FuncIdx(2)), None);
    assert_eq!(lending.lend(FuncIdx(1), Lent::NONE), (FuncIdx(1), own(1)));
    let mut ask = |f, lent: &[usize]| {
        let (at, version) = lending.lend(FuncIdx(f), of(lent));
        assert_eq!(version.of, FuncIdx(f));
        assert_eq!(lending.version(at), Some(version));
        (at.0, version.lent)
    };
    assert_eq!(ask(1, &[0]), (2, of(&[0])));
    assert_eq!(ask(0, &[0]), (3, of(&[0])));
    assert_eq!(ask(1, &[0, 1, 2]), (4, of(&[0, 1, 2])));
    assert_eq!(ask(1, &[0]), (2, of(&[0])));
    // Those are two.
    assert_eq!(ask(1, &[4]), (1, Lent::NONE));
    assert_eq!(ask(1, &[0, 4]), (2, of(&[0])));
    assert_eq!(ask(1, &[0, 1, 2, 3]), (4, of(&[0, 1, 2])));
    assert_eq!(ask(1, &[0, 1, 2]), (4, of(&[0, 1, 2])));
    assert_eq!(ask(1, &[0, 2]), (2, of(&[0])));
    assert_eq!(ask(0, &[4]), (5, of(&[4])));
}

/// A function that could not be lowered is told of, and not taken for one to which nothing can be
/// lent.
#[test]
fn a_function_that_is_not_there_is_an_error() {
    let (p, _, _, _) = pool();
    let why = LinkError::Internal(InternalLinkError::NoBody(FuncIdx(0)));
    let none = std::iter::once(Err(why.clone()));
    assert_eq!(Lending::new(&p, none, &Default::default()).err(), Some(why));
}

/// A version is made of a function that calls itself, and of one that such a function calls, when
/// something can be lent to it. To a long one nothing can.
#[test]
fn only_what_a_walk_comes_to_has_versions() {
    let (p, t, _, _) = pool();
    let new = |end| bound(bind(1, t), ctor(&[]), end);
    let one = |body| func(vec![bind(0, t)], body, t);
    let long = |n: u32, end| (2..n + 2).fold(end, |e, i| bound(bind(i, t), ctor(&[]), e));
    let calls = |to, end| bound(bind(1, t), call(known(to), &[0]), end);
    // Of these it is the first that calls itself, and it calls the second.
    let walk = calls(0, bound(bind(2, t), call(known(1), &[0]), ret(1)));
    let fns = [
        one(walk),
        one(calls(2, ret(1))),
        one(new(ret(1))),
        one(new(ret(1))),
        one(calls(0, ret(1))),
        one(calls(5, ret(0))),
        // Eighty nodes, and one more.
        one(calls(6, long(78, ret(1)))),
        one(calls(7, long(79, ret(1)))),
    ];
    let mut lending = lending(&p, &fns);
    let opens = [true, true, true, false, false, false, true, false];
    let walks = [0, 5, 6];
    for (f, opens) in (0..).zip(opens) {
        let this = FuncIdx(f);
        assert_eq!(lending.walks(this), walks.contains(&f), "{f}");
        assert_eq!(lending.opens(this), opens, "{f}");
        let lent = lending.lendable(this).none();
        assert_eq!(lent, [5, 7].contains(&f), "{f}");
        let (_, version) = lending.lend(this, of(&[0]));
        assert_eq!(!version.lent.none(), opens, "{f}");
    }
}
