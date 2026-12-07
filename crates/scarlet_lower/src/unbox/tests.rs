use super::*;
use crate::Level;
use crate::testkit::{bind, bound, func, iff, local, ret, tail_call};
use scarlet_ir::TypeId;
use scarlet_ir::rty::{PrimIds, Repr};

/// The types of the tests' locals.
struct Types {
    pool: ResolvedPool,
    int: RTy,
    float: RTy,
    cell: RTy,
    var: RTy,
    /// A cell and an Int.
    pair: RTy,
    /// A variable and an Int.
    generic: RTy,
    /// A Float and an Int.
    numbers: RTy,
    /// Nine Ints.
    nine: RTy,
}

fn types() -> Types {
    let mut pool = ResolvedPool::new(PrimIds::default());
    let prims = pool.prims();
    let int = pool.mk_con(prims.int, Repr::Counted, &[]).unwrap();
    let float = pool.mk_con(prims.float, Repr::Word, &[]).unwrap();
    let cell = pool.mk_con(TypeId(40), Repr::Counted, &[]).unwrap();
    let var = pool.mk_bound(0).unwrap();
    Types {
        pair: pool.mk_tuple(&[cell, int]).unwrap(),
        generic: pool.mk_tuple(&[var, int]).unwrap(),
        numbers: pool.mk_tuple(&[float, int]).unwrap(),
        nine: pool.mk_tuple(&[int; 9]).unwrap(),
        pool,
        int,
        float,
        cell,
        var,
    }
}

/// Where the first worker goes.
const FIRST: usize = 10;

fn known(f: u32) -> Callee {
    Callee::Known(FuncIdx(f))
}

fn call(callee: Callee, args: &[u32]) -> Atom {
    let args = args.iter().copied().map(local).collect();
    Atom::Call { callee, args }
}

fn tuple(parts: &[u32]) -> Atom {
    Atom::prim(
        PrimOp::MakeTuple,
        parts.iter().copied().map(local).collect(),
    )
}

fn part(of: u32, i: u16) -> Atom {
    Atom::prim(PrimOp::TupleField(i), vec![local(of)])
}

/// The type of each local `f` binds, by its number.
fn locals_of(f: &CoreFn) -> TiVec<LocalId, RTy> {
    let mut types: BTreeMap<u32, RTy> = f.params.iter().map(|p| (p.id.0, p.ty)).collect();
    each_ref(&f.body, &mut |e| match e {
        CoreExpr::Let { bind, .. } => {
            types.insert(bind.id.0, bind.ty);
        }
        CoreExpr::LetParts { binds, .. } => {
            types.extend(binds.iter().map(|b| (b.id.0, b.ty)));
        }
        CoreExpr::Join { params, .. } => {
            types.extend(params.iter().map(|p| (p.id.0, p.ty)));
        }
        CoreExpr::SetGlobal { .. }
        | CoreExpr::Drop { .. }
        | CoreExpr::Open { .. }
        | CoreExpr::Switch { .. }
        | CoreExpr::NoArm
        | CoreExpr::If { .. }
        | CoreExpr::Probe { .. }
        | CoreExpr::Ret(_)
        | CoreExpr::RetParts(_)
        | CoreExpr::TailCall { .. }
        | CoreExpr::Jump { .. } => {}
    });
    let mut locals = TiVec::new();
    let last = types.keys().last().copied().unwrap_or(0);
    for id in 0..=last {
        locals
            .push(types.get(&id).copied().unwrap_or(RTy(0)))
            .unwrap();
    }
    locals
}

/// `pull(a, n)`: the tuple of its parameters, or itself behind a call of itself.
fn pull(t: &Types) -> CoreFn {
    let behind = bound(
        bind(4, t.pair),
        call(Callee::Self_, &[0, 1]),
        bound(
            bind(5, t.cell),
            part(4, 0),
            bound(
                bind(6, t.int),
                part(4, 1),
                bound(bind(7, t.pair), tuple(&[5, 6]), ret(7)),
            ),
        ),
    );
    let made = bound(bind(3, t.pair), tuple(&[0, 1]), ret(3));
    let body = bound(bind(2, t.int), Atom::Bool(true), iff(2, made, behind));
    func(vec![bind(0, t.cell), bind(1, t.int)], body, t.pair)
}

/// `passes(a, n)`: the tuple of its parameters, or what a call of itself gives, as it is.
fn passes(t: &Types) -> CoreFn {
    let behind = bound(bind(4, t.pair), call(Callee::Self_, &[0, 1]), ret(4));
    let made = bound(bind(3, t.pair), tuple(&[0, 1]), ret(3));
    let body = bound(bind(2, t.int), Atom::Bool(true), iff(2, made, behind));
    func(vec![bind(0, t.cell), bind(1, t.int)], body, t.pair)
}

/// A caller of `f` that reads both fields of what it gives.
fn reader(t: &Types, f: u32) -> CoreFn {
    let body = bound(
        bind(2, t.pair),
        call(known(f), &[0, 1]),
        bound(
            bind(3, t.cell),
            part(2, 0),
            bound(bind(4, t.int), part(2, 1), ret(4)),
        ),
    );
    func(vec![bind(0, t.cell), bind(1, t.int)], body, t.int)
}

fn plan(t: &Types, fns: &[(u32, &CoreFn)], tops: &[&CoreFn]) -> Plan {
    let fns = fns.iter().map(|(f, core)| (FuncIdx(*f), *core)).collect();
    Plan::new(&t.pool, &fns, tops, FIRST).unwrap()
}

/// Every node of `e`.
fn nodes(e: &CoreExpr) -> Vec<&CoreExpr> {
    let mut all = Vec::new();
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        all.push(e);
        match e {
            CoreExpr::Let { body, .. }
            | CoreExpr::LetParts { body, .. }
            | CoreExpr::SetGlobal { body, .. } => work.push(body),
            CoreExpr::Join { cont, body, .. } => work.extend([&**cont, &**body]),
            CoreExpr::If { then, els, .. } => work.extend([&**then, &**els]),
            CoreExpr::Probe { hit, miss, .. } => work.extend([&**hit, &**miss]),
            CoreExpr::Switch { cases, default, .. } => {
                work.extend(cases.arms());
                work.extend(default.as_deref());
            }
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
            CoreExpr::NoArm
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. } => {}
        }
    }
    all
}

fn builds(e: &CoreExpr) -> usize {
    let made = |e: &&CoreExpr| {
        matches!(
            e,
            CoreExpr::Let {
                rhs: Atom::PrimOp {
                    op: PrimOp::MakeTuple,
                    ..
                },
                ..
            }
        )
    };
    nodes(e).into_iter().filter(made).count()
}

#[test]
fn a_function_that_builds_its_tuple_and_calls_itself_behind_a_call_has_a_worker() {
    let t = types();
    let f = pull(&t);
    let plan = plan(&t, &[(0, &f), (1, &reader(&t, 0))], &[]);
    assert_eq!(
        plan.workers().collect::<Vec<_>>(),
        [(FuncIdx(0), FuncIdx(10))]
    );
    let mut locals = locals_of(&f);
    let worker = plan
        .worker(&t.pool, FuncIdx(0), &f, &mut locals, &mut Within::new())
        .unwrap();
    assert_eq!(worker.results, Results::Parts(vec![t.cell, t.int]));
    assert_eq!(builds(&worker.body), 0, "{}", worker.body);
    let all = nodes(&worker.body);
    let calls: Vec<&CoreExpr> = all
        .iter()
        .copied()
        .filter(|e| matches!(e, CoreExpr::LetParts { .. }))
        .collect();
    assert!(
        matches!(
            calls.as_slice(),
            [CoreExpr::LetParts {
                callee: Callee::Self_,
                binds,
                ..
            }] if binds.len() == 2
        ),
        "{}",
        worker.body
    );
    let rets: Vec<&CoreExpr> = all
        .iter()
        .copied()
        .filter(|e| matches!(e, CoreExpr::RetParts(_) | CoreExpr::Ret(_)))
        .collect();
    assert_eq!(rets.len(), 2);
    assert!(
        rets.iter()
            .all(|e| matches!(e, CoreExpr::RetParts(parts) if parts.len() == 2))
    );
    // The part bound by the call is what is given back.
    let CoreExpr::LetParts { binds, .. } = calls[0] else {
        unreachable!()
    };
    let behind: Vec<LocalId> = binds.iter().map(|b| b.id).collect();
    assert!(
        rets.iter()
            .any(|e| matches!(e, CoreExpr::RetParts(parts) if *parts == behind))
    );
    // Each fresh local has its type.
    assert!(binds.iter().all(|b| locals.get(b.id) == Some(&b.ty)));
}

/// The function keeps its body, so what reaches it by value or by a tail call, or keeps its tuple
/// whole, costs what it did.
#[test]
fn the_function_keeps_its_own_body() {
    let t = types();
    let f = passes(&t);
    let plan = plan(&t, &[(0, &f), (1, &reader(&t, 0))], &[]);
    assert_eq!(plan.workers().count(), 1);
    let mut body = f.body.clone();
    let mut locals = locals_of(&f);
    plan.calls(
        &t.pool,
        &mut body,
        &mut locals,
        &mut Within::new(),
        In::Own(FuncIdx(0)),
    )
    .unwrap();
    assert_eq!(body.to_string(), f.body.to_string());
}

/// A call of itself that takes the tuple apart, in the function's own body, goes to the worker,
/// which the function's own index does not name.
#[test]
fn its_own_call_that_takes_the_tuple_apart_goes_to_the_worker() {
    let t = types();
    let again = bound(
        bind(4, t.pair),
        call(Callee::Self_, &[0, 1]),
        bound(
            bind(5, t.int),
            part(4, 1),
            bound(bind(6, t.pair), tuple(&[0, 5]), ret(6)),
        ),
    );
    let made = bound(bind(3, t.pair), tuple(&[0, 1]), ret(3));
    let body = bound(bind(2, t.int), Atom::Bool(true), iff(2, made, again));
    let f = func(vec![bind(0, t.cell), bind(1, t.int)], body, t.pair);
    let plan = plan(&t, &[(0, &f)], &[]);
    assert_eq!(
        plan.workers().collect::<Vec<_>>(),
        [(FuncIdx(0), FuncIdx(10))]
    );
    let mut own = f.body.clone();
    let mut locals = locals_of(&f);
    plan.calls(
        &t.pool,
        &mut own,
        &mut locals,
        &mut Within::new(),
        In::Own(FuncIdx(0)),
    )
    .unwrap();
    let text = own.to_string();
    assert!(text.contains("= call fn#10(%0, %1)"), "{text}");
    assert_eq!(builds(&own), 2, "{text}");
    let mut locals = locals_of(&f);
    let worker = plan
        .worker(&t.pool, FuncIdx(0), &f, &mut locals, &mut Within::new())
        .unwrap();
    let text = worker.body.to_string();
    assert!(text.contains("= call self(%0, %1)"), "{text}");
    assert_eq!(builds(&worker.body), 0, "{text}");
}

#[test]
fn a_call_whose_fields_are_read_builds_no_tuple() {
    let t = types();
    let (f, h) = (pull(&t), reader(&t, 0));
    let plan = plan(&t, &[(0, &f), (1, &h)], &[]);
    let mut body = h.body.clone();
    let mut locals = locals_of(&h);
    let built = plan
        .calls(&t.pool, &mut body, &mut locals, &mut Within::new(), In::Top)
        .unwrap();
    assert_eq!(builds(&body), 0, "{body}");
    assert_eq!(
        body.to_string(),
        "let (%5:2, %6:0) = call fn#10(%0, %1)\nret %6\n"
    );
    assert_eq!(built.len(), 1);
}

/// The frames that a call still counts for are counted for the parts too.
#[test]
fn what_a_call_is_within_goes_with_its_parts() {
    let t = types();
    let (f, h) = (pull(&t), reader(&t, 0));
    let plan = plan(&t, &[(0, &f), (1, &h)], &[]);
    let mut body = h.body.clone();
    let mut locals = locals_of(&h);
    let CoreExpr::Let { bind: tuple, .. } = &h.body else {
        panic!("it starts with the call: {}", h.body);
    };
    let of = vec![Level::Func(FuncIdx(7)), Level::Func(FuncIdx(8))];
    let mut is_in = Within::from([(tuple.id, of.clone())]);
    plan.calls(&t.pool, &mut body, &mut locals, &mut is_in, In::Top)
        .unwrap();
    let CoreExpr::LetParts { binds, .. } = &body else {
        panic!("{body}");
    };
    assert!(binds.len() == 2 && binds.iter().all(|b| is_in.get(&b.id) == Some(&of)));
}

/// A caller that keeps the tuple whole would build it again of the parts, so it calls the
/// function, and asks for no worker.
#[test]
fn a_call_that_keeps_the_tuple_whole_calls_the_function() {
    let t = types();
    let f = passes(&t);
    let whole = bound(bind(2, t.pair), call(known(0), &[0, 1]), ret(2));
    let h = func(vec![bind(0, t.cell), bind(1, t.int)], whole, t.pair);
    let kept = bound(
        bind(2, t.pair),
        call(known(0), &[0, 1]),
        bound(bind(3, t.int), part(2, 1), ret(2)),
    );
    let k = func(vec![bind(0, t.cell), bind(1, t.int)], kept, t.pair);
    let none = plan(&t, &[(0, &f), (1, &h), (2, &k)], &[]);
    assert_eq!(none.workers().count(), 0);
    let plan = plan(&t, &[(0, &f), (1, &h), (2, &k), (3, &reader(&t, 0))], &[]);
    assert_eq!(plan.workers().count(), 1);
    for (at, g) in [(1, &h), (2, &k)] {
        let mut body = g.body.clone();
        let mut locals = locals_of(g);
        plan.calls(
            &t.pool,
            &mut body,
            &mut locals,
            &mut Within::new(),
            In::Own(FuncIdx(at)),
        )
        .unwrap();
        assert_eq!(body.to_string(), g.body.to_string());
    }
}

#[test]
fn a_tail_call_from_a_function_with_no_worker_goes_to_the_function() {
    let t = types();
    let f = pull(&t);
    // g(a, n, t) is t, or goes on as f.
    let given = bound(
        bind(3, t.int),
        Atom::Bool(true),
        iff(3, ret(2), tail_call(known(0), &[0, 1])),
    );
    let g = func(
        vec![bind(0, t.cell), bind(1, t.int), bind(2, t.pair)],
        given,
        t.pair,
    );
    let plan = plan(&t, &[(0, &f), (1, &g), (2, &reader(&t, 0))], &[]);
    assert_eq!(
        plan.workers().collect::<Vec<_>>(),
        [(FuncIdx(0), FuncIdx(10))]
    );
    let mut body = g.body.clone();
    let mut locals = locals_of(&g);
    plan.calls(
        &t.pool,
        &mut body,
        &mut locals,
        &mut Within::new(),
        In::Own(FuncIdx(1)),
    )
    .unwrap();
    assert_eq!(body.to_string(), g.body.to_string());
    assert!(body.to_string().contains("tail call fn#0(%0, %1)"));
}

/// A function with no worker that goes on as one with a worker, which calls it back and takes
/// its tuple apart, goes round the loop through the function's own body at every level, as
/// before: none of its levels calls the worker.
#[test]
fn a_loop_through_a_function_with_no_worker_stays_on_the_own_bodies() {
    let t = types();
    // f(a, n, t) is t, or goes on as g.
    let f = bound(
        bind(3, t.int),
        Atom::Bool(true),
        iff(3, ret(2), tail_call(known(1), &[0, 1, 2])),
    );
    let f = func(
        vec![bind(0, t.cell), bind(1, t.int), bind(2, t.pair)],
        f,
        t.pair,
    );
    // g(a, n, t) takes apart what f gives and builds its own.
    let g = bound(
        bind(3, t.pair),
        call(known(0), &[0, 1, 2]),
        bound(
            bind(4, t.int),
            part(3, 1),
            bound(bind(5, t.pair), tuple(&[0, 4]), ret(5)),
        ),
    );
    let g = func(
        vec![bind(0, t.cell), bind(1, t.int), bind(2, t.pair)],
        g,
        t.pair,
    );
    let top = bound(
        bind(3, t.pair),
        call(known(1), &[0, 1, 2]),
        bound(bind(4, t.int), part(3, 1), ret(4)),
    );
    let top = func(
        vec![bind(0, t.cell), bind(1, t.int), bind(2, t.pair)],
        top,
        t.int,
    );
    let plan = plan(&t, &[(0, &f), (1, &g)], &[&top]);
    assert_eq!(
        plan.workers().collect::<Vec<_>>(),
        [(FuncIdx(1), FuncIdx(10))]
    );
    for (at, h) in [(0, &f), (1, &g)] {
        let mut body = h.body.clone();
        let mut locals = locals_of(h);
        plan.calls(
            &t.pool,
            &mut body,
            &mut locals,
            &mut Within::new(),
            In::Own(FuncIdx(at)),
        )
        .unwrap();
        assert_eq!(body.to_string(), h.body.to_string());
    }
    let mut body = top.body.clone();
    let mut locals = locals_of(&top);
    plan.calls(&t.pool, &mut body, &mut locals, &mut Within::new(), In::Top)
        .unwrap();
    assert!(body.to_string().contains("= call fn#10("), "{body}");
}

#[test]
fn a_worker_goes_on_as_the_worker_of_what_it_tail_calls() {
    let t = types();
    let f = pull(&t);
    let g = func(
        vec![bind(0, t.cell), bind(1, t.int)],
        tail_call(known(0), &[0, 1]),
        t.pair,
    );
    let h = reader(&t, 1);
    let plan = plan(&t, &[(0, &f), (1, &g), (2, &h)], &[]);
    let workers: Vec<(FuncIdx, FuncIdx)> = plan.workers().collect();
    assert_eq!(
        workers,
        [(FuncIdx(0), FuncIdx(10)), (FuncIdx(1), FuncIdx(11))]
    );
    let mut locals = locals_of(&g);
    let worker = plan
        .worker(&t.pool, FuncIdx(1), &g, &mut locals, &mut Within::new())
        .unwrap();
    assert_eq!(worker.body.to_string(), "tail call fn#10(%0, %1)\n");
}

#[test]
fn only_a_call_that_takes_the_tuple_apart_asks_for_a_worker() {
    let t = types();
    let made = bound(bind(2, t.pair), tuple(&[0, 1]), ret(2));
    let f = func(vec![bind(0, t.cell), bind(1, t.int)], made, t.pair);
    let g = func(
        vec![bind(0, t.cell), bind(1, t.int)],
        tail_call(known(0), &[0, 1]),
        t.pair,
    );
    assert_eq!(plan(&t, &[(0, &f), (1, &g)], &[]).workers().count(), 0);
    let top = reader(&t, 0);
    let asked = plan(&t, &[(0, &f), (1, &g)], &[&top]);
    assert_eq!(
        asked.workers().collect::<Vec<_>>(),
        [(FuncIdx(0), FuncIdx(10))]
    );
}

#[test]
fn what_returns_a_tuple_it_did_not_build_has_no_worker() {
    let t = types();
    let given = func(vec![bind(0, t.pair)], ret(0), t.pair);
    let h = bound(bind(2, t.pair), call(known(0), &[1]), ret(2));
    let h = func(vec![bind(0, t.cell), bind(1, t.pair)], h, t.pair);
    assert_eq!(plan(&t, &[(0, &given), (1, &h)], &[]).workers().count(), 0);
}

#[test]
fn what_goes_on_as_a_function_value_has_no_worker() {
    let t = types();
    let by_value = func(
        vec![bind(0, t.cell), bind(1, t.int)],
        tail_call(Callee::Local(local(0)), &[1]),
        t.pair,
    );
    let h = reader(&t, 0);
    assert_eq!(
        plan(&t, &[(0, &by_value), (1, &h)], &[]).workers().count(),
        0
    );
}

#[test]
fn what_goes_on_as_a_function_with_no_worker_has_none() {
    let t = types();
    let given = func(vec![bind(0, t.pair)], ret(0), t.pair);
    let g = func(vec![bind(0, t.pair)], tail_call(known(0), &[0]), t.pair);
    let h = bound(bind(2, t.pair), call(known(1), &[1]), ret(2));
    let h = func(vec![bind(0, t.cell), bind(1, t.pair)], h, t.pair);
    assert_eq!(
        plan(&t, &[(0, &given), (1, &g), (2, &h)], &[])
            .workers()
            .count(),
        0
    );
}

#[test]
fn what_reads_the_closure_it_runs_as_has_no_worker() {
    let t = types();
    let captured = Atom::Load(Load::Capture(crate::CaptureIdx(0)));
    let made = bound(
        bind(2, t.cell),
        captured,
        bound(bind(3, t.pair), tuple(&[2, 1]), ret(3)),
    );
    let f = func(vec![bind(0, t.cell), bind(1, t.int)], made, t.pair);
    let h = reader(&t, 0);
    assert_eq!(plan(&t, &[(0, &f), (1, &h)], &[]).workers().count(), 0);
}

#[test]
fn a_tuple_of_more_parts_than_there_is_room_for_has_no_worker() {
    let t = types();
    let params: Vec<CoreBind> = (0..9).map(|i| bind(i, t.int)).collect();
    let all: Vec<u32> = (0..9).collect();
    let made = bound(bind(9, t.nine), tuple(&all), ret(9));
    let f = func(params.clone(), made, t.nine);
    let h = bound(bind(9, t.nine), call(known(0), &all), ret(9));
    let h = func(params, h, t.nine);
    assert_eq!(plan(&t, &[(0, &f), (1, &h)], &[]).workers().count(), 0);
}

#[test]
fn a_caller_that_holds_a_part_as_another_kind_calls_the_function() {
    let t = types();
    let made = bound(bind(2, t.generic), tuple(&[0, 1]), ret(2));
    let f = func(vec![bind(0, t.var), bind(1, t.int)], made, t.generic);
    let apart = |held: RTy, first: RTy| {
        let body = bound(
            bind(2, held),
            call(known(0), &[0, 1]),
            bound(bind(3, t.int), part(2, 1), ret(3)),
        );
        func(vec![bind(0, first), bind(1, t.int)], body, t.int)
    };
    let (floats, cells) = (apart(t.numbers, t.float), apart(t.pair, t.cell));
    assert_eq!(plan(&t, &[(0, &f), (1, &floats)], &[]).workers().count(), 0);
    let plan = plan(&t, &[(0, &f), (1, &floats), (2, &cells)], &[]);
    assert_eq!(
        plan.workers().collect::<Vec<_>>(),
        [(FuncIdx(0), FuncIdx(10))]
    );
    let mut body = floats.body.clone();
    let mut locals = locals_of(&floats);
    plan.calls(
        &t.pool,
        &mut body,
        &mut locals,
        &mut Within::new(),
        In::Own(FuncIdx(1)),
    )
    .unwrap();
    assert_eq!(body.to_string(), floats.body.to_string());
    let mut body = cells.body.clone();
    let mut locals = locals_of(&cells);
    plan.calls(
        &t.pool,
        &mut body,
        &mut locals,
        &mut Within::new(),
        In::Own(FuncIdx(2)),
    )
    .unwrap();
    assert!(body.to_string().contains("= call fn#10(%0, %1)"), "{body}");
    assert_eq!(builds(&body), 0, "{body}");
}

#[test]
fn a_function_with_no_worker_calls_itself() {
    let t = types();
    let f = pull(&t);
    let again = bound(bind(4, t.pair), call(Callee::Self_, &[0, 1, 2]), ret(4));
    let body = bound(bind(3, t.int), Atom::Bool(true), iff(3, ret(2), again));
    let params = vec![bind(0, t.cell), bind(1, t.int), bind(2, t.pair)];
    let g = func(params, body, t.pair);
    let plan = plan(&t, &[(0, &f), (1, &g), (2, &reader(&t, 0))], &[]);
    assert_eq!(plan.workers().count(), 1);
    let mut body = g.body.clone();
    let mut locals = locals_of(&g);
    plan.calls(
        &t.pool,
        &mut body,
        &mut locals,
        &mut Within::new(),
        In::Own(FuncIdx(1)),
    )
    .unwrap();
    assert_eq!(body.to_string(), g.body.to_string());
}

#[test]
fn a_call_by_its_own_name_is_a_call_of_itself() {
    let t = types();
    let behind = bound(bind(4, t.pair), call(known(0), &[0, 1]), ret(4));
    let made = bound(bind(3, t.pair), tuple(&[0, 1]), ret(3));
    let body = bound(bind(2, t.int), Atom::Bool(true), iff(2, made, behind));
    let f = func(vec![bind(0, t.cell), bind(1, t.int)], body, t.pair);
    let plan = plan(&t, &[(0, &f), (1, &reader(&t, 0))], &[]);
    let mut locals = locals_of(&f);
    let worker = plan
        .worker(&t.pool, FuncIdx(0), &f, &mut locals, &mut Within::new())
        .unwrap();
    let text = worker.body.to_string();
    assert!(text.contains("= call fn#10(%0, %1)"), "{text}");
    assert_eq!(builds(&worker.body), 0, "{text}");
}

#[test]
fn a_function_that_already_gives_parts_gets_no_second_worker() {
    let t = types();
    let parts = CoreExpr::RetParts(vec![local(0), local(1)]);
    let mut f = func(vec![bind(0, t.cell), bind(1, t.int)], parts, t.pair);
    f.results = Results::Parts(vec![t.cell, t.int]);
    let plan = plan(&t, &[(0, &f), (1, &reader(&t, 0))], &[]);
    assert_eq!(plan.workers().count(), 0);
}

/// A tuple that the function reads besides returning it is built where it is, so a worker would
/// make a caller that keeps it whole build it again.
#[test]
fn what_reads_the_tuple_it_returns_has_no_worker() {
    let t = types();
    let kept = Atom::Ctor {
        variant: crate::testkit::variant(),
        fields: vec![local(2)],
    };
    let made = bound(
        bind(2, t.pair),
        tuple(&[0, 1]),
        bound(bind(3, t.cell), kept, ret(2)),
    );
    let f = func(vec![bind(0, t.cell), bind(1, t.int)], made, t.pair);
    let h = reader(&t, 0);
    assert_eq!(plan(&t, &[(0, &f), (1, &h)], &[]).workers().count(), 0);
    let again = bound(
        bind(2, t.pair),
        call(Callee::Self_, &[0, 1]),
        bound(bind(3, t.cell), Atom::Local(local(2)), ret(2)),
    );
    let made = bound(bind(5, t.pair), tuple(&[0, 1]), ret(5));
    let body = bound(bind(4, t.int), Atom::Bool(true), iff(4, made, again));
    let g = func(vec![bind(0, t.cell), bind(1, t.int)], body, t.pair);
    assert_eq!(plan(&t, &[(0, &g), (1, &h)], &[]).workers().count(), 0);
    // A read of a part takes the place of the tuple.
    let f = pull(&t);
    assert_eq!(plan(&t, &[(0, &f), (1, &h)], &[]).workers().count(), 1);
}

/// In a worker a call of itself by its own name would give back parts, so one that keeps the tuple
/// whole calls the function by its index.
#[test]
fn a_worker_that_keeps_its_own_tuple_whole_calls_the_function() {
    let t = types();
    let kept = Atom::Ctor {
        variant: crate::testkit::variant(),
        fields: vec![local(4)],
    };
    let again = bound(
        bind(4, t.pair),
        call(Callee::Self_, &[0, 1]),
        bound(
            bind(5, t.cell),
            kept,
            bound(bind(6, t.pair), tuple(&[5, 1]), ret(6)),
        ),
    );
    let made = bound(bind(3, t.pair), tuple(&[0, 1]), ret(3));
    let body = bound(bind(2, t.int), Atom::Bool(true), iff(2, made, again));
    let f = func(vec![bind(0, t.cell), bind(1, t.int)], body, t.pair);
    let plan = plan(&t, &[(0, &f), (1, &reader(&t, 0))], &[]);
    assert_eq!(plan.workers().count(), 1);
    let mut locals = locals_of(&f);
    let worker = plan
        .worker(&t.pool, FuncIdx(0), &f, &mut locals, &mut Within::new())
        .unwrap();
    let text = worker.body.to_string();
    assert!(text.contains("let %4:4 = call fn#0(%0, %1)"), "{text}");
    assert!(!text.contains("self"), "{text}");
    let mut own = f.body.clone();
    let mut locals = locals_of(&f);
    plan.calls(
        &t.pool,
        &mut own,
        &mut locals,
        &mut Within::new(),
        In::Own(FuncIdx(0)),
    )
    .unwrap();
    assert_eq!(own.to_string(), f.body.to_string());
}
