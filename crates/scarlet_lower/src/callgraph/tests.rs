use super::*;
use crate::testkit::{bind, bound, func, iff, join, jump, local, probe, ret, switch, tail_call};
use crate::typed_ir::RTy;
use crate::{ConstId, GlobalSlot, PrimOp};
use scarlet_ir::core_ir::ProbeOp;

const T: RTy = RTy(0);

fn call(callee: Callee, args: &[u32]) -> Atom {
    Atom::Call {
        callee,
        args: args.iter().map(|l| local(*l)).collect(),
    }
}

fn known(f: u32) -> Callee {
    Callee::Known(FuncIdx(f))
}

fn closure(f: u32) -> Atom {
    Atom::Closure {
        func_idx: FuncIdx(f),
        captures: Vec::new(),
    }
}

/// A function of `%0` that does `lines`, which are bound from `%1` on, and then `end`.
fn body(lines: Vec<Atom>, end: CoreExpr) -> Outline {
    let mut lines: Vec<(Atom, u32)> = lines.into_iter().zip(1..).collect();
    lines.reverse();
    let lines = lines.into_iter();
    let body = lines.fold(end, |rest, (rhs, id)| bound(bind(id, T), rhs, rest));
    Outline::of(&func(vec![bind(0, T)], body, T))
}

fn naming(times: u32, halves: u32) -> Naming {
    Naming {
        times,
        halves,
        made: false,
    }
}

#[test]
fn what_gives_a_value_that_is_there_is_no_node() {
    for (rhs, nodes) in [
        (Atom::Local(local(0)), 1),
        (Atom::Const(ConstId(0)), 1),
        (Atom::Nil, 1),
        (Atom::Bool(true), 1),
        (Atom::Load(Load::Global(GlobalSlot(0))), 1),
        (Atom::Load(Load::Capture(CaptureIdx(0))), 2),
        (Atom::Load(Load::SelfClosure), 2),
        (Atom::prim(PrimOp::IntAdd, vec![local(0), local(0)]), 2),
        (call(known(1), &[]), 2),
        (closure(1), 2),
    ] {
        assert_eq!(body(vec![rhs], ret(1)).size.nodes, nodes);
    }
    let size = |e| body(vec![], e).size;
    let both = |nodes, height| Size { nodes, height };
    assert_eq!(size(ret(0)), both(1, 0));
    assert_eq!(size(CoreExpr::NoArm), both(0, 0));
    assert_eq!(size(tail_call(known(1), &[0])), both(1, 0));
    assert_eq!(size(iff(0, ret(0), iff(0, ret(0), ret(0)))), both(5, 2));
    let arms = vec![(vec![0], ret(0)), (vec![2], iff(0, ret(0), ret(0)))];
    assert_eq!(size(switch(0, arms, Some(ret(0)))), both(6, 2));
    // A join is none by itself, and its body nests in it and what it goes on with does not.
    let joined = join(0, vec![], jump(0, &[]), iff(0, ret(0), ret(0)));
    assert_eq!(size(joined), both(4, 1));
    let nested = join(0, vec![], iff(0, jump(0, &[]), ret(0)), ret(0));
    assert_eq!(size(nested), both(4, 2));
}

/// A swap is as large as the two reads and the two writes that it is.
#[test]
fn a_swap_is_as_large_as_what_it_does() {
    let found = |id| Some(bind(id, T));
    let swap = probe(ProbeOp::ArraySwap, &[0, 0, 0], found(1), ret(1), ret(0));
    let second = probe(ProbeOp::ArraySet, &[6, 0, 1], found(7), ret(7), ret(6));
    let first = probe(
        ProbeOp::ArraySet,
        &[0, 0, 2],
        found(5),
        jump(0, &[5]),
        jump(0, &[0]),
    );
    let writes = join(0, vec![bind(6, T)], second, first);
    let reads = probe(ProbeOp::ArrayGet, &[0, 0], found(2), writes, ret(0));
    let whole = probe(ProbeOp::ArrayGet, &[0, 0], found(1), reads, ret(0));
    assert_eq!(body(vec![], swap).size, body(vec![], whole).size);
}

#[test]
fn a_body_names_what_it_calls_and_makes() {
    let got = body(
        vec![
            call(known(7), &[0]),
            closure(8),
            call(Callee::Self_, &[0]),
            call(Callee::Local(local(0)), &[]),
            closure(8),
        ],
        iff(0, tail_call(known(9), &[]), tail_call(known(7), &[])),
    );
    let want = [
        (FuncIdx(7), naming(2, 1)),
        (
            FuncIdx(8),
            Naming {
                made: true,
                ..naming(2, 0)
            },
        ),
        (FuncIdx(9), naming(1, 1)),
    ];
    assert_eq!(got.names, want.into());
    assert!(got.itself);
    assert!(body(vec![], tail_call(Callee::Self_, &[0])).itself);
    assert!(body(vec![Atom::Load(Load::SelfClosure)], ret(1)).itself);
    assert!(!body(vec![closure(1)], ret(1)).itself);
}

/// A branch halves what comes to what is behind it as often as it takes to tell its arms
/// apart, and so does each around it. A join does not.
#[test]
fn a_branch_halves_what_comes_to_a_call() {
    let last = || tail_call(known(7), &[]);
    let halves = |e| body(vec![], e).names[&FuncIdx(7)].halves;
    assert_eq!(halves(last()), 0);
    assert_eq!(halves(iff(0, ret(0), last())), 1);
    assert_eq!(halves(iff(0, iff(0, last(), ret(0)), ret(0))), 2);
    let arms = |n: u16| (0..n).map(|i| (vec![i], ret(0))).collect::<Vec<_>>();
    for (n, want) in [(0, 0), (1, 1), (2, 2), (3, 2), (4, 3), (7, 3), (8, 4)] {
        assert_eq!(halves(switch(0, arms(n), Some(last()))), want, "{n}");
    }
    let arm = vec![(vec![0], ret(0)), (vec![1], iff(0, last(), ret(0)))];
    assert_eq!(halves(switch(0, arm, None)), 2);
    let probe = CoreExpr::Probe {
        op: ProbeOp::ArrayGet,
        args: vec![local(0), local(0)],
        binds: vec![None],
        hit: Box::new(ret(0)),
        miss: Box::new(last()),
    };
    assert_eq!(halves(probe), 1);
    assert_eq!(halves(join(0, vec![], last(), ret(0))), 0);
    assert_eq!(halves(join(0, vec![], jump(0, &[]), last())), 0);
}

#[test]
fn the_values_that_are_called_last_are_found() {
    let last = |l| tail_call(Callee::Local(local(l)), &[0]);
    assert_eq!(body(vec![], last(0)).last, [Last::Param(0, 2)]);
    let capture = Atom::Load(Load::Capture(CaptureIdx(3)));
    let got = body(vec![capture], iff(0, last(1), last(0)));
    let want = [Last::Capture(CaptureIdx(3)), Last::Param(0, 4)];
    assert!(got.last.len() == 2 && want.iter().all(|w| got.last.contains(w)));
    assert_eq!(body(vec![closure(1)], last(1)).last, [Last::Other]);
    // One that is called and goes on is none.
    let goes_on = body(vec![call(Callee::Local(local(0)), &[])], ret(1));
    assert_eq!(goes_on.last, []);
}

/// A function that calls `to`, with its frame there, and last calls `last`.
fn calls(to: &[u32], last: Option<u32>) -> Outline {
    let lines = to.iter().map(|f| call(known(*f), &[0])).collect();
    let end = last.map_or(ret(0), |f| tail_call(known(f), &[0]));
    body(lines, end)
}

fn graph(fns: &[Outline], from: &[u32]) -> CallGraph {
    CallGraph::new(fns, &[calls(from, None)], None)
}

fn order(of: &CallGraph) -> Vec<u32> {
    of.order.iter().map(|f| f.0).collect()
}

#[test]
fn what_is_named_comes_first() {
    // 0 names 1 and 2, both name 3, and nothing names 4.
    let fns = [
        calls(&[1, 2], None),
        calls(&[3], None),
        calls(&[], Some(3)),
        calls(&[], None),
        calls(&[3], None),
    ];
    let g = graph(&fns, &[0]);
    assert_eq!(order(&g), [3, 1, 2, 0]);
    assert!((0..5).all(|i| !g.place(FuncIdx(i)).in_cycle()));
    let only_in = |i| g.place(FuncIdx(i)).only_in.map(|f| f.0);
    assert_eq!(
        [0, 1, 2, 3, 4].map(only_in),
        [None, Some(0), Some(0), None, None]
    );
}

#[test]
fn what_names_a_function_once_is_the_only_one() {
    let fns = [
        calls(&[1, 2, 2], None),
        body(vec![closure(3)], ret(1)),
        calls(&[], None),
        calls(&[], None),
    ];
    let only_in = |g: &CallGraph, i| g.place(FuncIdx(i)).only_in.map(|f| f.0);
    // A toplevel and the program's start name, and what cannot run does not.
    let g = graph(&fns, &[0]);
    assert_eq!(
        [0, 1, 2, 3].map(|i| only_in(&g, i)),
        [None, Some(0), None, Some(1)]
    );
    let g = graph(&fns, &[0, 1]);
    assert_eq!(only_in(&g, 1), None);
    let g = CallGraph::new(&fns, &[], Some(FuncIdx(1)));
    assert_eq!(
        [0, 1, 2, 3].map(|i| only_in(&g, i)),
        [None, None, None, Some(1)]
    );
    assert!(!g.order.contains(&FuncIdx(0)));
}

#[test]
fn a_cycle_is_what_leads_back() {
    // 1, 2 and 3 lead round. 3 names 4, and 5 calls itself. 0 is not in a cycle.
    let mut fns = vec![
        calls(&[1, 5], None),
        calls(&[], Some(2)),
        calls(&[], Some(3)),
        calls(&[4], Some(1)),
        calls(&[], None),
        body(vec![], tail_call(Callee::Self_, &[0])),
    ];
    let g = graph(&fns, &[0]);
    let cycles = |g: &CallGraph| {
        (0..6)
            .filter(|i| g.place(FuncIdx(*i)).in_cycle())
            .collect::<Vec<_>>()
    };
    assert_eq!(cycles(&g), [1, 2, 3, 5]);
    assert_eq!(*order(&g).last().unwrap(), 0);
    let at = |f| order(&g).iter().position(|i| *i == f).unwrap();
    assert!(at(4) < at(3));
    // With a frame that stays there it is one too.
    fns[2] = calls(&[3], None);
    fns[5] = body(vec![call(Callee::Self_, &[])], ret(0));
    assert_eq!(cycles(&graph(&fns, &[0])), [1, 2, 3, 5]);
    // A lambda that calls what it is made in is in a cycle with it.
    fns[2] = body(vec![closure(3)], ret(0));
    assert_eq!(cycles(&graph(&fns, &[0])), [1, 2, 3, 5]);
    // By its name too.
    fns[5] = calls(&[5], None);
    assert_eq!(cycles(&graph(&fns, &[0])), [1, 2, 3, 5]);
}

/// Of functions that call each other some stay calls, and without those the others are in no cycle.
/// Each of these comes behind what it calls.
#[test]
fn a_ring_is_opened_by_those_that_stay() {
    let rings = |fns: &[Outline]| {
        let g = graph(fns, &[0]);
        let of = (0..u32::try_from(fns.len()).unwrap()).map(|i| g.place(FuncIdx(i)).ring);
        let of: Vec<Option<(u32, bool)>> = of.map(|r| r.map(|r| (r.of.0, r.stays))).collect();
        (of, order(&g))
    };
    // 1 and 2 call each other, and 1 is called from outside.
    let two = [calls(&[1], None), calls(&[2], None), calls(&[1], None)];
    let (of, at) = rings(&two);
    assert_eq!(of, [None, Some((1, true)), Some((1, false))]);
    assert_eq!(at, [2, 1, 0]);
    // One that calls itself stays, and that is enough.
    let itself = [calls(&[1], None), calls(&[2], None), calls(&[1, 2], None)];
    let (of, at) = rings(&itself);
    assert_eq!(of, [None, Some((1, false)), Some((1, true))]);
    assert_eq!(at, [1, 2, 0]);
    // 1, 2 and 3 lead round, and 3 and 2 call each other too.
    let three = [
        calls(&[1], None),
        calls(&[2], None),
        calls(&[3], None),
        calls(&[1, 2], None),
    ];
    let (of, _) = rings(&three);
    let stays = |i: usize| of[i].expect("it is in one").1;
    assert!(stays(1) && stays(2) && !stays(3));
    // A lambda that calls what it is made in, or one that is too long.
    let lambda = [
        calls(&[1], None),
        body(vec![closure(2)], ret(1)),
        calls(&[1], None),
    ];
    assert_eq!(rings(&lambda).0, [None; 3]);
    for (n, is) in [(16u32, true), (17, false)] {
        let next = |i| if i == n { 1 } else { i + 1 };
        let all = (1..=n).map(|i| calls(&[next(i)], None));
        let all: Vec<Outline> = std::iter::once(calls(&[1], None)).chain(all).collect();
        assert_eq!(rings(&all).0[1].is_some(), is, "{n}");
    }
    // One alone is in none.
    let alone = [calls(&[1], None), calls(&[1], None)];
    assert_eq!(rings(&alone).0, [None; 2]);
}

/// What names what may be as long as a program, and takes no more stack for it.
#[test]
fn a_long_chain_and_a_large_cycle_take_no_stack() {
    let small = std::thread::Builder::new().stack_size(256 * 1024);
    let run = small.spawn(|| {
        let n = 200_000u32;
        let chain: Vec<Outline> = (0..n)
            .map(|i| calls(if i + 1 < n { &[7] } else { &[] }, None))
            .zip(1u32..)
            .map(|(mut o, next)| {
                o.names = o.names.into_values().map(|v| (FuncIdx(next), v)).collect();
                o
            })
            .collect();
        let g = graph(&chain, &[0]);
        assert_eq!(g.order.first(), Some(&FuncIdx(n - 1)));
        assert!(!g.place(FuncIdx(5)).in_cycle());
        let cycle: Vec<Outline> = chain
            .into_iter()
            .zip(0u32..)
            .map(|(mut o, i)| {
                let next = FuncIdx((i + 1) % n);
                o.names = [(next, naming(1, 0))].into();
                o
            })
            .collect();
        let g = graph(&cycle, &[0]);
        assert!((0..n).all(|i| g.place(FuncIdx(i)).in_cycle()));
    });
    run.expect("a thread").join().expect("it ends");
}

#[test]
fn a_function_that_is_not_there_is_no_place() {
    let g = graph(&[calls(&[9], None)], &[0, 5]);
    assert_eq!(order(&g), [0]);
    assert_eq!(g.place(FuncIdx(9)), Place::default());
}

/// What a function hands to another is one of its parameters, or a closure and what of the
/// parameters that holds. What it reads of its captures has a type.
#[test]
fn what_a_function_hands_on_is_found() {
    let holds = |f: u32, captures: &[u32]| Atom::Closure {
        func_idx: FuncIdx(f),
        captures: captures.iter().map(|l| local(*l)).collect(),
    };
    let lines = vec![
        holds(7, &[0]),
        holds(8, &[]),
        call(known(3), &[1, 4, 0]),
        call(known(4), &[2]),
        call(Callee::Self_, &[1]),
        call(Callee::Local(local(1)), &[0]),
        Atom::Load(Load::Capture(CaptureIdx(2))),
    ];
    let got = body(lines, tail_call(known(5), &[2, 1]));
    let hands = |to: u32, at: usize, closure: Option<u32>, params: &[usize]| Hands {
        to: FuncIdx(to),
        at,
        closure: closure.map(FuncIdx),
        params: params.to_vec(),
    };
    let want = [
        hands(3, 0, Some(7), &[0]),
        hands(3, 2, None, &[0]),
        hands(4, 0, Some(8), &[]),
        hands(5, 0, Some(8), &[]),
        hands(5, 1, Some(7), &[0]),
    ];
    assert_eq!(got.hands, want);
    assert_eq!(got.captures, [(CaptureIdx(2), T)]);
    assert!(!got.calls_param);
    let calls = body(vec![call(Callee::Local(local(0)), &[])], ret(1));
    assert!(calls.calls_param);
    let last = body(vec![], tail_call(Callee::Local(local(0)), &[]));
    assert!(last.calls_param);
}
