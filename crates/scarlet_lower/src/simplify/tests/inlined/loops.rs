//! Loops over an array that is written out in the function that calls them.

use super::*;
use crate::callgraph::Outline;
use crate::specialise::Shape;
use crate::unroll::{LISTED, LISTED_DEEP, UNROLLED};

/// What takes the first element off `of`, which is %`found`, and leaves the others, %`found + 1`.
fn uncons(of: u32, found: u32, hit: CoreExpr, miss: CoreExpr) -> CoreExpr {
    CoreExpr::Probe {
        op: ProbeOp::ArrayUncons,
        args: locals(&[of]),
        binds: [found, found + 1].map(|l| Some(bind(l, ANY))).to_vec(),
        hit: Box::new(hit),
        miss: Box::new(miss),
    }
}

/// A loop over %0 that gives a foreign function %1 and each element.
fn walk() -> CoreExpr {
    let lets = vec![(5, ANY, call(900, &[1, 3]))];
    let again = tail_call(Callee::Self_, &[4, 5]);
    uncons(0, 3, all(lets, again), ret(1))
}

const WALK: [(u32, RTy); 2] = [(0, ANY), (1, ANY)];

/// The same with a lambda, %2, in the place of the foreign function.
fn fold() -> CoreExpr {
    let lets = vec![(5, ANY, call_value(2, &[1, 3]))];
    let again = tail_call(Callee::Self_, &[4, 5, 2]);
    uncons(0, 3, all(lets, again), ret(1))
}

const FOLD: [(u32, RTy); 3] = [(0, ANY), (1, ANY), (2, FUN)];

/// A lambda that captured one thing.
fn lambda() -> CoreExpr {
    all(
        vec![(2, ANY, capture(0)), (3, ANY, call(900, &[0, 1, 2]))],
        ret(3),
    )
}

const LAMBDA: [(u32, RTy); 2] = [(0, ANY), (1, ANY)];

/// The elements, from %10 on.
fn elements(n: usize) -> Vec<u32> {
    (10..).take(n).collect()
}

fn array(n: usize) -> Atom {
    prim(PrimOp::MakeArray, &elements(n))
}

/// `n` calls in front of `body`.
fn behind(n: u32, body: CoreExpr) -> CoreExpr {
    let lets = (0..n).map(|i| (40 + i, ANY, call(903, &[0])));
    all(lets.collect(), body)
}

/// Function 1 is `host`, which takes %0 and `n` elements, and is called twice. It is not small.
fn hosted(n: usize, host: CoreExpr) -> Program {
    small(n, behind(17, host))
}

/// The same, as large as it is.
fn small(n: usize, host: CoreExpr) -> Program {
    let mut params = vec![(0, ANY)];
    params.extend(elements(n).into_iter().map(|l| (l, ANY)));
    let args = vec![0; n + 1];
    let lets = vec![(1, ANY, call(1, &args)), (2, ANY, call(1, &args))];
    Program::default()
        .with(&[(0, ANY)], all(lets, ret(2)), ANY)
        .with(&params, host, ANY)
}

/// A host that calls function 2 with an array of `n` elements and `args`, behind `lets`, and goes on.
fn calls(n: usize, mut lets: Vec<(u32, RTy, Atom)>, args: &[u32]) -> CoreExpr {
    let args = [&[1], args].concat();
    lets.insert(0, (1, ANY, array(n)));
    lets.push((7, ANY, call(2, &args)));
    lets.push((8, ANY, call(901, &[7])));
    all(lets, ret(8))
}

/// What became of the host that calls `walk` with `n` elements.
fn walked(n: usize) -> Became {
    let program = hosted(n, calls(n, vec![], &[0])).with(&WALK, walk(), ANY);
    program.all().of.remove(&FuncIdx(1)).expect("it is there")
}

impl Became {
    /// How often a turn of a loop was put in it.
    fn turns(&self) -> u32 {
        self.done.rules.times(Rule::Unrolled)
    }
}

/// The body of the loop is there once for each element, in order, and once more to find that there
/// is none. The array is never made.
#[test]
fn a_loop_over_a_written_out_array_is_unrolled() {
    for n in 0..=LISTED {
        let got = walked(n);
        let turns = u32::try_from(n + 1).expect("a few");
        assert_eq!(got.turns(), turns, "{}", got.text());
        assert_eq!(got.done.rules.times(Rule::KnownArray), turns);
        assert_eq!((got.count("MakeArray"), got.count("call fn#2")), (0, 0));
        assert_eq!((got.count("probe"), got.count("join")), (0, 0));
        assert_eq!(got.holds(), [2]);
        // Each turn takes the next element and what the last gave.
        let lines: Vec<String> = got.text().lines().map(str::to_string).collect();
        let turn = |line: &&String| line.contains("call fn#900(");
        let mut acc = "%0".to_string();
        let calls: Vec<&String> = lines.iter().filter(turn).collect();
        assert_eq!(calls.len(), n);
        for (line, elem) in calls.iter().zip(elements(n)) {
            let want = format!("call fn#900({acc}, %{elem})");
            assert!(line.contains(&want), "{line} is not {want}");
            let bound = line.trim().strip_prefix("let ").expect("it binds");
            acc = bound.split(':').next().expect("a local").to_string();
        }
        assert_eq!(got.count(&format!("call fn#901({acc})")), 1);
        // It is as if the loop had a frame of its own.
        let frame = [Level::Func(FuncIdx(2))];
        assert!(got.within.len() >= n && got.within.values().all(|of| *of == frame));
    }
    let got = walked(LISTED + 1);
    assert_eq!((got.turns(), got.count("MakeArray")), (0, 1));
    assert_eq!(got.count("call fn#2("), 1);
}

/// A function that may be called again before it is done takes fewer elements in its frame.
#[test]
fn a_recursion_holds_few_elements() {
    for (n, unrolled) in [(LISTED_DEEP, true), (LISTED_DEEP + 1, false)] {
        let own: Vec<u32> = std::iter::once(0).chain(elements(n)).collect();
        let itself = Atom::Call {
            callee: Callee::Self_,
            args: locals(&own),
        };
        let lets = vec![(9, ANY, itself)];
        let got = hosted(n, calls(n, lets, &[9])).with(&WALK, walk(), ANY);
        let got = got.all().of.remove(&FuncIdx(1)).expect("it is there");
        assert_eq!(got.turns() > 0, unrolled, "{n}");
    }
}

/// One that only calls itself last is in one frame at a time. Two that call each other last may be
/// too, but nothing here says so.
#[test]
fn a_loop_holds_as_many_as_any_function() {
    let again = |callee: Callee, n: usize| {
        let mut lets = vec![(1, ANY, array(n)), (7, ANY, call(2, &[1, 0]))];
        lets.push((8, BOOL, call(901, &[7])));
        let args: Vec<u32> = std::iter::once(7).chain(elements(n)).collect();
        all(lets, iff(8, ret(7), tail_call(callee, &args)))
    };
    let turns = |callee: Callee, n: usize| {
        let program = hosted(n, again(callee, n)).with(&WALK, walk(), ANY);
        let mut params = vec![(0, ANY)];
        params.extend(elements(n).into_iter().map(|l| (l, ANY)));
        let args: Vec<u32> = std::iter::once(0).chain(elements(n)).collect();
        let back = tail_call(Callee::Known(FuncIdx(1)), &args);
        let got = program.with(&params, behind(17, back), ANY).all();
        got.of[&FuncIdx(1)].turns()
    };
    assert_eq!(turns(Callee::Self_, LISTED), 9);
    assert_eq!(turns(Callee::Self_, LISTED + 1), 0);
    let other = Callee::Known(FuncIdx(3));
    assert_eq!((turns(other, LISTED_DEEP), turns(other, LISTED)), (5, 0));
}

/// What is not a call that goes on, of an array that nothing else reads.
#[test]
fn the_array_is_for_the_loop_alone() {
    let host = |host| {
        let program = hosted(2, host).with(&WALK, walk(), ANY);
        program.all().of.remove(&FuncIdx(1)).expect("it is there")
    };
    assert_eq!(host(calls(2, vec![], &[0])).turns(), 3);
    // Something else reads it, or holds it too.
    let read = vec![(9, ANY, call(902, &[1]))];
    assert_eq!(host(calls(2, read, &[0])).turns(), 0);
    assert_eq!(host(calls(2, vec![], &[1])).turns(), 0);
    // It is made in another place.
    let other = vec![(9, ANY, call(902, &[0])), (7, ANY, call(2, &[9, 0]))];
    assert_eq!(host(all(other, ret(7))).turns(), 0);
    // It is called last, so its frame takes the place of this one, and a trace says so.
    let last = tail_call(Callee::Known(FuncIdx(2)), &[1, 0]);
    let got = host(all(vec![(1, ANY, array(2))], last));
    assert_eq!((got.turns(), got.count("tail call fn#2(")), (0, 1));
    // The other parameter is not one that the loop walks.
    let swapped = vec![(9, ANY, call(902, &[0])), (1, ANY, array(2))];
    let swapped = [swapped, vec![(7, ANY, call(2, &[9, 1]))]].concat();
    assert_eq!(host(all(swapped, ret(7))).turns(), 0);
}

/// The elements are held by themselves and the loop has no frame of its own to hold anything, so
/// what is seen to end is left in an array.
#[test]
fn nobody_can_tell_when_anything_ends() {
    let of = |walk: CoreExpr, loud: &[RTy], host: CoreExpr| {
        let mut program = hosted(2, host).with(&WALK, walk, ANY);
        program.loud = loud.to_vec();
        program.all().of.remove(&FuncIdx(1)).expect("it is there")
    };
    let loud = |loud: &[RTy], host| of(walk(), loud, host);
    // What the loop is given.
    let args = |acc: RTy| calls(2, vec![(9, acc, call(902, &[0]))], &[9]);
    let each = || {
        let lets = vec![(5, ANY, call(900, &[1, 3]))];
        let again = tail_call(Callee::Self_, &[4, 1]);
        let miss = all(vec![(6, INT, constant(0))], ret(6));
        uncons(0, 3, all(lets, again), miss)
    };
    let of_each = |loud: &[RTy], host: CoreExpr| {
        let mut program = hosted(2, host).with(&WALK, each(), INT);
        program.loud = loud.to_vec();
        program.all().of.remove(&FuncIdx(1)).expect("it is there")
    };
    assert_eq!(of_each(&[], args(V)).turns(), 3);
    assert_eq!(of_each(&[V], args(V)).turns(), 0);
    assert_eq!(of_each(&[V2], args(V)).turns(), 3);
    // What has the type of what the loop gives is known by that.
    assert_eq!(loud(&[V], args(V)).turns(), 3);
    assert_eq!(loud(&[V, ANY], args(V)).turns(), 0);
    let gives = |ty: RTy| {
        let lets = vec![
            (9, V, call(902, &[0])),
            (1, ANY, array(2)),
            (7, ty, call(2, &[1, 9])),
            (8, ANY, call(901, &[7])),
        ];
        all(lets, ret(8))
    };
    assert_eq!(loud(&[V], gives(S)).turns(), 3);
    assert_eq!(loud(&[V, V2], gives(V2)).turns(), 0);
    // An element.
    let host = |elem: RTy| {
        let lets = vec![
            (9, elem, call(902, &[0])),
            (1, ANY, prim(PrimOp::MakeArray, &[10, 9])),
            (7, ANY, call(2, &[1, 0])),
            (8, ANY, call(901, &[7])),
        ];
        all(lets, ret(8))
    };
    assert_eq!(loud(&[], host(V)).turns(), 3);
    assert_eq!(loud(&[V], host(V)).turns(), 0);
    // A function ends as what it captured does, when that is known.
    let host = |of: u32| {
        let lets = vec![
            (9, V, call(902, &[0])),
            (2, FUN, closure(4, &[of])),
            (3, FUN, closure(4, &[2])),
            (1, ANY, prim(PrimOp::MakeArray, &[10, 3])),
            (7, ANY, call(2, &[1, 0])),
            (8, ANY, call(901, &[7, 9])),
        ];
        all(lets, ret(8))
    };
    let functions = |loud: &[RTy], host: CoreExpr| {
        let mut program = hosted(2, host)
            .with(&WALK, each(), INT)
            .with(&[(0, ANY)], ret(0), ANY)
            .with(&LAMBDA, lambda(), ANY);
        program.loud = loud.to_vec();
        program.all().of.remove(&FuncIdx(1)).expect("it is there")
    };
    assert_eq!(functions(&[FUN], host(0)).turns(), 3);
    assert_eq!(functions(&[FUN, V], host(9)).turns(), 0);
    let unknown = vec![(9, FUN, call(902, &[0]))];
    assert_eq!(functions(&[FUN], calls(2, unknown, &[9])).turns(), 0);
}

/// A lambda that the loop calls on each turn is put there too, and no clone is made. The frame is
/// the one that the clone would have had.
#[test]
fn a_lambda_is_in_each_turn() {
    let lets = vec![(2, FUN, closure(3, &[0]))];
    let got = hosted(3, calls(3, lets, &[0, 2]))
        .with(&FOLD, fold(), ANY)
        .with(&LAMBDA, lambda(), ANY)
        .all();
    assert!(got.clones.is_empty());
    let host = &got.of[&FuncIdx(1)];
    assert_eq!((host.turns(), host.holds()), (4, vec![2, 3]));
    assert_eq!((host.count("closure"), host.count("call fn#900(")), (0, 3));
    let shape = Shape {
        func: FuncIdx(3),
        captures: vec![None],
    };
    let named = |of: &Level<Arc<Key>>| match of {
        Level::Func(_) => false,
        Level::Clone(key) => (key.of, &key.with[..]) == (FuncIdx(2), &[(2, shape.clone())]),
    };
    assert!(host.within.len() >= 3);
    assert!(
        host.within
            .values()
            .all(|of| of.len() == 1 && named(&of[0]))
    );
}

/// Where that clone could not be for six lambdas it would have been for three.
#[test]
fn the_frame_is_that_of_a_clone_that_there_could_be() {
    let depth = |nodes: u32| {
        let inner = (4..4 + nodes).map(|l| (l, ANY, call(902, &[l - 1])));
        let inner: Vec<_> = inner.collect();
        let outer = vec![(2, FUN, capture(0)), (3, ANY, call_value(2, &[0, 1]))];
        let outer = all([outer, inner.clone()].concat(), ret(3 + nodes));
        let inner = [vec![(3, ANY, capture(0))], inner].concat();
        let mut lets = vec![(20, FUN, closure(3, &[0]))];
        lets.extend((1..6).map(|i| (20 + i, FUN, closure(3 + i, &[19 + i]))));
        let mut program = hosted(1, calls(1, lets, &[0, 25]))
            .with(&FOLD, fold(), ANY)
            .with(&LAMBDA, all(inner, ret(3 + nodes)), ANY);
        for _ in 1..6 {
            program = program.with(&LAMBDA, outer.clone(), ANY);
        }
        let got = program.all();
        let host = &got.of[&FuncIdx(1)];
        assert_eq!(host.turns(), 2);
        let mut depths = host.within.values().flatten().map(|of| match of {
            Level::Func(_) => 0,
            Level::Clone(key) => key.with[0].1.depth(),
        });
        let first = depths.next().expect("there is one");
        assert!(depths.all(|depth| depth == first));
        first
    };
    assert_eq!((depth(5), depth(55)), (6, 3));
}

/// One that is too large to be put anywhere is called, and the loop is named as it is.
#[test]
fn a_large_lambda_is_called() {
    let lets = (1..61).map(|i| (3 + i, ANY, call(900, &[2 + i, 0])));
    let mut lets: Vec<_> = lets.collect();
    lets.insert(0, (3, ANY, capture(0)));
    let closed = vec![(2, FUN, closure(3, &[0]))];
    let got = hosted(2, calls(2, closed, &[0, 2]))
        .with(&FOLD, fold(), ANY)
        .with(&LAMBDA, all(lets, ret(63)), ANY)
        .all();
    let host = &got.of[&FuncIdx(1)];
    // Its nodes count though.
    assert_eq!(
        (host.turns(), host.count("call %")),
        (3, 2),
        "{}",
        host.text()
    );
    let frames = host.within.values().flatten();
    assert!(frames.clone().count() > 0);
    assert!(frames.into_iter().all(|of| *of == Level::Func(FuncIdx(2))));
}

/// A clone that was made elsewhere is a loop like any other.
#[test]
fn a_clone_is_unrolled() {
    // 4 hands 2 the lambda, with an array that it has been given.
    let wrap = vec![(2, FUN, closure(3, &[0])), (3, ANY, call(2, &[1, 0, 2]))];
    let wrap = all(wrap, ret(3));
    let lets = vec![
        (1, ANY, array(2)),
        (7, ANY, call(4, &[0, 1])),
        (2, ANY, array(2)),
        (8, ANY, call(4, &[7, 2])),
    ];
    let got = hosted(2, all(lets, ret(8)))
        .with(&FOLD, fold(), ANY)
        .with(&LAMBDA, lambda(), ANY)
        .with(&[(0, ANY), (1, ANY)], wrap, ANY)
        .all();
    assert_eq!(got.clones.len(), 1);
    let host = &got.of[&FuncIdx(1)];
    assert_eq!((host.turns(), host.count("call fn#900(")), (6, 4));
    let clone = *got.clones.keys().next().expect("there is one");
    let frames = host.within.values().flatten();
    assert!(frames.clone().count() > 0);
    assert!(frames.into_iter().all(|of| *of == Level::Func(clone)));
}

/// A loop that stops early does.
#[test]
fn a_loop_may_stop_early() {
    let found = vec![(5, BOOL, call(900, &[3, 1]))];
    let body = iff(5, ret(3), tail_call(Callee::Self_, &[4, 1]));
    let find = uncons(0, 3, all(found, body), ret(1));
    let got = hosted(3, calls(3, vec![], &[0]))
        .with(&WALK, find, ANY)
        .all();
    let host = &got.of[&FuncIdx(1)];
    assert_eq!(
        (host.turns(), host.count("if %")),
        (4, 3),
        "{}",
        host.text()
    );
    assert_eq!((host.count("MakeArray"), host.count("call fn#2")), (0, 0));
}

/// `n` nodes that a loop does for each element, beside its probe and its two ends.
fn heavy(n: u32) -> CoreExpr {
    let mut lets = vec![(5, ANY, call(900, &[1, 3]))];
    lets.extend((1..n).map(|i| (5 + i, ANY, call(900, &[4 + i, 3]))));
    let again = tail_call(Callee::Self_, &[4, 4 + n]);
    uncons(0, 3, all(lets, again), ret(1))
}

/// All that loops put in a function is no more than so many nodes.
#[test]
fn a_function_is_given_so_much_by_loops() {
    // Three elements, and once more.
    let most = UNROLLED / 4 - 3;
    let turns = |nodes: u32, host: CoreExpr| {
        let program = hosted(3, host).with(&WALK, heavy(nodes), ANY);
        let got = program.all().of.remove(&FuncIdx(1)).expect("it is there");
        got.turns()
    };
    assert_eq!(turns(most, calls(3, vec![], &[0])), 4);
    assert_eq!(turns(most + 1, calls(3, vec![], &[0])), 0);
    // Two loops share it.
    let two = |nodes: u32| {
        let lets = vec![(2, ANY, array(3)), (9, ANY, call(2, &[2, 0]))];
        turns(nodes, calls(3, lets, &[9]))
    };
    let half = UNROLLED / 8 - 3;
    assert_eq!((two(half), two(half + 1)), (8, 4));
}

/// The lambda that each turn calls counts.
#[test]
fn a_lambda_counts_for_each_turn() {
    // It is `n` nodes, and a turn of the loop is four.
    let turns = |n: u32| {
        let lets = (1..n - 1).map(|i| (3 + i, ANY, call(900, &[2 + i, 0])));
        let mut lets: Vec<_> = lets.collect();
        lets.insert(0, (3, ANY, capture(0)));
        let closed = vec![(2, FUN, closure(3, &[0]))];
        let got = hosted(4, calls(4, closed, &[0, 2]))
            .with(&FOLD, fold(), ANY)
            .with(&LAMBDA, all(lets, ret(1 + n)), ANY)
            .all();
        got.of[&FuncIdx(1)].turns()
    };
    let most = UNROLLED / 4 - 5;
    assert_eq!((turns(most), turns(most + 1)), (5, 0));
}

/// And so is all that they put in a program.
#[test]
fn a_program_is_given_so_much_by_loops() {
    let each = UNROLLED / 4;
    let hosts = 14;
    let args = vec![0; 4];
    let lets = (0..2 * hosts).map(|i| (1 + i, ANY, call(1 + i % hosts, &args)));
    let mut program = Program::default().with(&[(0, ANY)], all(lets.collect(), ret(1)), ANY);
    let mut params = vec![(0, ANY)];
    params.extend(elements(3).into_iter().map(|l| (l, ANY)));
    for _ in 0..hosts {
        let lets = vec![
            (1, ANY, array(3)),
            (7, ANY, call(1 + hosts, &[1, 0])),
            (8, ANY, call(901, &[7])),
        ];
        program = program.with(&params, behind(17, all(lets, ret(8))), ANY);
    }
    let got = program.with(&WALK, heavy(each - 3), ANY).all();
    let turns = (1..=hosts).map(|f| got.of[&FuncIdx(f)].turns());
    let unrolled = turns.filter(|turns| *turns == 4).count();
    // Each is given 200, and all of them 2,000.
    assert_eq!(unrolled, 10);
}

/// What runs once is not given one, and neither is a toplevel.
#[test]
fn what_runs_once_calls_the_loop() {
    let host = || calls(0, vec![], &[0]);
    let got = Program::default()
        .with(&[(0, ANY)], behind(17, host()), ANY)
        .with(&[(0, ANY)], ret(0), ANY)
        .with(&WALK, walk(), ANY)
        .all();
    assert_eq!(got.of[&FuncIdx(0)].turns(), 0);
    let top = vec![
        (0, ANY, constant(0)),
        (1, ANY, array(0)),
        (7, INT, call(2, &[1, 0])),
        (8, INT, call(901, &[7])),
    ];
    let got = hosted(0, host())
        .with(&WALK, walk(), ANY)
        .top(all(top, ret(8)))
        .all();
    assert_eq!((got.of[&FuncIdx(1)].turns(), got.tops[0].turns()), (1, 0));
    // One that calls itself may run often.
    let lets = vec![(1, ANY, array(0)), (7, ANY, call(2, &[1, 0]))];
    let round = iff(0, ret(7), tail_call(Callee::Self_, &[7]));
    let got = Program::default()
        .with(&[(0, ANY)], all(lets, round), ANY)
        .with(&[(0, ANY)], ret(0), ANY)
        .with(&WALK, walk(), ANY)
        .all();
    assert_eq!(got.of[&FuncIdx(0)].turns(), 1);
}

/// A loop of another module is called, but for one of the standard library's.
#[test]
fn a_loop_of_another_module_is_called() {
    for (module, turns) in [("other", 0), ("scarlet/array", 3)] {
        let program = hosted(2, calls(2, vec![], &[0]));
        let got = program.with(&WALK, walk(), ANY).of(module).all();
        assert_eq!(got.of[&FuncIdx(1)].turns(), turns, "{module}");
    }
}

/// One that is named in one place is gone over before that is.
#[test]
fn a_loop_that_is_called_once_is_unrolled() {
    let got = hosted(2, calls(2, vec![], &[0]))
        .with(&WALK, walk(), ANY)
        .all();
    let at = |f: u32| got.order.iter().position(|(of, _)| *of == f);
    assert!(at(2) < at(1), "{:?}", got.order);
    assert_eq!(got.of[&FuncIdx(2)].count("probe ArrayUncons"), 1);
}

/// A loop in the place of which another is called by each turn, which calls the first, comes to
/// an end.
#[test]
fn loops_that_call_each_other_end() {
    let turn = |other: u32| {
        let lets = vec![
            (6, ANY, prim(PrimOp::MakeArray, &[3, 1])),
            (5, ANY, call(other, &[6, 1])),
        ];
        uncons(0, 3, all(lets, tail_call(Callee::Self_, &[4, 5])), ret(1))
    };
    let program = hosted(3, calls(3, vec![], &[0]))
        .with(&WALK, turn(3), ANY)
        .with(&WALK, turn(2), ANY);
    let got = program.all();
    for f in [1, 2, 3] {
        let of = &got.of[&FuncIdx(f)];
        let nodes = |f: &CoreFn| Outline::of(f).size.nodes;
        let before = nodes(&program.fns[FuncIdx(f).index()].1);
        let more = nodes(&of.core).saturating_sub(before);
        assert!(of.turns() > 3 || f != 1, "{}", of.text());
        assert!(more <= UNROLLED, "{more} more: {}", of.text());
    }
}

/// Two loops of one function have turns of their own, however many elements each has left. Each is
/// unrolled as a whole, or not at all.
#[test]
fn a_loop_in_a_turn_of_another_is_one_of_its_own() {
    // Each turn of a loop of `n` calls lambda 3, which calls the loop with `m` elements and lambda 4.
    let of = |n: usize, m: usize, nodes: u32| {
        let elems = vec![1; m];
        let outer = vec![
            (2, ANY, prim(PrimOp::MakeArray, &elems)),
            (3, FUN, closure(4, &[0])),
            (4, ANY, call(2, &[2, 1, 3])),
            (5, ANY, call(901, &[0, 4])),
        ];
        let mut inner = vec![(2, ANY, capture(0)), (3, ANY, call(902, &[0, 1, 2]))];
        inner.extend((1..nodes).map(|i| (3 + i, ANY, call(902, &[2 + i]))));
        let got = hosted(n, calls(n, vec![(2, FUN, closure(3, &[0]))], &[0, 2]))
            .with(&FOLD, fold(), ANY)
            .with(&LAMBDA, all(outer, ret(5)), ANY)
            .with(&LAMBDA, all(inner, ret(2 + nodes)), ANY)
            .all();
        let host = &got.of[&FuncIdx(1)];
        let outer = host.count("call fn#901(%") - 1;
        (host.turns(), outer, host.count("MakeArray"))
    };
    // The second loop would be too much, whether it has as many elements as are left of the first.
    for m in 2..=8 {
        assert_eq!(of(8, m, 100), (9, 8, 8), "{m}");
    }
    // Both fit, the second in each turn of the first.
    assert_eq!(of(2, 1, 1), (3 + 2 * 2, 2, 0));
    assert_eq!(of(3, 2, 1), (4 + 3 * 3, 3, 0));
    // There is room for the first, and for the second in some of its turns.
    let (turns, outer, arrays) = of(8, 7, 1);
    assert_eq!(
        (turns, outer),
        (9 + 8 * (8 - u32::try_from(arrays).expect("a few")), 8)
    );
    assert!(arrays > 0 && arrays < 8, "{arrays}");
}

/// A small function is put where it is called, and so is the loop then.
#[test]
fn a_small_function_calls_the_loop() {
    // With the array, the calls of the loop and behind it, and its end.
    for (nodes, turns) in [(16, 0), (17, 3)] {
        let host = behind(nodes - 4, calls(2, vec![], &[0]));
        let got = small(2, host).with(&WALK, heavy(3), ANY).all();
        assert_eq!(got.of[&FuncIdx(1)].turns(), turns, "{nodes}");
    }
    // It would be small all the same.
    let got = small(2, calls(2, vec![], &[0])).with(&WALK, heavy(3), ANY);
    assert_eq!(got.all().of[&FuncIdx(1)].turns(), 0);
    // Function 1 is small, and 3 is not.
    let args = [0, 10, 11];
    let caller = vec![(1, ANY, call(1, &args)), (2, ANY, call(1, &args))];
    let got = small(2, calls(2, vec![], &[0]))
        .with(&WALK, heavy(9), ANY)
        .with(&[(0, ANY)], ret(0), ANY);
    let params = [(0, ANY), (10, ANY), (11, ANY)];
    let main = vec![(1, ANY, call(4, &[0; 3])), (2, ANY, call(4, &[0; 3]))];
    let mut got = got.with(&params, behind(17, all(caller, ret(2))), ANY);
    got.fns[0].1.body = all(main, ret(2));
    let got = got.all();
    assert_eq!(got.of[&FuncIdx(1)].turns(), 0);
    assert_eq!(got.of[&FuncIdx(4)].turns(), 6);
}

/// One that is small only with the loop in it counts as large as without.
#[test]
fn a_function_is_as_large_as_it_was() {
    for (nodes, calls_left, turns) in [(16, 0, 0), (17, 2, 1), (18, 2, 1)] {
        let host = behind(nodes - 4, calls(0, vec![], &[0]));
        let got = small(0, host).with(&WALK, walk(), ANY).all();
        assert_eq!(
            got.of[&FuncIdx(0)].count("call fn#1("),
            calls_left,
            "{nodes}"
        );
        assert_eq!(got.of[&FuncIdx(1)].turns(), turns, "{nodes}");
    }
}

/// One that is copied where it is handed a lambda, or is one, still is.
#[test]
fn a_function_that_is_copied_still_is() {
    let turns = |nodes: u32, body: CoreExpr, lets: Vec<(u32, RTy, Atom)>| {
        let host = calls(3, vec![], &[0]);
        let host = behind(nodes - 4, host);
        let mut program = small(3, host).with(&WALK, body, ANY);
        if !lets.is_empty() {
            program.fns[0].1.body = all(lets, ret(2));
        }
        let got = program.all();
        got.of[&FuncIdx(1)].turns()
    };
    // It is made a value, or is handed one.
    let made = || {
        vec![
            (3, FUN, closure(1, &[])),
            (1, ANY, call(900, &[3])),
            (2, ANY, call(1, &[0; 4])),
        ]
    };
    let handed = || {
        vec![
            (3, FUN, closure(2, &[])),
            (1, ANY, call(1, &[0, 0, 0, 3])),
            (2, ANY, call(1, &[0; 4])),
        ]
    };
    for lambda in [made, handed] {
        assert_eq!(turns(20, heavy(7), lambda()), 0);
        assert_eq!(turns(60, heavy(7), lambda()), 0);
        // One that is too large to be copied may be larger.
        assert_eq!(turns(61, heavy(7), lambda()), 4);
    }
    assert_eq!(turns(42, heavy(7), vec![]), 4);
}

/// A lambda that calls something last that is not known here cannot be put where something goes on.
/// The clone of the loop has it.
#[test]
fn a_lambda_that_gives_way_is_in_a_clone() {
    // It calls what it captured last.
    let lambda = || {
        let last = tail_call(Callee::Local(local(2)), &[0, 1]);
        all(vec![(2, FUN, capture(0))], last)
    };
    let last = |f: u32, n: u32| {
        let found = tail_call(Callee::Local(local(2)), &[1, 1]);
        let lets = vec![(5, ANY, call(900, &[1, 3]))];
        let again = tail_call(Callee::Self_, &[4, 5, 2]);
        let program = hosted(2, {
            let mut lets = vec![(2, FUN, closure(f, &[0]))];
            lets.extend(
                (1..n).map(|i| (19 + i, FUN, closure(4, &[if i == 1 { 2 } else { 18 + i }]))),
            );
            let handed = if n > 1 { 18 + n } else { 2 };
            calls(2, lets, &[0, handed])
        });
        let program = program
            .with(&FOLD, uncons(0, 3, all(lets, again), found), ANY)
            .with(&LAMBDA, self::lambda(), ANY)
            .with(&LAMBDA, lambda(), ANY)
            .all();
        (program.of[&FuncIdx(1)].turns(), program.clones.len())
    };
    // What it captured is an argument, or a lambda that calls nothing last.
    assert_eq!(last(4, 1), (0, 1));
    assert_eq!(last(3, 1), (3, 0));
    assert_eq!(last(3, 2), (3, 0));
    assert_eq!(last(4, 2), (0, 1));
}

/// A pattern on an array that is written out is as it was where there is no loop, so that a function
/// is no smaller for it.
#[test]
fn a_pattern_on_a_written_out_array_is_asked() {
    let hit = all(vec![(7, ANY, call(900, &[3, 4]))], ret(7));
    let got = hosted(3, all(vec![(1, ANY, array(3))], uncons(1, 3, hit, ret(0)))).all();
    let got = &got.of[&FuncIdx(1)];
    assert_eq!(
        (got.count("MakeArray"), got.count("probe ArrayUncons")),
        (1, 1)
    );
}

/// A function that holds more than one value of which somebody can tell when it ends is left as it
/// was, because those may end in another order.
#[test]
fn the_order_of_what_ends_stays() {
    let turns = |opens: &[u32], loud: &[RTy]| {
        let mut lets: Vec<_> = opens.iter().map(|l| (*l, V, call(902, &[0]))).collect();
        lets.push((30, V2, prim(PrimOp::MakeArray, opens)));
        lets.push((31, ANY, call(904, &[30])));
        let reads = opens.iter().map(|l| (l + 14, ANY, call(903, &[*l])));
        let reads: Vec<_> = reads.collect();
        let host = all(lets, all(reads, calls(2, vec![], &[0])));
        let mut program = hosted(2, host).with(&WALK, walk(), ANY);
        program.loud = loud.to_vec();
        program.all().of[&FuncIdx(1)].turns()
    };
    assert_eq!((turns(&[20], &[V]), turns(&[20, 21], &[V])), (3, 0));
    assert_eq!(turns(&[20, 21], &[]), 3);
    // What is made of one is another, and what is made of none is none.
    assert_eq!((turns(&[20], &[V, V2]), turns(&[], &[V2])), (0, 3));
}

/// A function that clones are made of calls the loop, because a lambda that a clone has in it may end
/// something.
#[test]
fn what_is_cloned_calls_the_loop() {
    let of = |calls_lambda: bool| {
        let value = match calls_lambda {
            true => call_value(2, &[0, 7]),
            false => call(905, &[0, 7]),
        };
        let lets = vec![
            (1, ANY, array(2)),
            (7, ANY, call(2, &[1, 0])),
            (9, ANY, value),
        ];
        let again = tail_call(Callee::Self_, &[9, 10, 11, 2]);
        let body = behind(17, all(lets, again));
        let host = all(vec![(60, BOOL, call(906, &[0]))], iff(60, ret(0), body));
        let params = [(0, ANY), (10, ANY), (11, ANY), (2, FUN)];
        let lets = vec![
            (1, FUN, closure(3, &[0])),
            (2, ANY, call(1, &[0, 0, 0, 1])),
            (3, ANY, call(901, &[2])),
        ];
        let program = Program::default()
            .with(&[(0, ANY)], all(lets, ret(3)), ANY)
            .with(&params, host, ANY)
            .with(&WALK, walk(), ANY)
            .with(&LAMBDA, lambda(), ANY);
        let got = program.all();
        (got.of[&FuncIdx(1)].turns(), got.clones.len())
    };
    assert_eq!((of(false), of(true)), ((3, 0), (0, 1)));
}
