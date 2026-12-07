//! Functions that call themselves and go on, split into their tests and what comes behind them.

use super::*;

fn itself(of: &[u32]) -> Atom {
    Atom::Call {
        callee: Callee::Self_,
        args: locals(of),
    }
}

/// Give `short` when the Int that it takes is below 0, and else call itself with one less, go on,
/// and do `again`, which has %5 and what that gave in %6.
fn down(short: CoreExpr, again: CoreExpr) -> CoreExpr {
    let lets = vec![
        (2, INT, constant(0)),
        (3, BOOL, prim(PrimOp::IntLt, &[0, 2])),
    ];
    let turn = vec![
        (4, INT, constant(1)),
        (5, INT, prim(PrimOp::IntSub, &[0, 4])),
        (6, ANY, itself(&[5, 1])),
    ];
    all(lets, iff(3, short, all(turn, again)))
}

/// So much in front of `end` that it is put nowhere again.
fn large(end: CoreExpr) -> CoreExpr {
    let of = |i| if i == 200 { 0 } else { i - 1 };
    let sums = (200..320).map(|i| (i, INT, prim(PrimOp::IntMul, &[of(i), 0])));
    all(sums.collect(), end)
}

const TAKES: [(u32, RTy); 2] = [(0, INT), (1, ANY)];

/// A program that calls `body`, which takes these, as function 1.
fn program(takes: &[(u32, RTy)], body: CoreExpr, ret_ty: RTy) -> All {
    let args: Vec<u32> = takes.iter().map(|(l, _)| *l).collect();
    let host = all(vec![(90, ret_ty, call(1, &args))], ret(90));
    Program::default()
        .with(takes, host, ret_ty)
        .with(takes, body, ret_ty)
        .all()
}

fn both(a: u32, b: u32) -> CoreExpr {
    all(vec![(40, ANY, call(900, &[a, b]))], ret(40))
}

/// What is left of it is its test, which is in the place of each call of it in the rest.
#[test]
fn a_recursion_finds_out_that_it_is_over_without_a_call() {
    let got = program(&TAKES, down(ret(1), large(both(6, 1))), ANY);
    assert_eq!(got.rests, BTreeMap::from([(FuncIdx(2), FuncIdx(1))]));
    let head = &got.of[&FuncIdx(1)];
    assert_eq!(head.count("tail call fn#2(%0, %1)"), 1, "{}", head.text());
    assert_eq!((head.count("ret %1"), head.count("IntSub")), (1, 0));
    let rest = &got.of[&FuncIdx(2)];
    let calls = |f: &str| rest.count(&format!("call {f}("));
    assert_eq!((calls("fn#1"), calls("self")), (0, 1), "{}", rest.text());
    assert_eq!(
        (rest.count("IntLt"), rest.rules().as_str()),
        (1, "inlined tests 1")
    );
    assert_eq!(rest.holds(), [1]);
    // Nothing else has the test in it, so what is lent to the function still is.
    assert_eq!(got.of[&FuncIdx(0)].count("call fn#1("), 1);
}

/// A call that is last is one of the rest that is last.
#[test]
fn a_rest_that_goes_round_stays_a_loop() {
    let again = large(tail_call(Callee::Self_, &[5, 6]));
    let got = program(&TAKES, down(ret(1), again), ANY);
    let rest = &got.of[&FuncIdx(2)];
    assert_eq!(rest.count("tail call self(%5, "), 1, "{}", rest.text());
    assert_eq!(rest.rules(), "inlined tests 2");
}

/// The lines of the test that a frame of its own ran, where the rest goes on behind the call, say
/// so. The call that the test makes last gave its frame up.
#[test]
fn the_frame_of_a_test_still_counts() {
    let short = all(vec![(7, ANY, made(s(), &[1, 0]))], ret(7));
    let got = program(&TAKES, down(short, large(both(6, 1))), ANY);
    let rest = &got.of[&FuncIdx(2)];
    let within = |of: &str| {
        let line = rest.text();
        let line = line.lines().find(|l| l.contains(of)).expect(of).to_string();
        let id = line.trim().strip_prefix("let %").expect("it binds");
        let id = id.split(':').next().expect("a number");
        let l = LocalId(id.parse().expect("a number"));
        rest.within.get(&l).cloned().unwrap_or_default()
    };
    assert_eq!(within("= ctor 21.0("), [Level::Func(FuncIdx(1))]);
    assert_eq!(within("= call self("), []);
    assert_eq!(within("= call fn#900("), []);
    // Called last, it is in the frame of the rest.
    let short = all(vec![(7, ANY, made(s(), &[1, 0]))], ret(7));
    let again = large(tail_call(Callee::Self_, &[5, 6]));
    let got = program(&TAKES, down(short, again), ANY);
    let rest = &got.of[&FuncIdx(2)];
    assert_eq!(rest.count("= ctor 21.0("), 2, "{}", rest.text());
    // The constant, the test and the cell of the one that goes on.
    let counted: Vec<_> = rest.within.values().cloned().collect();
    assert_eq!(counted, vec![vec![Level::Func(FuncIdx(1))]; 3]);
}

/// What a switch in the head has found is read there, and a constant is made again.
#[test]
fn a_rest_takes_what_it_reads() {
    let arm = all(
        vec![
            (3, ANY, part(0, 0)),
            (4, V, part(0, 1)),
            (5, ANY, itself(&[4, 1])),
            (6, ANY, call(900, &[3, 5, 2])),
        ],
        ret(6),
    );
    let body = switch(0, vec![(vec![0], arm)], Some(ret(1)));
    let body = all(vec![(2, INT, constant(2))], body);
    let got = program(&[(0, V), (1, ANY)], body, ANY);
    let head = &got.of[&FuncIdx(1)];
    assert_eq!(head.count("Field("), 2, "{}", head.text());
    assert_eq!(
        head.count("tail call fn#2(%1, %3, %4)"),
        1,
        "{}",
        head.text()
    );
    let rest = &got.of[&FuncIdx(2)];
    let params: Vec<u32> = rest.core.params.iter().map(|p| p.id.0).collect();
    assert_eq!(params, [1, 3, 4]);
    assert!(rest.text().contains(" = c2\n"), "{}", rest.text());
    // It reads one further on, where nothing says which constructor it is.
    for (ty, reads) in [(ANY, part(0, 0)), (V, update(0, v(0), &[(0, 1)]))] {
        let late = all(
            vec![
                (4, V, part(0, 1)),
                (5, ANY, itself(&[4, 1])),
                (3, ty, reads),
                (6, ANY, call(900, &[3, 5])),
            ],
            ret(6),
        );
        let body = switch(0, vec![(vec![0], late)], Some(ret(1)));
        assert_eq!(program(&[(0, V), (1, ANY)], body, ANY).rests.len(), 0);
    }
}

/// How many rests there are of a function that does this.
fn rests(takes: &[(u32, RTy)], body: CoreExpr, ret_ty: RTy) -> usize {
    program(takes, body, ret_ty).rests.len()
}

#[test]
fn not_every_function_is_split() {
    let split = |body| rests(&TAKES, body, ANY);
    assert_eq!(split(down(ret(1), both(6, 1))), 1);
    // It is a loop.
    let lets = vec![
        (2, INT, constant(0)),
        (3, BOOL, prim(PrimOp::IntLt, &[0, 2])),
    ];
    let round = tail_call(Callee::Self_, &[0, 1]);
    assert_eq!(split(all(lets.clone(), iff(3, ret(1), round))), 0);
    // It does not start with a test, or goes on with a call of itself on every way.
    let first = vec![(6, ANY, itself(&[0, 1]))];
    assert_eq!(split(all(first.clone(), iff_below(ret(6), ret(1)))), 0);
    let calls = |a: u32| all(vec![(a, ANY, itself(&[0, 1]))], ret(a));
    assert_eq!(split(all(lets.clone(), iff(3, calls(8), calls(9)))), 0);
    // A short way out may call another function last, and no value.
    let other = tail_call(Callee::Known(FuncIdx(900)), &[0]);
    assert_eq!(split(down(other, both(6, 1))), 1);
    let value = tail_call(Callee::Local(local(1)), &[0]);
    assert_eq!(split(down(value, both(6, 1))), 0);
    let global = vec![(7, FUN, Atom::Load(Load::Global(GlobalSlot(3))))];
    let value = all(global, tail_call(Callee::Local(local(7)), &[0]));
    let params = TAKES.map(|(id, ty)| bind(id, ty)).to_vec();
    let f = lowered(func(params, down(value, both(6, 1)), ANY));
    let way = crate::split::split(&pool(), &f, FuncIdx(1), 2);
    assert!(way.expect("it is well made").is_none());
    // So long that it is no short way out any more.
    let long = |n: u32| {
        let sums = (50..50 + n).map(|i| {
            (
                i,
                INT,
                prim(PrimOp::IntMul, &[if i == 50 { 0 } else { i - 1 }, 0]),
            )
        });
        all(sums.collect(), ret(1))
    };
    assert_eq!(
        (
            split(down(long(11), both(6, 1))),
            split(down(long(12), both(6, 1)))
        ),
        (1, 0)
    );
    // It reads the closure that it runs as, or gives a tuple.
    let reads = all(vec![(7, ANY, Atom::Load(Load::SelfClosure))], both(6, 7));
    assert_eq!(split(down(ret(1), reads)), 0);
    let pairs = down(ret(1), all(vec![(8, PAIR, tuple(&[0, 6]))], ret(8)));
    assert_eq!(rests(&[(0, INT), (1, PAIR)], pairs, PAIR), 0);
}

fn iff_below(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    let lets = vec![
        (2, INT, constant(0)),
        (3, BOOL, prim(PrimOp::IntLt, &[0, 2])),
    ];
    all(lets, iff(3, a, b))
}

/// A small rest is in itself once, so two levels of the recursion are one frame, and each of them
/// counts. What it calls there it calls, and what it calls last is a jump.
#[test]
fn a_small_rest_is_in_itself_once() {
    let got = program(&TAKES, down(ret(1), both(6, 1)), ANY);
    let rest = &got.of[&FuncIdx(2)];
    assert_eq!(rest.rules(), "inlined tests 1, inlined itself 1");
    let calls = |f: &str| rest.count(&format!(" call {f}("));
    assert_eq!((calls("self"), calls("fn#1"), calls("fn#900")), (1, 0, 2));
    let mut counts: Vec<usize> = rest.within.values().map(Vec::len).collect();
    counts.sort_unstable();
    counts.dedup();
    assert_eq!(counts, [1, 2], "{}", rest.text());
    let of = |f: &Level<_>| [1, 2].map(|f| Level::Func(FuncIdx(f))).contains(f);
    assert!(rest.within.values().flatten().all(of));
    // One that calls a value last is called, as anywhere.
    let global = vec![(7, FUN, Atom::Load(Load::Global(GlobalSlot(3))))];
    let value = all(global, tail_call(Callee::Local(local(7)), &[0]));
    let got = program(&TAKES, down(ret(1), value), ANY);
    let rest = &got.of[&FuncIdx(2)];
    assert_eq!(
        (rest.rules().as_str(), rest.holds()),
        ("inlined tests 1", vec![1])
    );
    // Called last.
    let got = program(&TAKES, down(ret(1), tail_call(Callee::Self_, &[5, 6])), ANY);
    let rest = &got.of[&FuncIdx(2)];
    assert_eq!(rest.count("tail call "), 1, "{}", rest.text());
    // For each call there may be as much as for one that is as many times as long.
    let sums = |n: u32, calls: u32| {
        let of = |i| if i == 200 { 0 } else { i - 1 };
        let sums = (200..200 + n).map(|i| (i, INT, prim(PrimOp::IntMul, &[of(i), 0])));
        let more = (0..calls).map(|i| (300 + i, ANY, itself(&[5, 6])));
        let got = program(
            &TAKES,
            down(ret(1), all(sums.chain(more).collect(), both(6, 1))),
            ANY,
        );
        got.of[&FuncIdx(2)].rules().contains("itself")
    };
    let most = |calls| (0..200).take_while(|n| sums(*n, calls)).count();
    let (one, two) = (most(0), most(1));
    assert_eq!((one, two), (113, 48));
}

/// A rest that ends as another function of its ring is not put in itself. That call would be no jump
/// there.
#[test]
fn a_rest_that_goes_on_in_its_ring_is_not_in_itself() {
    let host = all(vec![(90, ANY, call(1, &[0, 1]))], ret(90));
    let to = |f: u32| tail_call(Callee::Known(FuncIdx(f)), &[5, 6]);
    let of = |ends: CoreExpr| {
        let got = Program::default()
            .with(&TAKES, host.clone(), ANY)
            .with(&TAKES, down(ret(1), ends), ANY)
            .with(
                &TAKES,
                iff_below(ret(1), tail_call(Callee::Known(FuncIdx(1)), &[0, 1])),
                ANY,
            )
            .with(&TAKES, both(0, 1), ANY)
            .all();
        let rest = got.rests.keys().next().expect("it is split");
        got.of[rest].rules().contains("itself")
    };
    assert!(!of(to(2)) && of(to(3)));
}

/// A test may call another function, and not the one that is split.
#[test]
fn a_test_may_be_a_call() {
    let test = |callee| Atom::Call {
        callee,
        args: locals(&[0]),
    };
    let body = |callee| {
        let turn = vec![(6, ANY, itself(&[0, 1]))];
        let arm = all(turn, large(both(6, 1)));
        all(vec![(3, BOOL, test(callee))], iff(3, ret(1), arm))
    };
    let got = program(&TAKES, body(Callee::Known(FuncIdx(901))), ANY);
    assert_eq!(got.rests.len(), 1);
    let rest = &got.of[&FuncIdx(2)];
    assert_eq!(rest.count("call fn#901("), 1, "{}", rest.text());
    assert_eq!(rests(&TAKES, body(Callee::Self_), ANY), 0);
    assert_eq!(rests(&TAKES, body(Callee::Local(local(1))), ANY), 0);
}

/// A function that calls one of which it is called, and is not last there, has it in it. Its frame
/// still counts.
#[test]
fn a_ring_has_fewer_calls() {
    let goes_on = |f: u32| all(vec![(5, ANY, call(f, &[0, 1]))], both(5, 1));
    let host = all(vec![(90, ANY, call(1, &[0, 1]))], ret(90));
    let ring = |second: CoreExpr| {
        Program::default()
            .with(&TAKES, host.clone(), ANY)
            .with(&TAKES, iff_below(ret(1), goes_on(2)), ANY)
            .with(&TAKES, second, ANY)
            .all()
    };
    let got = ring(iff_below(ret(1), goes_on(1)));
    let first = &got.of[&FuncIdx(1)];
    assert_eq!(first.count("call fn#2("), 0, "{}", first.text());
    assert_eq!(got.of[&FuncIdx(2)].count("call fn#1("), 1);
    assert_eq!(got.of[&FuncIdx(0)].count("call fn#1("), 1);
    let counted = got.of.values().flat_map(|f| f.within.values());
    assert!(counted.flatten().any(|f| *f == Level::Func(FuncIdx(2))));
    // Function 1 calls itself now, and is split. Its rest is in itself once, and calls itself from
    // function 2, in the rest, in function 2.
    let rest = got.rests.keys().next().expect("it is split");
    let rest = &got.of[rest];
    let mut calls = Vec::new();
    crate::nodes::each_ref(&rest.core.body, &mut |e| {
        if let CoreExpr::Let { bind, rhs, .. } = e
            && rhs.to_string().contains("self(")
        {
            calls.push(rest.within.get(&bind.id).cloned());
        }
    });
    assert_eq!(
        calls,
        [Some([2, 3, 2].map(|f| Level::Func(FuncIdx(f))).to_vec())],
        "{}",
        rest.text()
    );
    // One that is called last takes over the frame, and stays a call.
    let last = tail_call(Callee::Known(FuncIdx(2)), &[0, 1]);
    let got = Program::default()
        .with(&TAKES, host.clone(), ANY)
        .with(&TAKES, iff_below(ret(1), last), ANY)
        .with(&TAKES, goes_on(1), ANY)
        .all();
    assert_eq!(got.of[&FuncIdx(1)].count("tail call fn#2("), 1);
    // Two that call themselves stay calls. The head of the one is in the rest of the other.
    let turns = |f: u32| {
        let calls = vec![(60, ANY, call(f, &[5, 6]))];
        down(ret(1), all(calls, large(both(60, 1))))
    };
    let got = Program::default()
        .with(&TAKES, host.clone(), ANY)
        .with(&TAKES, turns(2), ANY)
        .with(&TAKES, turns(1), ANY)
        .all();
    let calls = |f: &str| got.of.values().map(|of| of.count(f)).sum::<usize>();
    assert_eq!(got.rests.len(), 2);
    assert_eq!((calls(" call fn#1("), calls(" call fn#2(")), (1, 1));
    // What is in another ring is called.
    let got = Program::default()
        .with(&TAKES, host.clone(), ANY)
        .with(&TAKES, iff_below(ret(1), goes_on(2)), ANY)
        .with(
            &TAKES,
            all(
                vec![(10, ANY, call(3, &[0, 1])), (11, ANY, call(4, &[0, 1]))],
                all(vec![(5, ANY, call(1, &[0, 1]))], both(10, 11)),
            ),
            ANY,
        )
        .with(&TAKES, iff_below(ret(1), goes_on(4)), ANY)
        .with(&TAKES, iff_below(ret(1), goes_on(3)), ANY)
        .all();
    let second = &got.of[&FuncIdx(2)];
    assert_eq!(second.count(" call fn#4("), 1, "{}", second.text());
    // A long one stays one too.
    let long = (50..90).map(|i| {
        (
            i,
            INT,
            prim(PrimOp::IntMul, &[if i == 50 { 0 } else { i - 1 }, 0]),
        )
    });
    let got = ring(all(long.collect(), goes_on(1)));
    assert_eq!(got.of[&FuncIdx(1)].count("call fn#2("), 1);
}

/// Two arms are each a rest. Where there are more one rest has them all and asks again.
#[test]
fn many_arms_are_one_rest() {
    // The fields of a constructor that has some are read behind the call when they are `late`.
    let arm = |v: u16, late: bool| {
        let i = 10 + 2 * u32::from(v);
        let mut lets = vec![(i, V, itself(&[0])), (i + 1, V, call(900, &[i]))];
        if late && v != 3 {
            lets.push((i + 50, ANY, part(0, 0)));
            lets.push((i + 51, V, call(901, &[i + 50])));
        }
        (vec![v], all(lets, ret(i + 1)))
    };
    let of = |arms: &[u16], late| {
        let arms = arms.iter().map(|v| arm(*v, late)).collect();
        program(&[(0, V)], switch(0, arms, Some(ret(0))), V)
    };
    assert_eq!(of(&[0, 2], false).rests.len(), 2);
    let got = of(&[0, 2, 3], false);
    assert_eq!(got.rests.len(), 1);
    let head = &got.of[&FuncIdx(1)];
    assert_eq!(head.count("tail call fn#2(%0)"), 1, "{}", head.text());
    let rest = &got.of[&FuncIdx(2)];
    assert_eq!(rest.count("no arm"), 1, "{}", rest.text());
    // Two that read one late cannot be rests, and the one that asks again can.
    assert_eq!(of(&[0, 2], true).rests.len(), 0);
    assert_eq!(of(&[0, 2, 3], true).rests.len(), 1);
}

/// A rest takes no more than three values, or than the function does.
#[test]
fn a_rest_takes_few_values() {
    let wide = |n: u32| {
        let lets = (0..n).map(|i| (20 + i, ANY, part(0, u16::try_from(i).unwrap())));
        let args: Vec<u32> = (20..20 + n).collect();
        let lets: Vec<_> = lets
            .chain([(60, V, itself(&[0])), (61, V, call(900, &args))])
            .collect();
        let body = switch_on(
            0,
            Cases::Variant {
                ty: OF_V,
                arms: vec![(vec![0], all(lets, ret(61)))],
            },
            Some(ret(0)),
        );
        rests(&[(0, V)], body, V)
    };
    // Those and the value itself.
    assert_eq!((wide(2), wide(3)), (1, 0));
}

/// What a program can see the end of would end earlier in the place of a call, or in another order.
/// So a function that holds such a value is as it was, whether that is a parameter or not, and none
/// of its ring is in it or has it in it.
#[test]
fn a_function_that_holds_what_is_seen_to_end_is_not_split() {
    let host = || all(vec![(90, ANY, call(1, &[0, 1]))], ret(90));
    let params = [(0, INT), (1, STRING)];
    let seen = |loud: &[RTy]| {
        let short = all(vec![(7, ANY, made(s(), &[0, 1]))], ret(7));
        let body = down(short, both(6, 1));
        let mut program = Program::default()
            .with(&params, host(), ANY)
            .with(&params, body, ANY);
        program.loud = loud.to_vec();
        program.all().rests.len()
    };
    assert_eq!((seen(&[]), seen(&[V])), (1, 1));
    assert_eq!((seen(&[STRING]), seen(&[ANY])), (0, 0));
    // Function 2 is in function 1, when neither holds one.
    let ring = |first: RTy, second: RTy| {
        let goes_on = |f: u32, of: RTy| all(vec![(5, of, call(f, &[0, 1]))], both(5, 1));
        let mut program = Program::default()
            .with(&TAKES, host(), ANY)
            .with(&TAKES, iff_below(ret(1), goes_on(2, first)), ANY)
            .with(&TAKES, iff_below(ret(1), goes_on(1, second)), ANY);
        program.loud = vec![S];
        program.all().of[&FuncIdx(1)].count("call fn#2(")
    };
    assert_eq!(ring(ANY, ANY), 0);
    // It comes to hold one by what is put in it.
    let holds = all(
        vec![(5, S, made(s(), &[1, 0])), (6, ANY, call(900, &[5]))],
        ret(6),
    );
    let second = all(
        vec![(7, ANY, call(3, &[0, 1])), (8, ANY, call(1, &[0, 7]))],
        both(8, 7),
    );
    let mut program = Program::default()
        .with(
            &TAKES,
            all(
                vec![(90, ANY, call(1, &[0, 1])), (91, ANY, call(3, &[0, 90]))],
                ret(91),
            ),
            ANY,
        )
        .with(
            &TAKES,
            iff_below(ret(1), all(vec![(5, ANY, call(2, &[0, 1]))], both(5, 1))),
            ANY,
        )
        .with(&TAKES, iff_below(ret(1), second), ANY)
        .with(&TAKES, holds, ANY);
    let calls = |program: &Program| {
        let all = program.all();
        assert_eq!(all.of[&FuncIdx(2)].holds(), [3]);
        all.of[&FuncIdx(1)].count("call fn#2(")
    };
    assert_eq!(calls(&program), 0);
    program.loud = vec![S];
    assert_eq!(calls(&program), 1);
    assert_eq!((ring(S, ANY), ring(ANY, S)), (1, 1));
}

/// Heads are copied as long as they come to no more than 100 nodes in all the rests. This one has
/// four.
#[test]
fn many_calls_of_a_large_head_stay_calls() {
    let of = |calls: u32| {
        let more = (1..calls).map(|i| (400 + i, ANY, itself(&[5, 1])));
        let body = down(ret(1), all(more.collect(), large(both(6, 1))));
        program(&TAKES, body, ANY).rests.len()
    };
    assert_eq!((of(25), of(26)), (1, 0));
}

/// Where a rest has no room for the head, it would call that and that would call it. So the function
/// is as it was.
#[test]
fn a_function_with_no_room_for_its_head_is_not_split() {
    let of = |deep: u32| {
        let mut turn = all(vec![(6, ANY, itself(&[0, 1]))], both(6, 1));
        for i in (0..deep).rev() {
            let (asked, other) = (100 + 2 * i, 101 + 2 * i);
            let els = all(vec![(other, ANY, call(1000 + i, &[1]))], ret(other));
            let asks = vec![(asked, BOOL, call(900, &[1]))];
            turn = all(asks, iff(asked, turn, els));
        }
        program(&TAKES, iff_below(ret(1), turn), ANY)
    };
    assert_eq!(of(40).rests.len(), 1);
    let got = of(64);
    assert_eq!(got.rests.len(), 0);
    let whole = &got.of[&FuncIdx(1)];
    let calls = |of: &str| whole.count(of);
    assert_eq!((calls("call self("), calls("tail call")), (1, 0));
}

/// An arm that no run comes to stays where it is, and is neither a rest nor a way out.
#[test]
fn an_arm_that_nothing_comes_to_is_no_rest() {
    let arm = |i: u32| {
        let lets = vec![(i, V, itself(&[0])), (i + 1, V, call(900, &[i]))];
        all(lets, ret(i + 1))
    };
    let body = |last: CoreExpr| {
        let never = |v| (vec![v], CoreExpr::NoArm);
        let arms = vec![(vec![0], arm(10)), never(1), never(2), (vec![3], last)];
        let f = lowered(func(vec![bind(0, V)], switch(0, arms, None), V));
        split(&pool(), &f, FuncIdx(1), 2).expect("it is well made")
    };
    let split = body(ret(0)).expect("it is split");
    let head = split.head.core.body.to_string();
    assert_eq!((split.rests.len(), head.matches("no arm").count()), (1, 2));
    assert!(!split.rests[0].core.body.to_string().contains("no arm"));
    // There is no way out, so it is not split.
    assert!(body(arm(20)).is_none());
}

/// An arm that tests further beside those that are one rest has found its constructor, so what is
/// behind its test takes the fields that it reads.
#[test]
fn an_arm_beside_one_rest_knows_its_constructor() {
    let arm = |i: u32| {
        let lets = vec![(i, V, itself(&[0])), (i + 1, V, call(900, &[i]))];
        all(lets, ret(i + 1))
    };
    let turn = vec![
        (30, ANY, part(0, 0)),
        (31, V, itself(&[0])),
        (32, V, call(900, &[30, 31])),
    ];
    let tests = iff(1, ret(0), all(turn, ret(32)));
    let arms = vec![
        (vec![0], arm(10)),
        (vec![1], arm(12)),
        (vec![3], arm(14)),
        (vec![2], tests),
    ];
    let f = lowered(func(
        vec![bind(0, V), bind(1, BOOL)],
        switch(0, arms, None),
        V,
    ));
    let split = split(&pool(), &f, FuncIdx(1), 2).expect("it is well made");
    let split = split.expect("it is split");
    assert_eq!(split.rests.len(), 2);
    let head = split.head.core.body.to_string();
    assert_eq!(head.matches("Field(0)(%0)").count(), 1, "{head}");
    let reads = |f: &Lowered| f.core.body.to_string().contains("Field(");
    assert!(!split.rests.iter().any(reads));
}

/// What a switch found is known in the rest of it, whatever a switch in it that has one rest asks
/// again.
#[test]
fn what_is_found_is_known_behind_one_rest() {
    let arm = |i: u32| {
        let lets = vec![(i, V, itself(&[0])), (i + 1, V, call(900, &[i]))];
        all(lets, ret(i + 1))
    };
    let asks = vec![
        (vec![0], arm(10)),
        (vec![2], arm(12)),
        (vec![3], arm(14)),
        (vec![1], ret(0)),
    ];
    let turn = vec![
        (30, ANY, part(0, 0)),
        (31, V, itself(&[0])),
        (32, V, call(900, &[30, 31])),
    ];
    let other = all(turn, ret(32));
    let body = switch(0, vec![(vec![0, 1], switch(0, asks, None))], Some(other));
    let f = lowered(func(vec![bind(0, V)], body, V));
    let split = split(&pool(), &f, FuncIdx(1), 2).expect("it is well made");
    let head = split.expect("it is split").head.core.body.to_string();
    assert_eq!(head.matches("Field(0)(%0)").count(), 1, "{head}");
}

/// A rest may take more than three values when the function does.
#[test]
fn a_rest_takes_what_its_function_takes() {
    let takes = [(0, INT), (1, ANY), (2, ANY), (3, ANY), (4, ANY)];
    let turn = vec![
        (12, ANY, itself(&[0, 1, 2, 3, 4])),
        (13, ANY, call(900, &[12, 1, 2, 3, 4])),
    ];
    let lets = vec![
        (10, INT, constant(0)),
        (11, BOOL, prim(PrimOp::IntLt, &[0, 10])),
    ];
    let body = all(lets, iff(11, ret(1), all(turn, ret(13))));
    assert_eq!(rests(&takes, body, ANY), 1);
}
