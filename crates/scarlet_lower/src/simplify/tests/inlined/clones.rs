//! Copies of functions that call themselves, for the lambdas that they are handed.

use super::*;
use crate::specialise::Shape;

/// A function that calls its first parameter with the second and what that gave, so often as
/// the second says.
fn turning() -> CoreExpr {
    turning_with(tail_call(Callee::Self_, &[0, 4, 5]))
}

/// The same, which then does `again`. It has %4, which is one less, and %5.
fn turning_with(again: CoreExpr) -> CoreExpr {
    let turn = vec![(4, INT, add(1, 3)), (5, ANY, call_both(0, &[2, 1]))];
    let lets = vec![
        (6, INT, constant(0)),
        (7, BOOL, prim(PrimOp::IntLt, &[1, 6])),
        (8, INT, constant(1)),
        (3, INT, prim(PrimOp::IntNeg, &[8])),
    ];
    all(lets, iff(7, ret(2), all(turn, again)))
}

const TAKES: [(u32, RTy); 3] = [(0, FUN), (1, INT), (2, ANY)];

fn call_both(f: u32, of: &[u32]) -> Atom {
    call_value(f, of)
}

/// A lambda that captured one thing and gives what a foreign function makes of that and what
/// it was called with.
fn lambda() -> CoreExpr {
    all(
        vec![(2, ANY, capture(0)), (3, ANY, call(900, &[0, 1, 2]))],
        ret(3),
    )
}

/// One that hands lambda 2, which captured %0, to function 1.
fn host() -> CoreExpr {
    all(
        vec![
            (3, FUN, closure(2, &[0])),
            (4, ANY, call(1, &[3, 1, 2])),
            (5, ANY, call(901, &[4])),
        ],
        ret(5),
    )
}

const HOST: [(u32, RTy); 3] = [(0, ANY), (1, INT), (2, ANY)];
const LAMBDA: [(u32, RTy); 2] = [(0, ANY), (1, INT)];

fn shape(f: u32, captures: Vec<Option<Shape>>) -> Shape {
    Shape {
        func: FuncIdx(f),
        captures,
    }
}

/// The lambdas that a copy has in it, by the parameters that they are in the place of.
type With = Vec<(usize, Shape)>;

/// The module of each copy, what it is of, and what it has in it.
fn copies(all: &All) -> Vec<(String, u32, With)> {
    let each = all.clones.values();
    each.map(|key| (key.module.to_string(), key.of.0, key.with.clone()))
        .collect()
}

#[test]
fn a_function_that_is_handed_a_lambda_is_copied_for_it() {
    let got = Program::default()
        .with(&HOST, host(), ANY)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, lambda(), ANY)
        .all();
    let known = vec![(0, shape(2, vec![None]))];
    assert_eq!(copies(&got), [("main".into(), 1, known)]);
    // It makes no lambda and calls no value. What was captured is in the place of the lambda.
    let first = &got.of[&FuncIdx(0)];
    assert_eq!(first.count("closure"), 0, "{}", first.text());
    assert_eq!(first.count("call fn#3(%0, %1, %2)"), 1);
    assert!(first.done.rules.to_string().contains("called a clone 1"));
    assert!(first.holds().is_empty());
    let copy = &got.of[&FuncIdx(3)];
    assert_eq!(copy.core.params.len(), 3);
    assert_eq!(copy.holds(), [2]);
    let captured = copy.core.params[0].id;
    let turn = format!("call fn#900(%2, %1, {captured})");
    assert_eq!(copy.count(&turn), 1, "{}", copy.text());
    assert_eq!(copy.count(&format!("tail call self({captured}, ")), 1);
    assert_eq!(copy.count("closure"), 0);
    // The function and the lambda are there as they were.
    assert_eq!(got.of[&FuncIdx(1)].count("call %0("), 1);
    assert_eq!(got.of[&FuncIdx(2)].count("capture0"), 1);
}

/// The copies that are made of a function that does `again`, with what it is handed.
fn made_of(takes: &[(u32, RTy)], body: CoreExpr) -> usize {
    let args: Vec<u32> = [3, 1, 2].into_iter().take(takes.len()).collect();
    let host = all(
        vec![(3, FUN, closure(2, &[0])), (4, ANY, call(1, &args))],
        ret(4),
    );
    let got = Program::default()
        .with(&HOST, host, ANY)
        .with(takes, body, ANY)
        .with(&LAMBDA, lambda(), ANY)
        .all();
    assert_eq!(got.tried, got.clones.len());
    got.clones.len()
}

/// A parameter that anything else is done with than to call it, and to pass it on in its
/// place, is not left out.
#[test]
fn only_a_parameter_that_is_called_and_passed_on_is_left_out() {
    let again = |args: &[u32]| tail_call(Callee::Self_, args);
    let made = |body| made_of(&TAKES, body);
    assert_eq!(made(turning()), 1);
    // It calls itself not last, or both.
    let inner = Atom::Call {
        callee: Callee::Self_,
        args: locals(&[0, 4, 5]),
    };
    let deep = all(vec![(9, ANY, inner.clone())], ret(9));
    assert_eq!(made(turning_with(deep)), 1);
    let both = all(vec![(9, ANY, inner)], again(&[0, 4, 9]));
    assert_eq!(made(turning_with(both)), 1);
    // It is given back, put in a value, compared, held by a lambda, handed to another or
    // branched with.
    let uses = |rhs: Atom| turning_with(all(vec![(9, ANY, rhs)], again(&[0, 4, 9])));
    let back = all(vec![(9, ANY, Atom::Local(local(0)))], ret(9));
    assert_eq!(made(turning_with(back)), 0);
    assert_eq!(made(uses(tuple(&[4, 0]))), 0);
    assert_eq!(made(uses(prim(PrimOp::Eq, &[0, 0]))), 0);
    assert_eq!(made(uses(closure(2, &[0]))), 0);
    assert_eq!(made(uses(call(902, &[0]))), 0);
    assert_eq!(made(uses(call_value(0, &[0, 4]))), 0);
    let jumps = join(
        0,
        vec![bind(9, FUN)],
        jump(0, &[0]),
        all(vec![(10, ANY, call(902, &[9]))], again(&[0, 4, 10])),
    );
    assert_eq!(made(turning_with(jumps)), 0);
    assert_eq!(
        made(turning_with(tail_call(Callee::Known(FuncIdx(902)), &[0]))),
        0
    );
    // It is passed on changed, in another place, or in two.
    let changed = all(vec![(9, FUN, closure(2, &[5]))], again(&[9, 4, 5]));
    assert_eq!(made(turning_with(changed)), 0);
    assert_eq!(made(turning_with(again(&[0, 4, 0]))), 0);
    assert_eq!(made(turning_with(again(&[5, 4, 0]))), 0);
    // The function does not call itself, or not the parameter.
    assert_eq!(made(turning_with(ret(5))), 0);
    let quiet = iff(7, ret(2), again(&[0, 1, 2]));
    let quiet = all(vec![(7, BOOL, call(903, &[]))], quiet);
    assert_eq!(made(quiet), 0);
    // It is a value in itself, or reads a closure that it is.
    assert_eq!(made(uses(closure(1, &[]))), 0);
    assert_eq!(made(uses(capture(0))), 0);
    assert_eq!(made(uses(Atom::Load(Load::SelfClosure))), 0);
}

/// Two that are swapped are not left out, and of two that are passed on each is.
#[test]
fn each_parameter_is_looked_at_alone() {
    let body = |args: &[u32]| {
        let turn = vec![
            (4, ANY, call_value(0, &[2, 3])),
            (5, ANY, call_value(1, &[4, 3])),
        ];
        let again = tail_call(Callee::Self_, args);
        all(
            vec![(7, BOOL, call(903, &[]))],
            iff(7, ret(2), all(turn, again)),
        )
    };
    let takes = [(0, FUN), (1, FUN), (2, ANY), (3, INT)];
    let made = |args: &[u32], handed: &[u32]| {
        let lets = vec![
            (3, FUN, closure(2, &[0])),
            (4, FUN, closure(3, &[2])),
            (5, FUN, call(904, &[])),
            (6, ANY, call(1, &[handed, &[2, 1]].concat())),
        ];
        let got = Program::default()
            .with(&HOST, all(lets, ret(6)), ANY)
            .with(&takes, body(args), ANY)
            .with(&LAMBDA, lambda(), ANY)
            .with(&LAMBDA, lambda(), ANY)
            .all();
        let first = got.of[&FuncIdx(0)].count("closure");
        (
            copies(&got).into_iter().map(|of| of.2).collect::<Vec<_>>(),
            first,
        )
    };
    let (f, g) = (shape(2, vec![None]), shape(3, vec![None]));
    let both = vec![(0, f.clone()), (1, g.clone())];
    assert_eq!(made(&[0, 1, 5, 3], &[3, 4]), (vec![both], 0));
    assert_eq!(made(&[1, 0, 5, 3], &[3, 4]), (vec![], 2));
    // One of them is known, or is passed on.
    assert_eq!(made(&[0, 1, 5, 3], &[5, 4]), (vec![vec![(1, g)]], 0));
    let only = vec![(0, f.clone())];
    assert_eq!(made(&[0, 5, 5, 3], &[3, 4]), (vec![only], 1));
    // Both are the same.
    let twice = vec![(0, f.clone()), (1, f)];
    assert_eq!(made(&[0, 1, 5, 3], &[3, 3]), (vec![twice], 0));
}

/// Where a function is handed the same lambda in two places, or two functions are, there is
/// one copy, whatever the lambda captured. Another lambda, or another function, has its own.
#[test]
fn there_is_one_copy_for_a_function_and_a_lambda() {
    let twice = all(
        vec![
            (3, FUN, closure(2, &[0])),
            (4, ANY, call(1, &[3, 1, 2])),
            (5, FUN, closure(2, &[4])),
            (6, ANY, call(1, &[5, 1, 2])),
            (7, FUN, closure(3, &[4])),
            (8, ANY, call(1, &[7, 1, 2])),
            (9, ANY, call(4, &[0, 1, 8])),
        ],
        ret(9),
    );
    let got = Program::default()
        .with(&HOST, twice, ANY)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, lambda(), ANY)
        .with(&LAMBDA, lambda(), ANY)
        .with(&HOST, host(), ANY)
        .all();
    let one = |f| vec![(0, shape(f, vec![None]))];
    let mut made: Vec<_> = copies(&got).into_iter().map(|of| of.2).collect();
    made.sort_by_key(|with| with[0].1.func);
    assert_eq!(made, [one(2), one(3)]);
    let first = &got.of[&FuncIdx(0)];
    assert_eq!(first.count("closure"), 0);
    // The other that hands on 2 is in the first.
    assert!(first.done.rules.to_string().contains("called a clone 4"));
    let of = |with| {
        let found = got.clones.iter().find(|(_, key)| key.with == with);
        first.count(&format!("call {}(", found.expect("there is one").0))
    };
    assert_eq!((of(one(2)), of(one(3))), (3, 1), "{}", first.text());
    assert_eq!(got.tried, 2);
}

/// A copy belongs to the module that asks for it. One of another module's function, or with
/// another module's lambda, is never made, unless that is the standard library's.
#[test]
fn a_module_has_copies_of_its_own() {
    // 0 is main's and 5 the other's. Each hands a lambda of its own to the same function.
    let program = |loops: &str, of_main: &str, of_other: &str| {
        let calls = all(
            vec![
                (3, FUN, closure(2, &[0])),
                (4, ANY, call(1, &[3, 1, 2])),
                (5, ANY, call(4, &[0, 1, 4])),
            ],
            ret(5),
        );
        let other = all(
            vec![(3, FUN, closure(3, &[0])), (4, ANY, call(1, &[3, 1, 2]))],
            ret(4),
        );
        let got = Program::default()
            .with(&HOST, calls, ANY)
            .with(&TAKES, turning(), ANY)
            .of(loops)
            .with(&LAMBDA, lambda(), ANY)
            .of(of_main)
            .with(&LAMBDA, lambda(), ANY)
            .of(of_other)
            .with(&HOST, other, ANY)
            .of("/b")
            .all();
        assert_eq!(got.tried, got.clones.len());
        for became in got.of.values() {
            assert_eq!(became.count("closure") > 0, became.count("call fn#1(") > 0);
        }
        let mut made: Vec<_> = copies(&got)
            .into_iter()
            .map(|(module, _, with)| (module, with[0].1.func.0))
            .collect();
        made.sort();
        made
    };
    let of = |module: &str, f: u32| (module.to_string(), f);
    let std = "scarlet/array";
    assert_eq!(program(std, "main", "/b"), [of("/b", 3), of("main", 2)]);
    assert_eq!(program("main", "main", "/b"), [of("main", 2)]);
    assert_eq!(program("/b", "main", "/b"), [of("/b", 3)]);
    assert_eq!(program("/c", "main", "/b"), []);
    assert_eq!(program(std, "/b", "main"), []);
    assert_eq!(
        program(std, "scarlet/int", "/b"),
        [of("/b", 3), of("main", 2)]
    );
}

/// Two modules that hand a lambda of the standard library to a function of it share no copy.
#[test]
fn two_modules_share_no_copy() {
    let calls = |next: Option<u32>| {
        let mut lets = vec![(3, FUN, closure(2, &[0])), (4, ANY, call(1, &[3, 1, 2]))];
        lets.extend(next.map(|f| (5, ANY, call(f, &[0, 1, 4]))));
        all(lets, ret(4))
    };
    let got = Program::default()
        .with(&HOST, calls(Some(3)), ANY)
        .with(&TAKES, turning(), ANY)
        .of("scarlet/array")
        .with(&LAMBDA, lambda(), ANY)
        .of("scarlet/int")
        .with(&HOST, calls(None), ANY)
        .of("/b")
        .all();
    let mut made: Vec<_> = copies(&got).into_iter().map(|of| of.0).collect();
    made.sort();
    assert_eq!(made, ["/b", "main"]);
    let called = |f: u32, module: &str| {
        let copy = got
            .clones
            .iter()
            .find(|(_, key)| key.module.as_str() == module);
        let text = format!("call {}(", copy.expect("it is there").0);
        assert_eq!(got.of[&FuncIdx(f)].count(&text), 1);
    };
    called(0, "main");
    called(3, "/b");
}

/// So many calls that a function with them in it is not copied.
fn not_small() -> Vec<(u32, RTy, Atom)> {
    let calls = (0..17).map(|i| (40 + i, ANY, call(907, &[0])));
    calls.collect()
}

/// What a lambda captured may be a lambda that is known too, down to the sixth.
#[test]
fn a_lambda_in_a_lambda_is_in_the_copy_too() {
    // Each calls the one that it captured.
    let calls = all(
        vec![
            (2, FUN, capture(0)),
            (3, ANY, call_value(2, &[0, 1])),
            (4, ANY, call(905, &[3])),
        ],
        ret(4),
    );
    let program_of = |deep: u32, loud: &[RTy]| {
        let mut lets = not_small();
        lets.push((10, FUN, closure(2, &[0])));
        lets.extend((1..deep).map(|i| (10 + i, FUN, closure(2 + i, &[9 + i]))));
        lets.push((4, ANY, call(1, &[9 + deep, 1, 2])));
        let mut program = Program::default()
            .with(&HOST, all(lets, ret(4)), ANY)
            .with(&TAKES, turning(), ANY)
            .with(&LAMBDA, lambda(), ANY);
        for _ in 1..deep {
            program = program.with(&LAMBDA, calls.clone(), ANY);
        }
        program.loud = loud.to_vec();
        program.all()
    };
    let program = |deep: u32| program_of(deep, &[]);
    // The lambdas from `first` on, each captured by the next.
    let nested = |first: u32, deep: u32| {
        (1..deep).fold(shape(first, vec![None]), |inner, i| {
            shape(first + i, vec![Some(inner)])
        })
    };
    for deep in 1..=6 {
        let got = program(deep);
        let of = copies(&got).into_iter().next().expect("there is one");
        assert_eq!(of.2, [(0, nested(2, deep))]);
        assert_eq!(got.of[&FuncIdx(0)].count("closure"), 0);
        let copy = got.of.last_key_value().expect("it is there").1;
        assert_eq!((copy.count("closure"), copy.core.params.len()), (0, 3));
    }
    // The seventh is made once and is called as a value.
    let got = program(7);
    let of = copies(&got).into_iter().next().expect("there is one");
    assert_eq!(of.2, [(0, nested(3, 6))]);
    assert_eq!(got.of[&FuncIdx(0)].count("closure fn#2"), 1);
    assert_eq!(got.of[&FuncIdx(0)].count("closure fn#"), 1);
    // The fourth is, where somebody can tell when something ends that they captured or are called
    // with.
    for (deep, known) in [(3, nested(2, 3)), (4, nested(3, 3)), (6, nested(5, 3))] {
        let got = program_of(deep, &[ANY]);
        let of = copies(&got).into_iter().next().expect("there is one");
        assert_eq!(of.2, [(0, known)], "{deep}");
    }
    assert_eq!(copies(&program_of(4, &[V]))[0].2, [(0, nested(2, 4))]);
}

/// Lambdas that are deep in each other are all in a copy only where nobody can tell when anything ends
/// that one of them captured or is called with, and where the caller holds no two such values.
#[test]
fn lambdas_that_are_seen_to_end_something_are_in_no_copy_so_deep() {
    let calls = all(
        vec![
            (2, FUN, capture(0)),
            (3, ANY, call_value(2, &[0, 1])),
            (4, ANY, call(905, &[3])),
        ],
        ret(4),
    );
    // How deep the four lambdas are known that a host with these parameters makes.
    let deep_in = |small: bool, host: [RTy; 3], of: RTy, loud: RTy| {
        let mut lets = if small { vec![] } else { not_small() };
        lets.push((10, of, closure(2, &[0])));
        lets.extend((1..4).map(|i| (10 + i, of, closure(2 + i, &[9 + i]))));
        lets.push((4, INT, call(1, &[13, 1, 2])));
        lets.push((5, INT, call(906, &[0, 1, 2])));
        let params = [(0, host[0]), (1, host[1]), (2, host[2])];
        let mut program = Program::default()
            .with(&params, all(lets, ret(5)), INT)
            .with(&TAKES, turning(), ANY)
            .with(&LAMBDA, lambda(), ANY);
        for _ in 1..4 {
            program = program.with(&LAMBDA, calls.clone(), ANY);
        }
        program.loud = vec![loud];
        let got = program.all();
        let shapes = got.clones.values().flat_map(|key| &key.with);
        shapes.map(|(_, shape)| shape.depth()).max()
    };
    let deep = |host, of, loud| deep_in(false, host, of, loud);
    assert_eq!(deep([S, S, S], FUN, V), Some(4));
    // A function that is copied may come to be where something is seen to end.
    assert_eq!(deep_in(true, [S, S, S], FUN, V), Some(3));
    assert_eq!(deep([V, S, S], FUN, V), Some(3));
    assert_eq!(deep([S, V, S], FUN, V), Some(4));
    assert_eq!(deep([S, V, V], FUN, V), Some(3));
    assert_eq!(deep([S, S, S], TO_VAR, VAR), Some(3));
    assert_eq!(deep([S, S, S], TO_VAR, V), Some(4));
}

/// Where there is no copy for all the lambdas that are deep in each other there is one for three, and
/// where there is none for those there is one for the first.
#[test]
fn a_copy_knows_less_where_it_would_be_too_much() {
    // Six lambdas of so many nodes, which captured so many values and the next lambda.
    let known = |nodes: u32, captured: u32| {
        let held = || (0..captured).map(|i| 20 + i);
        let reads = held().zip(0..).map(|(l, i)| (l, ANY, capture(i)));
        let mut inner: Vec<_> = reads.collect();
        let given: Vec<u32> = std::iter::once(0).chain(held()).collect();
        inner.push((60, ANY, call(900, &given)));
        inner.extend((1..nodes).map(|i| (60 + i, ANY, call(901, &[59 + i]))));
        let mut outer = inner.clone();
        let next = i32::try_from(captured).expect("a few");
        outer.insert(0, (2, FUN, capture(next)));
        outer.insert(1, (3, ANY, call_value(2, &[0, 1])));
        let mut lets = not_small();
        for f in 0..6 {
            let own: Vec<u32> = (0..captured).map(|i| 100 + 10 * f + i).collect();
            lets.extend(own.iter().map(|l| (*l, ANY, call(902, &[0]))));
            let lambda = (f > 0).then_some(9 + f);
            let holds: Vec<u32> = own.into_iter().chain(lambda).collect();
            lets.push((10 + f, FUN, closure(2 + f, &holds)));
        }
        lets.push((4, ANY, call(1, &[15, 1, 2])));
        let mut program = Program::default()
            .with(&HOST, all(lets, ret(4)), ANY)
            .with(&TAKES, turning(), ANY)
            .with(&LAMBDA, all(inner, ret(59 + nodes)), ANY);
        for _ in 1..6 {
            program = program.with(&LAMBDA, all(outer.clone(), ret(59 + nodes)), ANY);
        }
        let got = program.all();
        let mut shapes = got.clones.values().flat_map(|key| &key.with);
        let shape = shapes.next().map(|(_, shape)| (shape.func, shape.depth()));
        assert!(shapes.next().is_none());
        assert_eq!(got.of[&FuncIdx(0)].count("call fn#1("), 0);
        shape
    };
    let first = FuncIdx(7);
    assert_eq!(known(5, 1), Some((first, 6)));
    // Six have too many nodes to start with.
    assert_eq!(known(50, 1), Some((first, 3)));
    // What six captured is too much to hold, and then what three did.
    assert_eq!(known(5, 3), Some((first, 3)));
    assert_eq!(known(5, 5), Some((first, 1)));
}

/// However many lambdas have captured each other, a copy is for so many of them.
#[test]
fn a_copy_is_for_so_many_lambdas() {
    // Each captured the one before three times, and calls each of those.
    let thrice = all(
        vec![
            (2, FUN, capture(0)),
            (3, FUN, capture(1)),
            (4, FUN, capture(2)),
            (5, ANY, call_value(2, &[0, 1])),
            (6, ANY, call_value(3, &[5, 1])),
            (7, ANY, call_value(4, &[6, 1])),
        ],
        ret(7),
    );
    let host = |deep: u32| {
        let mut lets = vec![(10, FUN, closure(2, &[0]))];
        lets.extend((1..deep).map(|i| (10 + i, FUN, closure(2 + i, &[9 + i, 9 + i, 9 + i]))));
        lets.push((4, ANY, call(1, &[9 + deep, 1, 2])));
        all(lets, ret(4))
    };
    let wide = |deep: u32| {
        let mut program = Program::default()
            .with(&HOST, host(deep), ANY)
            .with(&TAKES, turning(), ANY)
            .with(&LAMBDA, lambda(), ANY);
        for _ in 1..deep {
            program = program.with(&LAMBDA, thrice.clone(), ANY);
        }
        let got = program.all();
        let all = got.clones.values().flat_map(|key| &key.with);
        all.map(|(_, shape)| shape.funcs().len()).max()
    };
    // One, and three for each of that one.
    assert_eq!((wide(1), wide(2), wide(3)), (Some(1), Some(4), Some(13)));
    let many = wide(6).expect("there is a copy");
    assert!(many <= 64, "{many}");
}

/// Where a copy is handed the lambda that was not known when it was made, there is another
/// copy of the function itself, for both. That is done once.
#[test]
fn a_copy_is_handed_a_lambda_once() {
    // 1 hands 2 a lambda, 4, that calls what 1 was handed. 5 to 7 are lambdas that each hand
    // on what they captured, and 8 is the last.
    let wrap = |to: u32, lambda: u32| {
        all(
            vec![
                (3, FUN, closure(lambda, &[0])),
                (4, ANY, call(to, &[3, 1, 2])),
                (5, ANY, call(906, &[4])),
                (6, ANY, call(906, &[5])),
                // It is too large to be put anywhere as it is small.
                (7, ANY, call(906, &[6])),
            ],
            all(
                (8..26).map(|i| (i, ANY, call(906, &[i - 1]))).collect(),
                ret(25),
            ),
        )
    };
    let calls = all(
        vec![
            (2, FUN, capture(0)),
            (3, ANY, call_value(2, &[0, 1])),
            (4, ANY, call(905, &[3])),
        ],
        ret(4),
    );
    let host = all(
        vec![
            (3, FUN, closure(5, &[0])),
            (4, ANY, call(1, &[3, 1, 2])),
            (6, ANY, call(1, &[3, 1, 4])),
        ],
        ret(6),
    );
    let got = Program::default()
        .with(&HOST, host, ANY)
        .with(&TAKES, wrap(2, 4), ANY)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, ret(0), ANY)
        .with(&LAMBDA, calls, ANY)
        .with(&LAMBDA, lambda(), ANY)
        .all();
    let made: Vec<_> = copies(&got).into_iter().map(|of| (of.1, of.2)).collect();
    let alone = vec![(0, shape(4, vec![None]))];
    let both = vec![(0, shape(4, vec![Some(shape(5, vec![None]))]))];
    assert_eq!(made, [(2, alone), (2, both)]);
    assert_eq!(got.of[&FuncIdx(0)].count("closure"), 0);
    assert_eq!(got.of[&FuncIdx(0)].count("call fn#7(%0"), 2);
    // The first is still there for what is handed to 1 and is not known.
    assert_eq!(got.of[&FuncIdx(1)].count("call fn#6(%0"), 1);
}

/// What is in a cycle, is large, or would stop is no lambda that a copy is made for.
#[test]
fn some_lambdas_are_in_no_copy() {
    let made = |body: CoreExpr| {
        let got = Program::default()
            .with(&HOST, host(), ANY)
            .with(&TAKES, turning(), ANY)
            .with(&LAMBDA, body, ANY)
            .all();
        assert_eq!(got.of[&FuncIdx(0)].count("closure"), 1 - got.clones.len());
        // None is made to be thrown away.
        assert_eq!(got.tried, got.clones.len());
        got.clones.len()
    };
    let nodes = |n: u32| {
        let mut lets = vec![(2, ANY, capture(0))];
        lets.extend((3..n + 1).map(|i| (i, ANY, call(900, &[i - 1]))));
        all(lets, ret(n))
    };
    assert_eq!((made(nodes(60)), made(nodes(61))), (1, 0));
    let cycle = all(
        vec![(2, ANY, capture(0)), (3, ANY, call(0, &[2, 1, 0]))],
        ret(3),
    );
    assert_eq!(made(cycle), 0);
    let itself = all(
        vec![
            (2, FUN, Atom::Load(Load::SelfClosure)),
            (3, ANY, call(900, &[2])),
        ],
        ret(3),
    );
    assert_eq!(made(itself), 0);
    let stops = Atom::Intrinsic {
        intrinsic: Intrinsic::InternalLiveSubjects,
        args: Vec::new(),
    };
    let stops = vec![
        (3, ANY, capture(0)),
        (2, ANY, stops),
        (4, ANY, call(900, &[3])),
    ];
    assert_eq!(made(all(stops, ret(2))), 0);
    // It gives way to what it calls last, and the copy would go on.
    let last = all(
        vec![(2, FUN, capture(0))],
        tail_call(Callee::Local(local(2)), &[0, 1]),
    );
    assert_eq!(made(last.clone()), 0);
    let first = all(
        vec![(2, ANY, capture(0))],
        tail_call(Callee::Local(local(0)), &[2, 1]),
    );
    assert_eq!(made(first), 0);
    // It is where the function calls it last.
    let calls_last = all(
        vec![(6, BOOL, call(903, &[]))],
        iff(
            6,
            tail_call(Callee::Local(local(0)), &[2, 1]),
            tail_call(Callee::Self_, &[0, 1, 2]),
        ),
    );
    let got = Program::default()
        .with(&HOST, host(), ANY)
        .with(&TAKES, calls_last, ANY)
        .with(&LAMBDA, last, ANY)
        .all();
    assert_eq!(got.clones.len(), 1);
    let copy = &got.of[&FuncIdx(3)];
    assert_eq!(copy.count("closure"), 0, "{}", copy.text());
    assert_eq!(
        copy.count(&format!("tail call {}(", copy.core.params[0].id)),
        1
    );
}

/// A copy that would make its lambda on every turn is thrown away, and so is all else that
/// was asked for with it. There is one for the lambda alone then.
#[test]
fn a_copy_that_would_make_its_lambda_is_thrown_away() {
    // The lambda gives away the one that it captured.
    let gives = all(
        vec![(2, FUN, capture(0)), (3, ANY, call(900, &[2, 1]))],
        ret(3),
    );
    let host = all(
        vec![
            (3, FUN, closure(3, &[0])),
            (4, FUN, closure(2, &[3])),
            (5, ANY, call(1, &[4, 1, 2])),
            (6, FUN, closure(4, &[0])),
            (7, ANY, call(1, &[6, 1, 5])),
        ],
        ret(7),
    );
    let got = Program::default()
        .with(&HOST, host, ANY)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, gives, ANY)
        .with(&LAMBDA, lambda(), ANY)
        .with(&LAMBDA, lambda(), ANY)
        .all();
    let made: Vec<_> = copies(&got).into_iter().map(|of| of.2).collect();
    let alone = |f| vec![(0, shape(f, vec![None]))];
    assert_eq!(made, [alone(2), alone(4)]);
    // Two, and those two again.
    assert_eq!(got.tried, 4);
    let first = &got.of[&FuncIdx(0)];
    assert_eq!(first.count("closure"), 1, "{}", first.text());
    assert_eq!(first.count("closure fn#3(%0)"), 1);
    assert_eq!(
        (first.count("call fn#5("), first.count("call fn#6(")),
        (1, 1)
    );
}

/// A copy may hold no more than twice what the function did, or than 16 values where that
/// calls itself last. One that would is thrown away.
#[test]
fn a_copy_holds_little_more() {
    let wide = |n: u32| {
        let mut lets = vec![(2, ANY, capture(0))];
        lets.extend((3..3 + n).map(|i| (i, ANY, call(900, &[]))));
        let held: Vec<u32> = (2..3 + n).collect();
        lets.push((90, ANY, call(907, &held)));
        all(lets, ret(90))
    };
    let made = |again: CoreExpr, n: u32| {
        let got = Program::default()
            .with(&HOST, host(), ANY)
            .with(&TAKES, turning_with(again), ANY)
            .with(&LAMBDA, wide(n), ANY)
            .all();
        assert_eq!(got.tried, 1);
        assert_eq!(got.of[&FuncIdx(0)].count("closure"), 1 - got.clones.len());
        got.clones.len()
    };
    let last = || tail_call(Callee::Self_, &[0, 4, 5]);
    let deep = || {
        let inner = Atom::Call {
            callee: Callee::Self_,
            args: locals(&[0, 4, 5]),
        };
        all(vec![(9, ANY, inner)], ret(9))
    };
    assert_eq!((made(last(), 8), made(last(), 14)), (1, 0));
    assert_eq!((made(deep(), 4), made(deep(), 9)), (1, 0));
}

/// A copy of a function that goes on behind a call of itself passes itself what it takes. It
/// takes no more than it leaves out, or than the calls of the lambda are worth on the worst
/// way through the function.
#[test]
fn a_copy_of_a_deep_function_takes_little() {
    let made = |body: &CoreExpr, captures: u32| {
        let handed = vec![0; usize::try_from(captures).unwrap()];
        let host = all(
            vec![(3, FUN, closure(2, &handed)), (4, ANY, call(1, &[3, 1, 2]))],
            ret(4),
        );
        let reads = (0..captures).map(|i| (10 + i, ANY, capture(i32::try_from(i).unwrap())));
        let mut lets: Vec<_> = reads.collect();
        lets.push((40, ANY, call(900, &(10..10 + captures).collect::<Vec<_>>())));
        let got = Program::default()
            .with(&HOST, host, ANY)
            .with(&TAKES, body.clone(), ANY)
            .with(&LAMBDA, all(lets, ret(40)), ANY)
            .all();
        assert_eq!(got.tried, got.clones.len());
        got.clones.len() == 1
    };
    let again = |with: u32| Atom::Call {
        callee: Callee::Self_,
        args: locals(&[0, 4, with]),
    };
    // It calls the lambda on each turn and itself last, once, or twice.
    let last = turning();
    let once = turning_with(all(vec![(9, ANY, again(5))], ret(9)));
    let twice = turning_with(all(vec![(9, ANY, again(5)), (11, ANY, again(9))], ret(11)));
    // It calls itself twice, the second time last.
    let first = turning_with(all(
        vec![(9, ANY, again(5))],
        tail_call(Callee::Self_, &[0, 4, 9]),
    ));
    // It calls the lambda where it does not call itself.
    let turn = vec![(4, INT, add(1, 1)), (9, ANY, again(2))];
    let rare = all(
        vec![(7, BOOL, call(903, &[]))],
        iff(
            7,
            tail_call(Callee::Local(local(0)), &[2, 1]),
            all(turn, ret(9)),
        ),
    );
    for (body, most) in [
        (&last, 12),
        (&once, 3),
        (&twice, 2),
        (&first, 3),
        (&rare, 1),
    ] {
        for captures in 0..=12 {
            assert_eq!(made(body, captures), captures <= most, "{body} {captures}");
        }
    }
}

/// Lambdas that are in no copy are asked for again and again only so often, and cost another
/// none.
#[test]
fn what_was_as_it_should_be_is_made_for_all_that_is_thrown_away() {
    // A copy starts with a little less than 300 nodes, so they are not all asked for at once.
    let large = turning_with(all(
        (30..250).map(|i| (i, ANY, call(900, &[]))).collect(),
        tail_call(Callee::Self_, &[0, 4, 5]),
    ));
    let wide = {
        let mut lets = vec![(2, ANY, capture(0))];
        lets.extend((3..40).map(|i| (i, ANY, call(900, &[]))));
        let held: Vec<u32> = (2..40).collect();
        lets.push((90, ANY, call(907, &held)));
        all(lets, ret(90))
    };
    // 0 hands 2 to 1, and so many that are too wide. `more` is behind that.
    let program = |bad: u32, more: Vec<(u32, RTy, Atom)>| {
        let lets = (0..=bad).flat_map(|i| {
            let of = 10 + 2 * i;
            [
                (of, FUN, closure(2 + i, &[0])),
                (of + 1, ANY, call(1, &[of, 1, 2])),
            ]
        });
        let lets = lets.chain(more).collect();
        let mut program = Program::default()
            .with(&HOST, all(lets, ret(11)), ANY)
            .with(&TAKES, large.clone(), ANY)
            .with(&LAMBDA, lambda(), ANY);
        for _ in 0..bad {
            program = program.with(&LAMBDA, wide.clone(), ANY);
        }
        program
    };
    let good = [vec![(0, shape(2, vec![None]))]];
    let made = |got: &All| copies(got).into_iter().map(|of| of.2).collect::<Vec<_>>();
    // Of 40 there are 18 in three rounds and of 200 there are 93, with the good one in each
    // round, and in the last, where no other may be.
    for (bad, tried) in [
        (0, 1),
        (5, 5 + 2),
        (12, 12 + 3),
        (40, 18 + 4),
        (200, 93 + 4),
    ] {
        let got = program(bad, vec![]).all();
        assert_eq!(made(&got), good, "{bad}");
        let first = &got.of[&FuncIdx(0)];
        assert_eq!(first.count("closure"), usize::try_from(bad).unwrap());
        assert_eq!(got.tried, tried, "{bad}");
    }
    // In the third round there is one that is as it should be as long as another is, which
    // it asks for. It is not in the fourth, and the good one is there in the fifth.
    let hands = all(
        vec![(2, FUN, capture(0)), (3, ANY, call(16, &[2, 1, 0]))],
        ret(3),
    );
    let more = vec![
        (900, FUN, closure(15, &[0])),
        (901, FUN, closure(17, &[900])),
        (902, ANY, call(1, &[901, 1, 11])),
    ];
    let got = program(12, more)
        .with(&LAMBDA, wide.clone(), ANY)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, hands, ANY)
        .all();
    assert_eq!(made(&got), good);
    assert_eq!(got.tried, 7 + 7 + 3 + 2 + 1);
}

/// A copy starts with no more than so many nodes, and all of them have no more than the
/// program or than 2,000.
#[test]
fn copies_are_not_large() {
    // The function has `n` nodes more.
    let large = |n: u32| {
        let lets = (30..30 + n).map(|i| (i, ANY, call(900, &[]))).collect();
        turning_with(all(lets, tail_call(Callee::Self_, &[0, 4, 5])))
    };
    let made = |n| made_of(&TAKES, large(n));
    assert_eq!((made(200), made(300)), (1, 0));
    // A function that has many lines that do nothing.
    let long = |n: u32| {
        let lets = (30..30 + n).map(|i| (i, ANY, call(900, &[]))).collect();
        let consts = (200..1200).map(|i| (i, INT, constant(0))).collect();
        let last = tail_call(Callee::Self_, &[0, 4, 5]);
        turning_with(all(consts, all(lets, last)))
    };
    assert_eq!(made_of(&TAKES, long(0)), 1, "they are left out");
    // 40 lambdas, each handed to a function of 80 nodes.
    let lets = (0..40).flat_map(|i| {
        let of = 3 + 2 * i;
        [
            (of, FUN, closure(2 + i, &[0])),
            (of + 1, ANY, call(1, &[of, 1, 2])),
        ]
    });
    let mut program = Program::default()
        .with(&HOST, all(lets.collect(), ret(4)), ANY)
        .with(&TAKES, large(75), ANY);
    for _ in 0..40 {
        program = program.with(&LAMBDA, lambda(), ANY);
    }
    let got = program.all();
    let copied: usize = got.clones.len();
    assert!((20..30).contains(&copied), "{copied}");
    let first = &got.of[&FuncIdx(0)];
    assert_eq!(first.count("closure"), 40 - copied);
}

/// There are no more parameters than a function may have.
#[test]
fn a_copy_takes_no_more_than_a_function_may() {
    let made = |params: u32| {
        let many = 100..100 + params;
        let mut takes = TAKES.to_vec();
        takes.extend(many.clone().map(|i| (i, INT)));
        let mut again = vec![0, 4, 5];
        again.extend(many);
        let mut args = vec![3, 1, 2];
        args.extend((0..params).map(|_| 1));
        let host = all(
            vec![(3, FUN, closure(2, &[0; 10])), (4, ANY, call(1, &args))],
            ret(4),
        );
        let reads = (0..10).map(|i| (10 + i, ANY, capture(i32::try_from(i).unwrap())));
        let mut lets: Vec<_> = reads.collect();
        lets.push((40, ANY, call(900, &[0])));
        let got = Program::default()
            .with(&HOST, host, ANY)
            .with(&takes, turning_with(tail_call(Callee::Self_, &again)), ANY)
            .with(&LAMBDA, all(lets, ret(40)), ANY)
            .all();
        got.tried
    };
    // 12 and these.
    assert_eq!((made(238), made(239)), (1, 0));
    // What nothing says the type of is not taken.
    let host = all(
        vec![(3, FUN, closure(2, &[0, 2])), (4, ANY, call(1, &[3, 1, 2]))],
        ret(4),
    );
    let got = Program::default()
        .with(&HOST, host, ANY)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, lambda(), ANY)
        .all();
    assert_eq!(got.tried, 0);
}

/// A toplevel calls a copy, and nothing is put in it.
#[test]
fn a_toplevel_calls_a_copy() {
    let top = all(
        vec![
            (0, ANY, call(908, &[])),
            (1, INT, constant(2)),
            (3, FUN, closure(2, &[0])),
            (4, ANY, call(1, &[3, 1, 0])),
            (5, INT, call(3, &[1])),
            (6, ANY, call_value(3, &[4, 5])),
        ],
        ret(5),
    );
    let got = Program::default()
        .with(&[(0, INT)], ret(0), INT)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, lambda(), ANY)
        .with(&[(0, INT)], adds(1), INT)
        .top(top)
        .all();
    let known = vec![(0, shape(2, vec![None]))];
    assert_eq!(copies(&got), [("main".into(), 1, known)]);
    let [top] = got.tops.as_slice() else {
        panic!("there is one")
    };
    assert_eq!((top.count("call fn#4(%0"), top.count("call fn#3(")), (1, 1));
    assert_eq!((top.count("call %3("), top.count("closure")), (1, 1));
    assert!(top.holds().is_empty());
}

/// A lambda that is handed to a function is gone over before that is copied for it, with
/// what only it names in it, so that the copy has no call of that.
#[test]
fn a_lambda_is_gone_over_before_it_is_in_a_copy() {
    let calls = all(
        vec![(2, ANY, capture(0)), (3, ANY, call(3, &[0, 2]))],
        ret(3),
    );
    let pair = all(vec![(2, ANY, call(900, &[0, 1]))], ret(2));
    for nodes in [10, 70, 250, 310] {
        let mut body = vec![(2, ANY, call(900, &[0, 1]))];
        body.extend((3..nodes).map(|i| (i, ANY, call(900, &[i - 1]))));
        let got = Program::default()
            .with(&HOST, host(), ANY)
            .with(&TAKES, turning(), ANY)
            .with(&LAMBDA, calls.clone(), ANY)
            .with(&[(0, ANY), (1, ANY)], all(body, ret(nodes - 1)), ANY)
            .all();
        assert_eq!((got.clones.len(), got.tried), (1, 1), "{nodes}");
        // One that is large stays by itself, as the lambda would be large with it.
        let called = usize::from(nodes == 310);
        assert_eq!(got.of[&FuncIdx(4)].count("call fn#3("), called, "{nodes}");
        assert_eq!(got.of[&FuncIdx(2)].count("call fn#3("), called, "{nodes}");
    }
    // It is in front of what hands it on, however that does.
    let wraps = all(
        vec![(3, FUN, closure(4, &[0])), (4, ANY, call(2, &[3, 1, 2]))],
        ret(4),
    );
    let hands = all(
        vec![(3, FUN, closure(3, &[0])), (4, ANY, call(1, &[3, 1, 2]))],
        ret(4),
    );
    let wrapped = all(
        vec![
            (2, FUN, capture(0)),
            (3, ANY, call_value(2, &[0, 1])),
            (4, ANY, call(905, &[3])),
        ],
        ret(4),
    );
    let calls = all(
        vec![(2, ANY, capture(0)), (3, ANY, call(5, &[0, 2]))],
        ret(3),
    );
    let got = Program::default()
        .with(&HOST, hands, ANY)
        .with(&TAKES, wraps, ANY)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, calls, ANY)
        .with(&LAMBDA, wrapped, ANY)
        .with(&[(0, ANY), (1, ANY)], pair, ANY)
        .all();
    let place = |f: u32| {
        got.order
            .iter()
            .position(|of| of.0 == f)
            .expect("it is there")
    };
    assert!(place(3) < place(0) && place(4) < place(0) && place(2) < place(0));
    assert_eq!(got.of[&FuncIdx(0)].count("closure"), 0);
    let last = got.of.last_key_value().expect("it is there").1;
    assert_eq!(last.count("call fn#5("), 0, "{}", last.text());
}

/// A lambda that is in a copy stays by itself too, also where it is called in one place
/// beside. Else what only it names would be taken to run nowhere by itself.
#[test]
fn a_lambda_in_a_copy_is_not_taken() {
    let host = all(
        vec![
            (3, FUN, closure(2, &[0])),
            (4, ANY, call(1, &[3, 1, 2])),
            (5, ANY, call_value(3, &[4, 1])),
        ],
        ret(5),
    );
    let got = Program::default()
        .with(&HOST, host, ANY)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, lambda(), ANY)
        .all();
    assert_eq!(got.clones.len(), 1);
    let first = &got.of[&FuncIdx(0)];
    assert!(first.done.has.taken.is_empty());
    assert_eq!(first.rules(), "inlined lambda 1");
    assert!(got.order.contains(&(2, true)));
}

/// What a function knows nothing of is what the lambda says it is. A string that had a drop
/// has one, and an Int of a function that may have many frames is as it was.
#[test]
fn a_copy_knows_the_types_of_its_lambda() {
    let generic = |deep: bool| {
        let turn = vec![(4, INT, add(1, 3)), (5, VAR, call_value(0, &[2, 1]))];
        let again = match deep {
            true => {
                let inner = Atom::Call {
                    callee: Callee::Self_,
                    args: locals(&[0, 4, 5]),
                };
                all(vec![(9, VAR, inner)], ret(9))
            }
            false => tail_call(Callee::Self_, &[0, 4, 5]),
        };
        let lets = vec![
            (6, INT, constant(0)),
            (7, BOOL, prim(PrimOp::IntLt, &[1, 6])),
            (8, INT, constant(1)),
            (3, INT, prim(PrimOp::IntNeg, &[8])),
        ];
        all(lets, iff(7, ret(2), all(turn, again)))
    };
    let of = |ty: RTy, deep: bool| {
        let lambda = all(
            vec![(2, ANY, capture(0)), (3, ty, call(900, &[0, 1, 2]))],
            ret(3),
        );
        let host = all(
            vec![(3, OF_VAR, closure(2, &[0])), (4, ty, call(1, &[3, 1, 2]))],
            ret(4),
        );
        let mut got = Program::default()
            .with(&[(0, ANY), (1, INT), (2, ty)], host, ty)
            .with(&[(0, OF_VAR), (1, INT), (2, VAR)], generic(deep), VAR)
            .with(&[(0, ty), (1, INT)], lambda, ty)
            .all();
        got.of.remove(&FuncIdx(3)).expect("it is there")
    };
    for (ty, deep, is) in [
        (V, false, V),
        (V, true, V),
        (INT, false, INT),
        (INT, true, INT),
        (STRING, false, STRING),
        (STRING, true, STRING),
    ] {
        let copy = of(ty, deep);
        assert_eq!(copy.core.ret_ty, is, "{ty} {deep}");
        let acc = copy.core.params[2];
        assert_eq!((acc.ty, copy.locals.get(acc.id)), (is, Some(&is)));
        // The other parameters are as they were.
        assert_eq!(copy.core.params[0].ty, ANY);
        assert_eq!(copy.core.params[1].ty, INT);
    }
}

/// What a lambda knows nothing of is what the lambda that it captured says it is, where the
/// function is told by that.
#[test]
fn a_copy_knows_the_types_of_what_its_lambda_captured() {
    let generic = {
        let turn = vec![(5, VAR, call_value(0, &[2, 1]))];
        let again = tail_call(Callee::Self_, &[0, 1, 5]);
        all(
            vec![(7, BOOL, call(903, &[]))],
            iff(7, ret(2), all(turn, again)),
        )
    };
    // It is of another variable, and calls one of that.
    let wraps = all(
        vec![
            (2, OF_VAR3, capture(0)),
            (3, VAR3, call_value(2, &[0, 1])),
            (4, VAR3, call(905, &[3])),
        ],
        ret(4),
    );
    let inner = all(
        vec![(2, ANY, capture(0)), (3, S, call(900, &[0, 1, 2]))],
        ret(3),
    );
    let program = |known: bool| {
        let first = match known {
            true => closure(3, &[0]),
            false => call(909, &[]),
        };
        let host = all(
            vec![
                (3, OF_VAR3, first),
                (4, OF_VAR, closure(2, &[3])),
                (5, S, call(1, &[4, 1, 2])),
            ],
            ret(5),
        );
        let mut got = Program::default()
            .with(&[(0, ANY), (1, INT), (2, S)], host, S)
            .with(&[(0, OF_VAR), (1, INT), (2, VAR)], generic.clone(), VAR)
            .with(&[(0, VAR3), (1, INT)], wraps.clone(), VAR3)
            .with(&[(0, S), (1, INT)], inner.clone(), S)
            .all();
        got.of.remove(&FuncIdx(4)).expect("it is there")
    };
    for (known, is) in [(true, S), (false, VAR3)] {
        let copy = program(known);
        assert_eq!(copy.core.ret_ty, is);
        assert_eq!(copy.core.params[2].ty, is);
        assert_eq!(copy.count("closure"), 0, "{}", copy.text());
    }
}

/// What is not asked for in one function may be in the next, and what was refused is not
/// asked for again.
#[test]
fn what_was_refused_is_not_made_again() {
    let wide = {
        let mut lets = vec![(2, ANY, capture(0))];
        lets.extend((3..40).map(|i| (i, ANY, call(900, &[]))));
        let held: Vec<u32> = (2..40).collect();
        lets.push((90, ANY, call(907, &held)));
        all(lets, ret(90))
    };
    let hosts = |f: u32| {
        all(
            vec![
                (3, FUN, closure(2, &[0])),
                (4, ANY, call(1, &[3, 1, 2])),
                (5, ANY, call(f, &[0, 1, 4])),
            ],
            ret(5),
        )
    };
    let got = Program::default()
        .with(&HOST, hosts(3), ANY)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, wide, ANY)
        .with(&HOST, hosts(4), ANY)
        .with(&HOST, host(), ANY)
        .all();
    assert_eq!((got.tried, got.clones.len()), (1, 0));
    assert_eq!(got.of[&FuncIdx(0)].count("closure"), 3);
}

/// A call by its name is one of itself. There is one where a lambda that calls the function
/// is put in it.
#[test]
fn a_function_calls_itself_by_its_name_too() {
    let comes_back = |args: &[u32]| {
        let mut lets = vec![(1, FUN, capture(0)), (2, ANY, capture(1))];
        lets.push((3, ANY, call(1, args)));
        all(lets, ret(3))
    };
    let made = |args: &[u32]| {
        let body = turning_with(all(
            vec![
                (9, FUN, closure(3, &[0, 2])),
                (10, ANY, call_value(9, &[4])),
            ],
            tail_call(Callee::Self_, &[0, 4, 10]),
        ));
        let got = Program::default()
            .with(&HOST, host(), ANY)
            .with(&TAKES, body, ANY)
            .with(&LAMBDA, lambda(), ANY)
            .with(&[(0, INT)], comes_back(args), ANY)
            .all();
        assert_eq!(got.of[&FuncIdx(1)].holds(), [3]);
        let copy = got.clones.keys().next();
        copy.map(|f| got.of[f].count("call self("))
    };
    assert_eq!(made(&[1, 0, 2]), Some(2));
    assert_eq!(made(&[2, 0, 1]), None);
}

/// So is a call that is the last of its function.
#[test]
fn a_call_that_is_the_last_is_of_a_copy_too() {
    let host = all(
        vec![(3, FUN, closure(2, &[0]))],
        tail_call(Callee::Known(FuncIdx(1)), &[3, 1, 2]),
    );
    let got = Program::default()
        .with(&HOST, host, ANY)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, lambda(), ANY)
        .all();
    let first = &got.of[&FuncIdx(0)];
    assert_eq!(lines_of(first), ["tail call fn#3(%0, %1, %2)"]);
}

/// A copy that was made for a copy is handed a lambda as it is.
#[test]
fn there_are_two_generations() {
    // Each wraps what it is handed, and hands that on twice.
    let wrap = |to: u32, lambda: u32| {
        let lets = vec![
            (3, FUN, closure(lambda, &[0])),
            (4, ANY, call(to, &[3, 1, 2])),
            (5, ANY, call(to, &[3, 1, 4])),
        ];
        all(lets, ret(5))
    };
    let calls = all(
        vec![
            (2, FUN, capture(0)),
            (3, ANY, call_value(2, &[0, 1])),
            (4, ANY, call(905, &[3])),
        ],
        ret(4),
    );
    let host = all(
        vec![
            (3, FUN, closure(6, &[0])),
            (4, ANY, call(1, &[3, 1, 2])),
            (5, ANY, call(1, &[3, 1, 4])),
        ],
        ret(5),
    );
    // 1 hands 2 the lambda 4, which hands 3 the lambda 5. Both call what they captured.
    let got = Program::default()
        .with(&HOST, host, ANY)
        .with(&TAKES, wrap(2, 4), ANY)
        .with(&TAKES, wrap(3, 5), ANY)
        .with(&TAKES, turning(), ANY)
        .with(&LAMBDA, calls.clone(), ANY)
        .with(&LAMBDA, calls, ANY)
        .with(&LAMBDA, lambda(), ANY)
        .all();
    let made: Vec<_> = copies(&got)
        .into_iter()
        .map(|of| of.2[0].1.clone())
        .collect();
    let first = shape(5, vec![None]);
    let second = shape(5, vec![Some(shape(4, vec![None]))]);
    assert_eq!(made, [first, second]);
    assert_eq!(got.of[&FuncIdx(0)].count("closure fn#6(%0)"), 1);
    assert_eq!(got.of[&FuncIdx(0)].count("call fn#8("), 8);
}

/// What a lambda has in it counts as often as it is called.
#[test]
fn a_lambda_counts_in_each_place() {
    let nodes = |n: u32| {
        let mut lets = vec![(2, ANY, capture(0))];
        lets.extend((3..n + 1).map(|i| (i, ANY, call(900, &[i - 1]))));
        all(lets, ret(n))
    };
    let made = |times: u32| {
        let turn = (0..times).map(|i| (20 + i, ANY, call_value(0, &[2, 1])));
        let last = tail_call(Callee::Self_, &[0, 4, 5]);
        let got = Program::default()
            .with(&HOST, host(), ANY)
            .with(&TAKES, turning_with(all(turn.collect(), last)), ANY)
            .with(&LAMBDA, nodes(50), ANY)
            .all();
        got.tried
    };
    assert_eq!((made(4), made(5)), (1, 0));
}

/// A function that is a value in itself is not copied, though that is in a branch that is
/// never taken. The tests of the VM keep functions as they are with that.
#[test]
fn a_function_that_is_named_in_itself_is_not_copied() {
    let body = |named: u32| {
        let never = all(
            vec![(21, FUN, closure(named, &[])), (22, ANY, call(909, &[21]))],
            ret(22),
        );
        all(
            vec![(20, BOOL, Atom::Bool(false))],
            iff(20, never, turning()),
        )
    };
    assert_eq!(made_of(&TAKES, body(3)), 1);
    assert_eq!(made_of(&TAKES, body(1)), 0);
}

/// Where nothing shows that a lambda is handed to a function that calls itself, it is not
/// gone over first. It goes in the copy as it was lowered, and what only it names is gone
/// over as any function is.
#[test]
fn a_lambda_may_go_in_a_copy_as_it_was_lowered() {
    let calls = all(
        vec![(2, ANY, capture(0)), (3, ANY, call(3, &[0, 2]))],
        ret(3),
    );
    let pair = all(
        (2..20).map(|i| (i, ANY, call(900, &[0, 1]))).collect(),
        ret(19),
    );
    let program = |beside: bool| {
        let mut lets = vec![
            (3, FUN, closure(2, &[0])),
            (4, PAIR, tuple(&[1, 3])),
            (5, FUN, elem(4, 1)),
            (6, ANY, call(1, &[5, 1, 2])),
        ];
        if beside {
            lets.push((7, ANY, call_value(3, &[6, 1])));
        }
        let last = if beside { 7 } else { 6 };
        Program::default()
            .with(&HOST, all(lets, ret(last)), ANY)
            .with(&TAKES, turning(), ANY)
            .with(&LAMBDA, calls.clone(), ANY)
            .with(&[(0, ANY), (1, ANY)], pair.clone(), ANY)
            .all()
    };
    for beside in [false, true] {
        let got = program(beside);
        assert_eq!(got.clones.len(), 1);
        let first = &got.of[&FuncIdx(0)];
        assert_eq!(first.count("closure"), 0, "{}", first.text());
        // It is in the copy, so it is nowhere taken.
        assert!(first.done.has.taken.is_empty(), "{beside}");
        let order: Vec<u32> = got.order.iter().map(|of| of.0).collect();
        assert_eq!(order, [1, 0, 3, 2]);
        assert!(got.order.iter().all(|of| of.1), "{:?}", got.order);
        assert_eq!(got.of[&FuncIdx(4)].count("call fn#3("), 1);
    }
}

/// A lambda that is large, or in a cycle, is left for the function that makes it, which may
/// call it once.
#[test]
fn what_is_in_no_copy_is_left_for_its_function() {
    // It hands on what it is handed where nothing comes, and calls it.
    let taker = all(
        vec![(20, BOOL, Atom::Bool(false))],
        iff(
            20,
            tail_call(Callee::Known(FuncIdx(3)), &[0, 1, 2]),
            all(vec![(21, ANY, call_value(0, &[2, 1]))], ret(21)),
        ),
    );
    let nodes = |n: u32| {
        let mut lets = vec![(2, ANY, capture(0))];
        lets.extend((3..n + 1).map(|i| (i, ANY, call(900, &[i - 1]))));
        all(lets, ret(n))
    };
    let cycle = all(
        vec![(2, ANY, capture(0)), (3, ANY, call(0, &[2, 1, 0]))],
        ret(3),
    );
    let rules = |lambda: CoreExpr| {
        Program::default()
            .with(&HOST, host(), ANY)
            .with(&TAKES, taker.clone(), ANY)
            .with(&LAMBDA, lambda, ANY)
            .with(&TAKES, turning(), ANY)
            .first()
            .rules()
    };
    let once = "inlined one call 1, inlined lambda made once 1";
    assert_eq!(rules(nodes(70)), once);
    assert_eq!(rules(cycle), once);
    assert_eq!(rules(nodes(20)), "inlined one call 1, inlined lambda 1");
}

/// A copy has in it what the function had.
#[test]
fn a_copy_has_what_its_function_has() {
    let body = turning_with(all(
        vec![(20, ANY, call(3, &[2]))],
        tail_call(Callee::Self_, &[0, 4, 20]),
    ));
    let got = Program::default()
        .with(&HOST, host(), ANY)
        .with(&TAKES, body, ANY)
        .with(&LAMBDA, lambda(), ANY)
        .with(
            &[(0, ANY)],
            all(vec![(1, ANY, call(910, &[0]))], ret(1)),
            ANY,
        )
        .all();
    assert_eq!(got.of[&FuncIdx(1)].holds(), [3]);
    assert_eq!(got.of[&FuncIdx(4)].holds(), [2, 3]);
}

/// All copies of a program count, and those that are thrown away do not.
#[test]
fn copies_are_counted_over_the_whole_program() {
    let large = turning_with(all(
        (30..105).map(|i| (i, ANY, call(900, &[]))).collect(),
        tail_call(Callee::Self_, &[0, 4, 5]),
    ));
    let wide = {
        let mut lets = vec![(2, ANY, capture(0))];
        lets.extend((3..40).map(|i| (i, ANY, call(900, &[]))));
        let held: Vec<u32> = (2..40).collect();
        lets.push((90, ANY, call(907, &held)));
        all(lets, ret(90))
    };
    // Function 0 calls `n` functions that each hand a lambda to 1, and hands it one itself,
    // which is in no copy when it is `bad`.
    let program = |hosts: u32, own: u32, bad: bool| {
        let mut lets: Vec<_> = (0..own)
            .flat_map(|i| {
                let of = 10 + 2 * i;
                [
                    (of, FUN, closure(2 + i, &[0])),
                    (of + 1, ANY, call(1, &[of, 1, 2])),
                ]
            })
            .collect();
        for i in 0..hosts {
            lets.push((300 + 2 * i, ANY, call(2 + own + i, &[0, 1, 2])));
            lets.push((301 + 2 * i, ANY, call(2 + own + i, &[2, 1, 0])));
        }
        let mut program =
            Program::default()
                .with(&HOST, all(lets, ret(0)), ANY)
                .with(&TAKES, large.clone(), ANY);
        for i in 0..own {
            let body = match i == 0 && bad {
                true => wide.clone(),
                false => lambda(),
            };
            program = program.with(&LAMBDA, body, ANY);
        }
        for i in 0..hosts {
            let mut lets = vec![
                (3, FUN, closure(2 + own + hosts + i, &[0])),
                (4, ANY, call(1, &[3, 1, 2])),
            ];
            lets.extend((5..30).map(|i| (i, ANY, call(906, &[i - 1]))));
            program = program.with(&HOST, all(lets, ret(29)), ANY);
        }
        for _ in 0..hosts {
            program = program.with(&LAMBDA, lambda(), ANY);
        }
        program.all().clones.len()
    };
    let copied = program(40, 0, false);
    assert!((20..30).contains(&copied), "{copied}");
    assert_eq!(program(0, 18, false), 18);
    assert_eq!(program(0, 18, true), 17);
}

/// What is said by the type of what a lambda gives, or by one of two lambdas, is known too.
#[test]
fn a_copy_knows_what_any_lambda_says() {
    // It calls what it is handed with its Int, and passes on what that gave before.
    let body = |f: u32| {
        let turn = vec![(9, INT, add(2, 2)), (10, VAR, call_value(f, &[2]))];
        let again = tail_call(Callee::Self_, &[0, 1, 9, 10, 3]);
        all(
            vec![(7, BOOL, call(903, &[]))],
            iff(7, ret(4), all(turn, again)),
        )
    };
    let gives = |ty: RTy| {
        all(
            vec![(1, STRING, capture(0)), (2, ty, call(900, &[0]))],
            ret(2),
        )
    };
    let host = all(
        vec![
            (3, TO_VAR, closure(2, &[0])),
            (5, TO_VAR, call(904, &[])),
            (4, STRING, call(1, &[3, 5, 1, 2, 2])),
        ],
        ret(4),
    );
    let takes = [(0, TO_VAR), (1, TO_VAR), (2, INT), (3, VAR), (4, VAR)];
    let got = Program::default()
        .with(&[(0, STRING), (1, INT), (2, STRING)], host, STRING)
        .with(&takes, body(0), VAR)
        .with(&[(0, INT)], gives(STRING), STRING)
        .all();
    let copy = &got.of[&FuncIdx(3)];
    let types: Vec<RTy> = copy.core.params.iter().map(|p| p.ty).collect();
    assert_eq!(types, [STRING, TO_VAR, INT, STRING, STRING]);
    // The first of these is called and says nothing, and the second does.
    let body = {
        let turn = vec![
            (10, VAR, call_value(0, &[2])),
            (11, VAR, call_value(1, &[2])),
            (12, VAR, call(911, &[10, 11])),
        ];
        let again = tail_call(Callee::Self_, &[0, 1, 2, 12, 4]);
        all(
            vec![(7, BOOL, call(903, &[]))],
            iff(7, ret(4), all(turn, again)),
        )
    };
    let host = |f: u32, g: u32| {
        all(
            vec![
                (3, TO_VAR, closure(f, &[0])),
                (5, TO_VAR, closure(g, &[0])),
                (4, STRING, call(1, &[3, 5, 1, 2, 2])),
            ],
            ret(4),
        )
    };
    for (f, g) in [(2, 3), (3, 2)] {
        let got = Program::default()
            .with(&[(0, STRING), (1, INT), (2, STRING)], host(f, g), STRING)
            .with(&takes, body.clone(), VAR)
            .with(&[(0, INT)], gives(VAR2), VAR2)
            .with(&[(0, INT)], gives(STRING), STRING)
            .all();
        assert_eq!(got.of[&FuncIdx(4)].core.ret_ty, STRING, "{f} {g}");
    }
}

/// What a copy takes of a lambda is what another lambda says it is, that it captured too.
#[test]
fn a_copy_knows_the_type_of_what_it_takes() {
    let wraps = all(
        vec![
            (2, OF_VAR3, capture(0)),
            (5, VAR3, capture(1)),
            (3, VAR3, call_value(2, &[0, 1])),
            (4, VAR3, call(905, &[3, 5])),
        ],
        ret(4),
    );
    let inner = all(
        vec![(2, ANY, capture(0)), (3, S, call(900, &[0, 1, 2]))],
        ret(3),
    );
    let generic = {
        let turn = vec![(5, VAR, call_value(0, &[2, 1]))];
        let again = tail_call(Callee::Self_, &[0, 1, 5]);
        all(
            vec![(7, BOOL, call(903, &[]))],
            iff(7, ret(2), all(turn, again)),
        )
    };
    let host = all(
        vec![
            (3, OF_VAR3, closure(3, &[0])),
            (4, OF_VAR, closure(2, &[3, 2])),
            (5, S, call(1, &[4, 1, 2])),
        ],
        ret(5),
    );
    let got = Program::default()
        .with(&[(0, ANY), (1, INT), (2, S)], host, S)
        .with(&[(0, OF_VAR), (1, INT), (2, VAR)], generic, VAR)
        .with(&[(0, VAR3), (1, INT)], wraps, VAR3)
        .with(&[(0, S), (1, INT)], inner, S)
        .all();
    let copy = &got.of[&FuncIdx(4)];
    let types: Vec<RTy> = copy.core.params.iter().map(|p| p.ty).collect();
    assert_eq!(types, [ANY, S, INT, S]);
}

/// A function that would hold much more for what its copies take is taken back.
#[test]
fn a_function_that_would_hold_too_much_for_its_copies_is_taken_back() {
    let (pool, shapes) = (pool(), shapes());
    let around = Around {
        pool: &pool,
        shapes: &shapes,
        quiet: QUIET,
    };
    // It makes two lambdas of `n` values each, and then holds as many across the calls.
    let full = |n: u32| {
        let many = |from: u32| (from..from + n).map(move |i| (i, ANY, call(900, &[])));
        let names = |from: u32| (from..from + n).collect::<Vec<u32>>();
        let mut lets: Vec<_> = many(10).collect();
        lets.push((1, FUN, closure(2, &names(10))));
        lets.extend(many(100));
        lets.push((2, FUN, closure(3, &names(100))));
        lets.extend(many(200));
        lets.push((3, ANY, call(1, &[1, 0, 0])));
        lets.push((4, ANY, call(1, &[2, 0, 3])));
        lets.push((5, ANY, call(901, &names(200))));
        let reads = (0..n).map(|i| (10 + i, ANY, capture(i32::try_from(i).unwrap())));
        let mut body: Vec<_> = reads.collect();
        body.push((99, ANY, call(900, &names(10))));
        let program = Program::default()
            .with(&[(0, INT)], all(lets, ret(4)), ANY)
            .with(&TAKES, turning(), ANY)
            .with(&LAMBDA, all(body.clone(), ret(99)), ANY)
            .with(&LAMBDA, all(body, ret(99)), ANY);
        let mut passes = Full {
            around,
            consts: consts(),
            full: None,
        };
        let (parts, tops) = program.parts();
        let Ok(()) = each(parts, tops, &mut passes);
        passes.full.expect("it was gone over")
    };
    assert_eq!((full(4), full(12)), (false, true));
}

/// Says whether function 0 is too full with the copies that it calls.
struct Full<'p> {
    around: Around<'p>,
    consts: Consts,
    full: Option<bool>,
}

impl Passes for Full<'_> {
    type Error = Infallible;

    fn lower(&mut self, code: Code) -> Result<Lowered, Infallible> {
        panic!("{code:?} is lowered again")
    }

    fn walk_back(&mut self, lowered: Lowered) -> Result<Lowered, Infallible> {
        Ok(lowered)
    }

    fn simplify(
        &mut self,
        code: Code,
        mut lowered: Lowered,
        host: Option<Host<'_>>,
    ) -> Result<(Lowered, Done), Infallible> {
        let (around, consts) = (self.around, &mut self.consts);
        let got = simplify(around, consts, &mut lowered, Body::Function, host);
        let done = match got.expect("it is well made") {
            Outcome::Done(done) => Some(done),
            Outcome::Full { .. } => None,
        };
        if code == Code::Function(FuncIdx(0)) {
            self.full = Some(done.is_none());
        }
        Ok((lowered, done.unwrap_or_default()))
    }

    fn simplify_clone(
        &mut self,
        mut lowered: Lowered,
        _: Host<'_>,
    ) -> Result<Option<(Lowered, Done)>, Infallible> {
        // It has its lambda in it as far as any can tell.
        lowered.core.body = ret(2);
        Ok(Some((lowered, Done::default())))
    }

    fn finish(&mut self, _: Code, _: Lowered, _: Done) -> Result<(), Infallible> {
        Ok(())
    }

    fn split(&mut self, _: FuncIdx, _: &Lowered, _: usize) -> Result<Option<Split>, Infallible> {
        Ok(None)
    }

    fn ends_quietly(&mut self, _: RTy) -> Result<bool, Infallible> {
        Ok(true)
    }

    fn finish_rest(
        &mut self,
        _: FuncIdx,
        _: FuncIdx,
        _: Lowered,
        _: Done,
    ) -> Result<(), Infallible> {
        panic!("nothing is split")
    }

    fn finish_clone(
        &mut self,
        _: FuncIdx,
        _: &Cloned,
        _: Lowered,
        _: Done,
    ) -> Result<(), Infallible> {
        Ok(())
    }
}

/// What a function does not call itself with, or does more with, is gone over behind it.
#[test]
fn what_no_copy_is_made_for_is_gone_over_behind() {
    let order = |body: CoreExpr, args: &[u32]| {
        let host = all(
            vec![(3, FUN, closure(2, &[0])), (4, ANY, call(1, args))],
            ret(4),
        );
        let got = Program::default()
            .with(&HOST, host, ANY)
            .with(&TAKES, body, ANY)
            .with(&LAMBDA, lambda(), ANY)
            .all();
        got.order.iter().map(|of| of.0).collect::<Vec<_>>()
    };
    assert_eq!(order(turning(), &[3, 1, 2]), [1, 2, 0]);
    // It is in the place of another parameter.
    assert_eq!(order(turning(), &[0, 1, 3]), [1, 0, 2]);
    // The parameter is given away.
    let given = all(
        vec![(9, ANY, call(902, &[0]))],
        tail_call(Callee::Self_, &[0, 4, 9]),
    );
    assert_eq!(order(turning_with(given), &[3, 1, 2]), [1, 0, 2]);
}
