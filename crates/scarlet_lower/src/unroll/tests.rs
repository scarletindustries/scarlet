use super::*;
use crate::testkit::{bind, bound, func, iff, join, jump, local, ret, tail_call};
use crate::{Callee, CaptureIdx, CoreBind, GlobalSlot, PrimOp};
use scarlet_ir::rty::RTy;

const ANY: RTy = RTy(0);

/// A probe for the first element of `of` and the others.
fn uncons(of: u32, found: [Option<CoreBind>; 2], hit: CoreExpr, miss: CoreExpr) -> CoreExpr {
    CoreExpr::Probe {
        op: ProbeOp::ArrayUncons,
        args: vec![local(of)],
        binds: found.to_vec(),
        hit: Box::new(hit),
        miss: Box::new(miss),
    }
}

fn both(first: u32, rest: u32) -> [Option<CoreBind>; 2] {
    [first, rest].map(|l| Some(bind(l, ANY)))
}

fn again(args: &[u32]) -> CoreExpr {
    tail_call(Callee::Self_, args)
}

fn call(callee: Callee, args: &[u32]) -> Atom {
    let args = args.iter().copied().map(LocalId).collect();
    Atom::Call { callee, args }
}

/// Which of three parameters a function of number 1 walks.
fn walks(body: CoreExpr) -> Option<usize> {
    let params = (0..3).map(|i| bind(i, ANY)).collect();
    let walk = walk(&func(params, body, ANY), FuncIdx(1));
    walk.map(|walk| walk.at)
}

/// A loop over %1, which adds each element to %0 and does `hit` with what is left of the array,
/// %4, and the sum, %5.
fn summing(hit: CoreExpr) -> CoreExpr {
    let sum = Atom::prim(PrimOp::IntAdd, vec![local(0), local(3)]);
    uncons(1, both(3, 4), bound(bind(5, ANY), sum, hit), ret(0))
}

#[test]
fn a_loop_walks_the_array_that_it_takes_an_element_off() {
    assert_eq!(walks(summing(again(&[5, 4, 2]))), Some(1));
    // By its name it is the same.
    let named = tail_call(Callee::Known(FuncIdx(1)), &[5, 4, 2]);
    assert_eq!(walks(summing(named)), Some(1));
    // It may ask something first, stop early, or go on somewhere else.
    let early = iff(5, ret(3), again(&[5, 4, 2]));
    assert_eq!(walks(iff(2, ret(0), summing(early))), Some(1));
    let joined = join(0, vec![bind(6, ANY)], jump(0, &[5]), again(&[6, 4, 2]));
    assert_eq!(walks(summing(joined)), Some(1));
    let other = tail_call(Callee::Known(FuncIdx(2)), &[5]);
    let early = iff(5, other, again(&[5, 4, 2]));
    assert_eq!(walks(summing(early)), Some(1));
    // It need not read the element.
    let rest = [None, Some(bind(4, ANY))];
    assert_eq!(walks(uncons(1, rest, again(&[0, 4, 2]), ret(0))), Some(1));
}

#[test]
fn it_does_nothing_else_with_the_array() {
    // The array, or what is left of it, is read in another place too.
    assert_eq!(walks(summing(again(&[1, 4, 2]))), None);
    assert_eq!(walks(summing(again(&[4, 4, 2]))), None);
    let len = |of: u32| Atom::prim(PrimOp::ArrayLen, vec![local(of)]);
    let read = |of| bound(bind(6, ANY), len(of), again(&[5, 4, 2]));
    assert_eq!(walks(summing(read(1))), None);
    assert_eq!(walks(summing(read(4))), None);
    assert_eq!(walks(summing(read(3))), Some(1));
    // It goes on in another place, or is not passed on.
    assert_eq!(walks(summing(again(&[5, 2, 4]))), None);
    assert_eq!(walks(summing(again(&[5, 1, 2]))), None);
    assert_eq!(walks(summing(again(&[5, 3, 2]))), None);
    // Something else is left of another array.
    let inner = uncons(2, both(6, 7), again(&[5, 7, 4]), ret(5));
    assert_eq!(walks(summing(inner)), None);
    // Another pattern is no such loop.
    let body = CoreExpr::Probe {
        op: ProbeOp::ArraySplit {
            len: 1,
            more: true,
            from: 0,
        },
        args: vec![local(1)],
        binds: both(3, 4).to_vec(),
        hit: Box::new(again(&[0, 4, 2])),
        miss: Box::new(ret(0)),
    };
    assert_eq!(walks(body), None);
}

#[test]
fn it_goes_round_in_one_place_and_is_no_value() {
    let twice = iff(5, again(&[5, 4, 2]), again(&[0, 4, 2]));
    assert_eq!(walks(summing(twice)), None);
    let other = || [again(&[5, 4, 2]), again(&[5, 2, 2])];
    let [first, second] = other();
    assert_eq!(walks(summing(iff(5, first, second))), None);
    let [first, second] = other();
    assert_eq!(walks(summing(iff(5, second, first))), None);
    assert_eq!(walks(summing(ret(5))), None);
    let line = |rhs| walks(summing(bound(bind(6, ANY), rhs, again(&[5, 4, 2]))));
    assert_eq!(line(call(Callee::Self_, &[0, 2, 2])), None);
    assert_eq!(line(call(Callee::Known(FuncIdx(1)), &[0, 2, 2])), None);
    assert_eq!(line(call(Callee::Known(FuncIdx(2)), &[0, 2, 2])), Some(1));
    let made = |f| Atom::Closure {
        func_idx: FuncIdx(f),
        captures: vec![],
    };
    assert_eq!((line(made(1)), line(made(2))), (None, Some(1)));
    assert_eq!(line(Atom::Load(Load::SelfClosure)), None);
    assert_eq!(line(Atom::Load(Load::Capture(CaptureIdx(0)))), None);
    assert_eq!(line(Atom::Load(Load::Global(GlobalSlot(0)))), Some(1));
}

/// What has the type of what the loop gives is known.
#[test]
fn what_is_like_the_result_is_known() {
    let other = RTy(1);
    let like = |types: [RTy; 3]| {
        let params = (0..).zip(types).map(|(i, ty)| bind(i, ty)).collect();
        let f = func(params, summing(again(&[5, 4, 2])), ANY);
        walk(&f, FuncIdx(1)).expect("it is a loop").like_result
    };
    assert_eq!(like([ANY, ANY, ANY]), [0, 2]);
    assert_eq!(like([ANY, other, other]), [0]);
    assert_eq!(like([other; 3]), [0usize; 0]);
}

/// How much there may be of a loop is said in `docs/core-ir-spec.md`.
#[test]
fn a_loop_is_small() {
    assert_eq!((LISTED, LISTED_DEEP, UNROLLED), (8, 4, 200));
}
