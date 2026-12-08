use super::super::super::ReadsClosure;
use super::super::super::ins::{Arg, Callee, Dst, Gone, Lists, OwnBack, OwnRoom, RetGives, Taken};
use super::super::super::regset::RegSet;
use super::super::super::tests::of;
use super::*;
use crate::value::Value;
use scarlet_ir::core_ir::{FuncIdx, Lent};

/// A function of `params` parameters whose value `i` is in register `i + 2`, but for those in `in_regs`.
fn body_of(ins: &[Ins<VReg>], labels: &[usize], params: u32, in_regs: &[(u32, u8)]) -> Body {
    let reg = |v: u32| {
        let given = in_regs.iter().find(|(of, _)| *of == v);
        given.map_or(u8::try_from(v + 2).expect("a few"), |(_, r)| *r)
    };
    let regs: Vec<Option<Reg>> = (0..8).map(|v| Some(Reg(reg(v)))).collect();
    Body {
        ins: ins.to_vec(),
        lists: Lists::default(),
        labels: labels.to_vec(),
        kinds: Vec::new(),
        params: (0..params).map(VReg).collect(),
        words: Vec::new(),
        own: room(10),
        regs,
        closure: ReadsClosure::Nothing,
        lent: Lent::NONE,
        turned: Vec::new(),
    }
}

/// How many constants are kept of a function of two parameters, that goes round wherever it jumps to its
/// first label, and what is made of it.
fn kept(ins: &[Ins<VReg>], labels: &[usize], in_regs: &[(u32, u8)]) -> (usize, Body) {
    let mut body = body_of(ins, labels, 2, in_regs);
    let back: Vec<usize> = super::super::goes_back(&body).collect();
    let kept = keep(&mut body, &back);
    (kept, body)
}

/// A constant, which is the number `n`.
fn number(dst: u32, n: i64) -> Ins<VReg> {
    Ins::Const {
        dst: Dst(VReg(dst)),
        value: Value::int(n).expect("small"),
    }
}

/// The constants in `body` that it starts with.
fn first(body: &Body) -> Vec<(u32, u8)> {
    let consts = body.ins.iter().map_while(|ins| match ins {
        Ins::Const { dst, .. } => Some(dst.0.0),
        _ => None,
    });
    let reg = |v: u32| body.regs[v as usize].expect("a register").0;
    consts.map(|v| (v, reg(v))).collect()
}

/// One that each turn makes is made at the start, in a register that nothing has. The labels are where
/// they were.
#[test]
fn a_constant_of_each_turn_is_kept() {
    use of::{add, jump, ret, unless};
    let ins = [
        unless(0, 1),
        number(2, 5),
        add(1, 1, 2),
        number(3, 6),
        add(0, 0, 3),
        jump(0),
        ret(1),
    ];
    let (n, body) = kept(&ins, &[0, 6, 1, 3], &[]);
    assert_eq!(n, 2);
    assert_eq!(first(&body), [(2, 10), (3, 11)]);
    assert_eq!(body.own, room(12));
    let ops: Vec<&str> = body.ins.iter().map(|ins| ins.op().name()).collect();
    let want = [
        "Const",
        "Const",
        "JumpIfFalse",
        "IntAdd",
        "IntAdd",
        "Jump",
        "Ret",
    ];
    assert_eq!(ops, want);
    assert_eq!(body.labels, [0, 6, 3, 4]);
    // It is in front of what is in front of the test.
    let ins = [number(2, 5), add(1, 1, 2), unless(0, 1), jump(0), ret(1)];
    assert_eq!(kept(&ins, &[0, 4], &[]).0, 1);
    // A register that a tail call passes something in is past the frame.
    let ins = [unless(0, 1), number(2, 5), add(1, 1, 2), jump(0), ret(1)];
    let (_, body) = kept(&ins, &[0, 4], &[(7, 12)]);
    assert_eq!((first(&body), body.own), (vec![(2, 13)], room(14)));
}

/// One that a turn may be without is not, nor one that only the end of the loop makes.
#[test]
fn a_constant_of_some_turns_is_not() {
    use of::{add, jump, ret, unless};
    let ins = [
        unless(0, 1),
        unless(1, 2),
        number(2, 5),
        add(1, 1, 2),
        jump(0),
        jump(0),
        ret(1),
    ];
    assert_eq!(kept(&ins, &[0, 6, 5], &[]).0, 0);
    let ins = [unless(0, 1), jump(0), number(2, 5), ret(2)];
    assert_eq!(kept(&ins, &[0, 2], &[]).0, 0);
    // Where the two ways come together again it is.
    let ins = [
        unless(0, 1),
        unless(1, 2),
        add(1, 1, 1),
        number(2, 5),
        add(1, 1, 2),
        jump(0),
        ret(1),
    ];
    assert_eq!(kept(&ins, &[0, 6, 3], &[]).0, 1);
}

/// A function that calls another is left as it is, because the other's frame would start further up.
#[test]
fn a_function_that_calls_keeps_none() {
    use of::{add, jump, ret, unless};
    let call = Ins::Call0 {
        back: OwnBack(VReg(3), OwnRoom(None)),
        to: Callee(FuncIdx(0)),
    };
    let ins = [
        unless(0, 1),
        number(2, 5),
        add(1, 1, 2),
        call,
        jump(0),
        ret(1),
    ];
    assert_eq!(kept(&ins, &[0, 5], &[]).0, 0);
}

/// One whose register is read for another value, or given up, or that is passed on in it, stays there.
/// Where the register has another value again it is not looked at.
#[test]
fn a_constant_that_is_more_than_itself_is_not_kept() {
    use of::{add, drop, jump, ret, unless};
    let turn = |then: &[Ins<VReg>], in_regs: &[(u32, u8)]| {
        let mut ins = vec![unless(0, 1), number(2, 5)];
        ins.extend(then);
        ins.extend([jump(0), ret(1)]);
        let end = ins.len() - 1;
        kept(&ins, &[0, end], in_regs).0
    };
    assert_eq!(turn(&[add(1, 1, 2)], &[]), 1);
    // Value 3 is in the same register.
    assert_eq!(turn(&[add(1, 1, 3)], &[(3, 4)]), 0);
    assert_eq!(
        turn(&[add(1, 1, 2), add(3, 1, 1), add(1, 1, 3)], &[(3, 4)]),
        1
    );
    assert_eq!(turn(&[add(3, 3, 1)], &[(3, 4)]), 0);
    // It is a parameter's, which the next turn reads.
    assert_eq!(turn(&[add(1, 1, 1)], &[(2, 3)]), 0);
    assert_eq!(turn(&[add(1, 1, 2), add(1, 1, 1)], &[(2, 3)]), 0);
    // It is written twice.
    assert_eq!(turn(&[add(1, 1, 2), number(2, 6)], &[]), 0);
    assert_eq!(turn(&[add(1, 1, 2), drop(2)], &[]), 0);
    assert_eq!(turn(&[add(1, 1, 2), drop(3)], &[(3, 4)]), 0);
    // It may be given up where the function ends, or be passed to another.
    let mut given_up = RegSet::default();
    given_up.add(Reg(4));
    let gone = Gone::of(&mut given_up);
    for end in [
        Ins::RetDrop {
            src: Taken(VReg(1)),
            gone: RetGives(gone),
        },
        Ins::Enter {
            to: Callee(FuncIdx(0)),
        },
    ] {
        let ins = [
            unless(0, 1),
            number(2, 5),
            unless(1, 2),
            jump(0),
            end,
            ret(1),
        ];
        assert_eq!(kept(&ins, &[0, 5, 4], &[]).0, 0, "{end:?}");
        let over = [
            unless(0, 1),
            number(2, 5),
            unless(1, 2),
            jump(0),
            add(3, 1, 1),
            end,
            ret(1),
        ];
        assert_eq!(kept(&over, &[0, 6, 4], &[(3, 4)]).0, 1, "{end:?}");
    }
    // A move of it takes nothing away.
    let moved = Ins::Move {
        dst: Dst(VReg(1)),
        src: Arg::moved(VReg(2)),
    };
    assert_eq!(turn(&[moved], &[]), 1);
}

/// What is looked at is bounded, and so is what a frame holds.
#[test]
fn few_constants_are_looked_at() {
    use of::{add, jump, ret, unless};
    let mut ins = vec![unless(0, 1)];
    for n in 0..20 {
        ins.extend([number(3, n), add(1, 1, 3)]);
    }
    // Value 3 is written by each of those.
    ins.extend([number(2, 5), add(1, 1, 2), jump(0), ret(1)]);
    let end = ins.len() - 1;
    assert_eq!(kept(&ins, &[0, end], &[]).0, 0);
    let ins = [unless(0, 1), number(2, 5), add(1, 1, 2), jump(0), ret(1)];
    assert_eq!(kept(&ins, &[0, 4], &[(7, 252)]).0, 1);
    assert_eq!(kept(&ins, &[0, 4], &[(7, 253)]).0, 0);
}
