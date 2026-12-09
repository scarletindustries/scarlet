use super::super::ReadsClosure;
use super::super::alloc::room;
use super::super::ins::{Dst, Gone, Leaves, Lists, On, OwnRoom, RetGives, Slot, Src, Table, Taken};
use super::super::layout::lay_out;
use super::super::regset::RegSet;
use super::super::tests::programs::every_draft;
use super::super::tests::random::{Random, random_function, random_sums};
use super::super::tests::{expanded, of, same_body, targets};
use super::*;
use scarlet_ir::core_ir::Lent;
use std::collections::BTreeMap;

/// The body of `ins`. The register of each value has its number and two more.
fn body_of(ins: Vec<Ins<VReg>>, labels: &[usize]) -> Body {
    Body {
        ins,
        lists: Lists::default(),
        labels: labels.to_vec(),
        regs: (2..60).map(|r| Some(Reg(r))).collect(),
        kinds: Vec::new(),
        params: Vec::new(),
        words: Vec::new(),
        own: room(2),
        closure: ReadsClosure::Nothing,
        lent: Lent::NONE,
        turned: Vec::new(),
    }
}

/// Each instruction by its kind, what it names and where it goes.
fn shown(body: &Body) -> Vec<String> {
    let show = |ins: &Ins<VReg>| {
        let mut parts = vec![ins.op().name().to_string()];
        ins.operands(&body.lists, &mut |v, _| parts.push(v.0.to_string()));
        if let Ins::IntAddK { k, .. } | Ins::IntSubK { k, .. } = ins {
            parts.push(format!("k{}", k.get()));
        }
        let to = targets(ins, &body.lists);
        parts.extend(
            to.iter()
                .map(|l| format!("-> {}", body.labels[l.0 as usize])),
        );
        parts.join(" ")
    };
    body.ins.iter().map(show).collect()
}

fn made_of(ins: Vec<Ins<VReg>>, labels: &[usize]) -> Vec<String> {
    shown(&copy(body_of(ins, labels)).expect("it fits"))
}

/// A jump over instruction 3 to what is from 4 on, which is `there`. Nothing is made of it when it is as it
/// was.
fn over(there: Vec<Ins<VReg>>) -> Option<Vec<String>> {
    let mut ins = vec![of::unless(0, 0), of::len(1, 2), of::jump(1), of::len(1, 3)];
    ins.extend(there);
    let labels = [3, 4, 4];
    let was = shown(&body_of(ins.clone(), &labels));
    let got = made_of(ins, &labels);
    (got != was).then_some(got)
}

/// What ends a function is put in the place of a jump to it, with up to three in front of it.
#[test]
fn a_jump_to_a_return_is_the_return() {
    assert_eq!(
        over(vec![of::ret(1)]).expect("it is copied"),
        [
            "JumpIfFalse 0 -> 3",
            "ArrayLen 1 2",
            "Ret 1",
            "ArrayLen 1 3",
            "Ret 1"
        ]
    );
    for n in 0..=5 {
        let mut there = vec![of::len(1, 1); n];
        there.push(of::ret(1));
        let got = over(there);
        assert_eq!(got.is_some(), n <= MOST, "{n}");
        if let Some(got) = got {
            assert_eq!(got.len(), 4 + n + n + 1, "{got:?}");
        }
    }
    // A jump that comes behind something is the end too.
    assert_eq!(
        over(vec![of::len(4, 1), of::jump(0)]).expect("it is copied"),
        [
            "JumpIfFalse 0 -> 4",
            "ArrayLen 1 2",
            "ArrayLen 4 1",
            "Jump -> 4",
            "ArrayLen 1 3",
            "ArrayLen 4 1",
            "Jump -> 4",
        ]
    );
}

/// Behind a test is a jump to what comes behind it.
#[test]
fn a_jump_to_a_test_is_the_test() {
    let there = vec![of::len(4, 1), of::unless(5, 0), of::ret(1)];
    assert_eq!(
        over(there).expect("it is copied"),
        [
            "JumpIfFalse 0 -> 5",
            "ArrayLen 1 2",
            "ArrayLen 4 1",
            "JumpIfFalse 5 -> 5",
            "Jump -> 8",
            "ArrayLen 1 3",
            "ArrayLen 4 1",
            "JumpIfFalse 5 -> 5",
            "Ret 1",
        ]
    );
}

/// What calls, and what gives up what a register holds, is there once. So is what is in front of what looks for
/// something, and of what would be one too many.
#[test]
fn some_instructions_are_not_copied() {
    let end = |ins| vec![ins, of::ret(1)];
    assert!(over(end(of::len(1, 1))).is_some());
    assert_eq!(over(end(of::call(1, &[1]))), None);
    assert_eq!(over(end(of::drop(1))), None);
    for mut ins in [of::len(1, 1), of::mv(1, 4)] {
        assert!(over(end(ins)).is_some());
        assert!(ins.over(VReg(1)));
        assert_eq!(over(end(ins)), None);
    }
    let mut regs = RegSet::default();
    let src = Taken(VReg(1));
    let gone = |regs: &mut RegSet| RetGives(Gone::of(regs));
    let none = gone(&mut regs);
    assert!(over(vec![Ins::RetDrop { src, gone: none }]).is_some());
    regs.add(Reg(4));
    let some = gone(&mut regs);
    assert_eq!(over(vec![Ins::RetDrop { src, gone: some }]), None);
    let (from, own) = (Slot(0), OwnRoom::ALL);
    for leaves in [Leaves::Nothing, Leaves::Value] {
        let dst = Dst(VReg(1));
        let ins = Ins::Unspill {
            dst,
            own,
            from,
            leaves,
        };
        assert_eq!(over(end(ins)), None);
    }
    let to = from;
    assert_eq!(over(end(Ins::Spill { own, to, src })), None);
    for ins in [
        of::get(Some(4), [1, 5], 0),
        of::find(4, [1, 5], 0),
        of::write(4, [1, 5, 6], 0),
        of::uncons(None, 4, 1, 0),
        of::split(&[Some(4)], None, 1, 0),
    ] {
        assert_eq!(over(end(ins)), None);
        assert_eq!(over(vec![of::len(7, 1), ins, of::ret(4)]), None);
    }
    // It is refused wherever it stands.
    assert_eq!(over(vec![of::len(4, 1), of::drop(1), of::ret(1)]), None);
    // A jump by itself is none to be copied, and nor is what comes before it.
    assert_eq!(over(vec![of::jump(0)]), None);
    let back = vec![of::len(1, 1), of::ret(1), of::jump(0), of::ret(1)];
    let labels = [0];
    assert_eq!(
        made_of(back.clone(), &labels),
        shown(&body_of(back, &labels))
    );
}

/// The copies of a function go to so many places and no more.
#[test]
fn there_is_an_end_to_the_places() {
    let wide = |cases: u16, jumps: usize| {
        let switch = Ins::Switch {
            src: Src(VReg(0)),
            table: Table {
                first: 0,
                last: cases - 1,
            },
        };
        let mut ins = Vec::new();
        for _ in 0..jumps {
            ins.extend([of::unless(0, 1), of::jump(0)]);
        }
        let at = ins.len();
        ins.push(switch);
        ins.push(of::ret(0));
        let mut body = body_of(ins, &[at, at, at + 1]);
        // Each test goes on at the next.
        body.labels.extend((0..jumps).map(|i| 2 * i + 2));
        for (i, ins) in body.ins.iter_mut().enumerate() {
            if let Ins::JumpIfFalse { to, .. } = ins {
                *to = Label(u32::try_from(3 + i / 2).expect("few"));
            }
        }
        body.lists.tables = vec![Label(2); usize::from(cases)];
        let body = copy(body).expect("it fits");
        let switch = |ins: &&Ins<VReg>| matches!(ins, Ins::Switch { .. });
        body.ins.iter().filter(switch).count()
    };
    for (cases, copies) in [(512, 2), (256, 4), (1024, 1)] {
        for jumps in 0..copies + 3 {
            assert_eq!(wide(cases, jumps), 1 + jumps.min(copies), "{cases} {jumps}");
        }
    }
    assert_eq!(wide(1025, 3), 1);
}

/// What nothing comes to any more is not there.
#[test]
fn what_every_jump_has_is_there_no_more() {
    // Both ways jump to the return.
    let ins = vec![
        of::unless(0, 0),
        of::len(1, 2),
        of::jump(1),
        of::len(1, 3),
        of::jump(1),
        of::len(1, 4),
        of::ret(2),
        of::len(5, 1),
        of::ret(1),
    ];
    let way = ["ArrayLen 1 2", "ArrayLen 5 1", "Ret 1"];
    let other = ["ArrayLen 1 3", "ArrayLen 5 1", "Ret 1"];
    let mut want = vec!["JumpIfFalse 0 -> 4"];
    want.extend(way.iter().chain(&other));
    assert_eq!(made_of(ins.clone(), &[3, 7]), want);
    // Behind a jump to what is come to in another way too.
    let mut more = vec![of::unless(0, 2), of::len(6, 2), of::jump(3), of::len(6, 3)];
    more.extend([of::unless(6, 4), of::ret(6)]);
    let front = more.len();
    more.extend(ins);
    let got = made_of(more, &[front + 3, front + 7, 3, 4, front]);
    assert_eq!(
        got[..7],
        [
            "JumpIfFalse 0 -> 4",
            "ArrayLen 6 2",
            "JumpIfFalse 6 -> 7",
            "Jump -> 6",
            "ArrayLen 6 3",
            "JumpIfFalse 6 -> 7",
            "Ret 6",
        ]
    );
    assert_eq!(got.len(), front + 1 + want.len());
}

/// `consts`, a jump over what makes %1 otherwise, and what is in its place then, when `there` is what is jumped
/// to.
fn behind(consts: Vec<Ins<VReg>>, there: Ins<VReg>) -> Vec<String> {
    let n = consts.len();
    let mut ins = vec![of::unless(0, 0)];
    ins.extend(consts);
    ins.extend([of::jump(1), of::len(1, 3), there, of::ret(9)]);
    let got = made_of(ins, &[n + 2, n + 3]);
    let end = got.iter().position(|l| l == "Ret 9").expect("it ends");
    got[1..end].to_vec()
}

fn ending(v: u32) -> IntSrc<VReg> {
    IntSrc {
        reg: VReg(v),
        ends: Some(On::Every),
    }
}

/// A constant in front of the jump is in the instruction that adds it or takes it away, and is made only
/// where something else may read it.
#[test]
fn a_constant_is_in_the_copy() {
    let kept = |v| IntSrc::kept(VReg(v));
    let add = |dst, a, b| Ins::IntAdd {
        dst: Dst(VReg(dst)),
        a,
        b,
    };
    let sub = |dst, a, b| Ins::IntSub {
        dst: Dst(VReg(dst)),
        a,
        b,
    };
    let one = || vec![of::int(1, 7)];
    assert_eq!(
        behind(one(), add(9, kept(2), ending(1))),
        ["IntAddK 9 2 k7"]
    );
    assert_eq!(
        behind(one(), add(9, ending(1), kept(2))),
        ["IntAddK 9 2 k7"]
    );
    assert_eq!(
        behind(one(), sub(9, kept(2), ending(1))),
        ["IntSubK 9 2 k7"]
    );
    let less = || vec![of::int(1, -7)];
    assert_eq!(
        behind(less(), add(9, kept(2), ending(1))),
        ["IntSubK 9 2 k7"]
    );
    assert_eq!(
        behind(less(), sub(9, kept(2), ending(1))),
        ["IntAddK 9 2 k7"]
    );
    // What it is written over by ends too.
    assert_eq!(behind(one(), add(1, kept(2), kept(1))), ["IntAddK 1 2 k7"]);
    // It may be read again.
    assert_eq!(
        behind(one(), add(9, kept(2), kept(1))),
        ["Const 1", "IntAddK 9 2 k7"]
    );
    assert_eq!(
        behind(one(), add(9, kept(1), ending(1))),
        ["Const 1", "IntAddK 9 1 k7"]
    );
    // One of several, in any order.
    let two = || vec![of::int(1, 7), of::int(4, 8)];
    assert_eq!(
        behind(two(), add(9, kept(2), ending(1))),
        ["Const 4", "IntAddK 9 2 k7"]
    );
    assert_eq!(
        behind(two(), add(9, kept(2), ending(4))),
        ["Const 1", "IntAddK 9 2 k8"]
    );
    assert_eq!(
        behind(two(), add(9, ending(1), ending(4))),
        ["Const 1", "IntAddK 9 1 k8"]
    );
    // The last that is put there is there.
    let again = || vec![of::int(1, 7), of::int(1, 8)];
    assert_eq!(
        behind(again(), add(9, kept(2), ending(1))),
        ["Const 1", "IntAddK 9 2 k8"]
    );
    // It is no Int, is not taken away from anything, or is no constant.
    let nil = behind(vec![of::constant(1)], add(9, kept(2), ending(1)));
    assert_eq!(nil, ["Const 1", "IntAdd 9 2 1"]);
    let first = behind(one(), sub(9, ending(1), kept(2)));
    assert_eq!(first, ["Const 1", "IntSub 9 1 2"]);
    let made = vec![of::int(1, 7), of::len(1, 4)];
    assert_eq!(
        behind(made, add(9, kept(2), ending(1))),
        ["Const 1", "ArrayLen 1 4", "IntAdd 9 2 1"]
    );
    // It is in another register.
    let other = behind(one(), add(9, kept(2), ending(4)));
    assert_eq!(other, ["Const 1", "IntAdd 9 2 4"]);
}

/// A constant that is read in between, or that something comes past, is made.
#[test]
fn a_constant_that_is_needed_is_made() {
    let add = Ins::IntAdd {
        dst: Dst(VReg(9)),
        a: IntSrc::kept(VReg(2)),
        b: ending(1),
    };
    let of_labels = |labels: &[usize], there: Vec<Ins<VReg>>| {
        let mut ins = vec![
            of::unless(0, 0),
            of::unless(0, 2),
            of::int(1, 7),
            of::jump(1),
            of::len(1, 3),
        ];
        ins.extend(there);
        made_of(ins, labels)[2..5].to_vec()
    };
    // Something goes to the constant, or to the jump behind it.
    let plain = [4, 5, 2];
    let past = [4, 5, 3];
    let end = || vec![add, of::ret(9)];
    assert_eq!(
        of_labels(&plain, end()),
        ["IntAddK 9 2 k7", "Ret 9", "ArrayLen 1 3"]
    );
    assert_eq!(
        of_labels(&past, end()),
        ["Const 1", "IntAdd 9 2 1", "Ret 9"]
    );
    let read = vec![of::mv(5, 1), add, of::ret(9)];
    assert_eq!(
        of_labels(&plain, read),
        ["Const 1", "Move 5 1", "IntAddK 9 2 k7"]
    );
}

/// What `there` is of, which is what is jumped to over `%1 = 7` and made otherwise, when that is made in the
/// copy of it too. Its labels are from 2 on.
fn is_made(there: Vec<Ins<VReg>>, labels: &[usize]) -> bool {
    let mut ins = vec![of::unless(0, 0), of::int(1, 7), of::jump(1), of::len(1, 3)];
    ins.extend(there);
    let mut all = vec![3, 4];
    all.extend(labels);
    let got = made_of(ins, &all);
    assert!(
        got[1..3].iter().any(|l| l.starts_with("IntAddK")),
        "{got:#?}"
    );
    got[1] == "Const 1"
}

/// The register of a constant may be one that something behind gives up, because another way leaves a reference
/// in it. So the constant is made, unless the register is written first.
#[test]
fn a_constant_is_made_where_its_register_is_given_up() {
    let add = |dst| Ins::IntAdd {
        dst: Dst(VReg(dst)),
        a: IntSrc::kept(VReg(2)),
        b: ending(1),
    };
    let over = |mut ins: Ins<VReg>| {
        assert!(ins.over(VReg(1)));
        ins
    };
    let mut reg = RegSet::default();
    reg.add(Reg(3));
    let gone = RetGives(Gone::of(&mut reg));
    let src = Taken(VReg(9));
    let give_up = Ins::RetDrop { src, gone };
    // What is behind a test of %5 that jumps to label 2, and behind that what is at the label.
    let behind = |next: Vec<Ins<VReg>>, there: Vec<Ins<VReg>>, sum: u32| {
        let mut ins = vec![add(sum), of::unless(5, 2)];
        ins.extend(next);
        let at = 4 + ins.len();
        ins.extend(there);
        is_made(ins, &[at, 0])
    };
    let end = || vec![of::ret(9)];
    let then = |ins| vec![ins, of::ret(9)];
    assert!(!behind(end(), end(), 9));
    for ins in [of::drop(1), over(of::len(1, 4)), over(of::mv(1, 4))] {
        assert!(behind(then(ins), end(), 9));
        assert!(behind(end(), then(ins), 9));
        // It is written first, by what is behind or by the sum.
        let written = || vec![of::len(1, 4), ins, of::ret(9)];
        assert!(!behind(written(), written(), 9));
        assert!(behind(written(), then(ins), 9));
        assert!(!behind(then(ins), then(ins), 1));
    }
    assert!(behind(end(), vec![give_up], 9));
    // What writes it may be copied too.
    let written = vec![
        add(9),
        of::len(1, 4),
        of::unless(5, 2),
        of::drop(1),
        of::ret(9),
        of::drop(1),
        of::ret(9),
    ];
    assert!(!is_made(written, &[9]));
    // What is looked for is there on a hit and not on a miss.
    let found = |hit, miss| {
        vec![
            of::get(Some(1), [4, 5], 2),
            hit,
            of::ret(9),
            miss,
            of::ret(9),
        ]
    };
    let of_found = |hit, miss| {
        let mut ins = vec![add(9), of::unless(5, 3)];
        ins.extend(found(hit, miss));
        is_made(ins, &[9, 0])
    };
    let other = of::len(6, 4);
    assert!(!of_found(other, other));
    assert!(!of_found(of::drop(1), other));
    assert!(of_found(other, of::drop(1)));
    // Where the function starts again it holds nothing, and not all that is far behind is looked at.
    let again = vec![of::len(6, 4), of::jump(3)];
    assert!(!behind(again, end(), 9));
    for (n, made) in [(BEHIND - 2, false), (BEHIND - 1, true)] {
        let mut far = vec![of::len(6, 4); n];
        far.extend(end());
        assert_eq!(behind(far, end(), 9), made, "{n}");
    }
    // It may go round and round.
    let round = vec![of::len(6, 4), of::jump(2)];
    assert!(!behind(end(), round, 9));
}

/// What runs on the way that `seed` picks, without its jumps and its constants, and how many jumps. A sum is
/// what it adds up to, and any other comes with the constants that it reads.
fn ran(body: &Body, seed: u64) -> (Vec<String>, usize) {
    let mut random = Random(seed | 1);
    let (mut ran, mut jumps, mut at) = (Vec::new(), 0, 0);
    let mut consts: BTreeMap<Option<u8>, i64> = BTreeMap::new();
    while ran.len() < 150 && jumps < 1500 {
        let ins = &body.ins[at];
        let to = targets(ins, &body.lists);
        let place = |l: &Label| body.labels[l.0 as usize];
        if let Ins::Jump { to } = ins {
            jumps += 1;
            at = place(to);
            continue;
        }
        let reg = |v: VReg| body.regs[v.0 as usize].map(|Reg(r)| r);
        let (mut reads, mut writes) = (Vec::new(), Vec::new());
        ins.operands(&body.lists, &mut |v, role| match role.writes() {
            true => writes.push(reg(v)),
            false => reads.extend(consts.get(&reg(v)).copied()),
        });
        // Those that are known are one number.
        let mut sum = |all: &[(i64, IntSrc<VReg>)], mut n: i64| {
            let mut others = Vec::new();
            for (sign, src) in all {
                match consts.get(&reg(src.reg)) {
                    Some(k) => n += sign * k,
                    None => others.push(format!("{sign} * {src:?}")),
                }
            }
            others.sort();
            ran.push(format!("{:?} = {others:?} + {n}", writes[0]));
        };
        match *ins {
            Ins::Const { .. } => {}
            Ins::IntAdd { a, b, .. } => sum(&[(1, a), (1, b)], 0),
            Ins::IntSub { a, b, .. } => sum(&[(1, a), (-1, b)], 0),
            Ins::IntAddK { a, k, .. } => sum(&[(1, a)], k.get()),
            Ins::IntSubK { a, k, .. } => sum(&[(1, a)], -k.get()),
            _ => ran.push(format!("{ins:?} {reads:?}")),
        }
        writes.iter().for_each(|r| {
            consts.remove(r);
        });
        if let Ins::Const { dst, value } = ins {
            consts.extend(value.small_int().map(|n| (reg(dst.0), n)));
        }
        if to.is_empty() && !ins.falls_through() {
            break;
        }
        let stays = usize::from(ins.falls_through());
        let pick = match to.len() + stays {
            1 => 0,
            n => random.below(n),
        };
        at = match pick.checked_sub(stays) {
            Some(i) => place(&to[i]),
            None => at + 1,
        };
    }
    (ran, jumps)
}

/// What runs on each way through a function is what ran, and no way runs a jump more. Both of functions
/// made at random and of every function in the repository.
#[test]
fn each_way_runs_what_it_ran() {
    let check = |body: Body, what: &str, ways: u64| {
        let before = same_body(&body);
        let after = copy(body).expect("it fits");
        // Four more for each jump, and no more.
        let jump = |ins: &&Ins<VReg>| matches!(ins, Ins::Jump { .. });
        let most = before.ins.len() + 4 * before.ins.iter().filter(jump).count();
        assert!(after.ins.len() <= most, "{what}");
        let mut gone = 0;
        for seed in 0..ways {
            let seed = (seed + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let ((was, jumps), (is, now)) = (ran(&before, seed), ran(&after, seed));
            assert_eq!(was, is, "{what}");
            assert!(now <= jumps, "{what} {now} {jumps}");
            gone += jumps - now;
        }
        gone
    };
    let mut gone = 0;
    for seed in 0..1500 {
        let steps = 1 + usize::try_from(seed % 40).expect("few");
        let functions = [
            random_function(seed, 3, steps),
            random_sums(seed, 3, 1 + steps / 8),
        ];
        for (body, misses) in functions.into_iter().filter_map(expanded) {
            let body = lay_out(body, &misses).expect("it is laid out");
            gone += check(body, &format!("seed {seed}"), 6);
        }
    }
    assert!(gone > 300, "{gone}");
    let mut gone = 0;
    every_draft(&mut |d, what| {
        if let Some((body, misses)) = expanded(d) {
            let body = lay_out(body, &misses).expect("it is laid out");
            gone += check(body, what, 3);
        }
        true
    });
    assert!(gone > 300, "{gone}");
}
