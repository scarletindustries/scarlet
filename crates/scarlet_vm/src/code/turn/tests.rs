use std::cmp::Ordering;

use super::super::ReadsClosure;
use super::super::alloc::room;
use super::super::ins::{Arg, Hit, IntSrc, Lists, MaybeAnyHit, MaybeHit, On, Src, Table, VReg};
use super::super::tests::ran::holds;
use super::super::tests::{of, targets, turned as made_turn};
use super::*;
use crate::value::{Float, SmallInt, Tag};
use scarlet_ir::core_ir::Lent;

/// The body of `ins`, with a register for no value.
fn body_of(ins: Vec<Ins<VReg>>, labels: &[usize]) -> Body {
    Body {
        ins,
        lists: Lists {
            tables: vec![Label(1), Label(2)],
            ..Lists::default()
        },
        labels: labels.to_vec(),
        regs: Vec::new(),
        kinds: Vec::new(),
        params: Vec::new(),
        words: Vec::new(),
        own: room(2),
        closure: ReadsClosure::Nothing,
        lent: Lent::NONE,
        turned: Vec::new(),
    }
}

/// What is made of `ins`, each by its kind and where it goes, and where the turns are. The first
/// label is the start.
fn turned(ins: Vec<Ins<VReg>>, labels: &[usize]) -> (Vec<String>, Vec<Turn>) {
    let body = made_turn(body_of(ins, labels)).expect("it fits");
    let show = |ins: &Ins<VReg>| {
        let to = targets(ins, &body.lists);
        let to = to
            .iter()
            .map(|l| format!(" -> {}", body.labels[l.0 as usize]));
        format!("{}{}", ins.op().name(), to.collect::<String>())
    };
    (body.ins.iter().map(show).collect(), body.turned)
}

fn at(from: usize, test: usize, last: usize) -> Turn {
    Turn {
        kept: 0,
        from,
        test,
        last,
    }
}

fn k(n: i64) -> SmallInt {
    SmallInt::new(n).expect("small")
}

/// Go to `to` unless value 0 is the Int 0.
fn until_zero(to: u32) -> Ins<VReg> {
    Ins::JumpUnlessIntEqK {
        a: IntSrc::kept(VReg(0)),
        k: k(0).word(),
        to: Label(to),
    }
}

/// Where a loop goes on where its test jumps, the test is at its end too, and behind it a jump to
/// where it goes on otherwise.
#[test]
fn a_loop_ends_in_its_test() {
    let ins = vec![until_zero(1), of::ret(1), of::add(0, 0, 1), of::jump(0)];
    let (got, turns) = turned(ins, &[0, 2]);
    assert_eq!(
        got,
        [
            "JumpUnlessIntEqK -> 2",
            "Ret",
            "IntAdd",
            "JumpUnlessIntEqK -> 2",
            "Jump -> 1"
        ]
    );
    assert_eq!(turns, [at(3, 3, 4)]);
}

/// Where it goes on where the test does, it ends in the opposite of that. Where the two go on at what
/// comes next there is no jump behind it.
#[test]
fn a_loop_ends_in_the_opposite_of_its_test() {
    let ins = vec![until_zero(1), of::add(0, 0, 1), of::jump(0), of::ret(1)];
    let (got, turns) = turned(ins, &[0, 3]);
    assert_eq!(
        got,
        [
            "JumpUnlessIntEqK -> 3",
            "IntAdd",
            "JumpUnlessIntNeK -> 1",
            "Ret"
        ]
    );
    assert_eq!(turns, [at(2, 2, 2)]);
    let mut ins = vec![until_zero(1), of::add(0, 0, 1), of::jump(0)];
    ins.extend([of::ret(0), of::ret(1)]);
    let (got, turns) = turned(ins, &[0, 4]);
    assert_eq!(
        got[2..],
        ["JumpUnlessIntNeK -> 1", "Jump -> 5", "Ret", "Ret"]
    );
    assert_eq!(turns, [at(2, 2, 3)]);
    let tag = Tag::of_cell(1);
    let is = Ins::JumpUnlessTag {
        src: Src(VReg(0)),
        tag,
        to: Label(1),
    };
    let ins = vec![is, of::add(0, 0, 1), of::jump(0), of::ret(1)];
    assert_eq!(turned(ins, &[0, 3]).0[2], "JumpIfTag -> 1");
    // A test of a Bool has none.
    let ins = vec![of::unless(0, 1), of::add(0, 0, 1), of::jump(0), of::ret(1)];
    let same = ["JumpIfFalse -> 3", "IntAdd", "Jump -> 0", "Ret"].map(String::from);
    assert_eq!(turned(ins, &[0, 3]), (same.to_vec(), Vec::new()));
    let ins = vec![of::unless(0, 1), of::ret(1), of::add(0, 0, 1), of::jump(0)];
    assert_eq!(turned(ins, &[0, 2]).0[3], "JumpIfFalse -> 2");
}

/// A walk over an array ends in what takes the next element, which jumps where there is one. Where it
/// is the end of the array that goes round, it is taken apart as at the start.
#[test]
fn a_walk_ends_in_its_step() {
    let uncons = |miss| Ins::ArrayUncons {
        head: MaybeHit::new(Some(VReg(1))),
        tail: Hit(VReg(0)),
        src: Arg::moved(VReg(0)),
        miss: Label(miss),
    };
    let ins = vec![uncons(1), of::add(2, 2, 1), of::jump(0), of::ret(2)];
    let (got, turns) = turned(ins, &[0, 3]);
    assert_eq!(got, ["ArrayUncons -> 3", "IntAdd", "ArrayNext -> 1", "Ret"]);
    assert_eq!(turns, [at(2, 2, 2)]);
    let ins = vec![uncons(1), of::ret(1), of::drop(2), of::jump(0)];
    let (got, turns) = turned(ins, &[0, 2]);
    assert_eq!(got[2..], ["Drop", "ArrayUncons -> 2", "Jump -> 1"]);
    assert_eq!(turns, [at(3, 3, 4)]);
    // Another probe is no test.
    let get = Ins::ArrayGet {
        dst: MaybeAnyHit::new(Some(VReg(1))),
        src: Src(VReg(0)),
        index: IntSrc::kept(VReg(2)),
        miss: Label(1),
    };
    let ins = vec![get, of::add(2, 2, 1), of::jump(0), of::ret(2)];
    assert_eq!(turned(ins, &[0, 3]).0[2], "Jump -> 0");
}

/// Where both ways of the test come to a jump back, that ends in the test as it is. Each jump back
/// has a test of its own.
#[test]
fn each_jump_back_is_a_turn() {
    let ins = vec![
        until_zero(1),
        of::add(0, 0, 1),
        of::jump(0),
        of::drop(1),
        of::jump(0),
    ];
    let (got, turns) = turned(ins, &[0, 3]);
    assert_eq!(
        got,
        [
            "JumpUnlessIntEqK -> 3",
            "IntAdd",
            "JumpUnlessIntNeK -> 1",
            "Drop",
            "JumpUnlessIntEqK -> 3",
            "Jump -> 1"
        ]
    );
    assert_eq!(turns, [at(2, 2, 2), at(4, 4, 5)]);
    // The two come together.
    let ins = vec![until_zero(1), of::add(0, 0, 1), of::drop(1), of::jump(0)];
    assert_eq!(
        turned(ins, &[0, 2]).0[3..],
        ["JumpUnlessIntEqK -> 2", "Jump -> 1"]
    );
}

/// A few instructions in front of the test are copied with it, and what asks an array for an element
/// may be one of them. More are not, and neither is a call.
#[test]
fn a_few_in_front_of_the_test_are_copied_too() {
    let few = |n: usize, first: Ins<VReg>| {
        let mut ins = vec![first; n];
        ins.extend([until_zero(1), of::ret(1), of::jump(0)]);
        turned(ins, &[0, n + 2])
    };
    for n in 0..=3 {
        let (got, turns) = few(n, of::add(2, 0, 1));
        let test = format!("JumpUnlessIntEqK -> {}", n + 2);
        assert_eq!(got[n], test, "{n}");
        let from = n + 2;
        assert_eq!(turns, [at(from, from + n, from + n + 1)], "{n}");
        assert_eq!(got[from..from + n], got[..n]);
        assert_eq!(got[from + n..], [test, format!("Jump -> {}", n + 1)]);
    }
    assert_eq!(few(4, of::add(2, 0, 1)).1, []);
    assert_eq!(few(1, of::call(2, &[0])).1, []);
    assert_eq!(few(1, of::jump(1)).1, []);
    let (got, turns) = few(1, of::get(Some(2), [0, 0], 1));
    assert_eq!(turns, [at(3, 4, 5)]);
    assert_eq!(got[3], got[0]);
}

/// A loop that goes on by a table has the table at its end too, and no jump.
#[test]
fn a_loop_ends_in_its_table() {
    let switch = Ins::Switch {
        src: Src(VReg(0)),
        table: Table { first: 0, last: 1 },
    };
    let ins = vec![
        switch,
        of::ret(1),
        of::add(0, 0, 1),
        of::jump(0),
        of::drop(1),
        of::jump(0),
    ];
    let (got, turns) = turned(ins, &[0, 1, 2]);
    assert_eq!(
        got,
        [
            "Switch -> 1 -> 2",
            "Ret",
            "IntAdd",
            "Switch -> 1 -> 2",
            "Drop",
            "Switch -> 1 -> 2"
        ]
    );
    assert_eq!(turns, [at(3, 3, 3), at(5, 5, 5)]);
}

/// A loop over a table is left as it is when the copies would go to more than 1,024 places. So what is
/// made of one, and what it takes to check that, grow with its length and no faster.
#[test]
fn a_wide_loop_from_many_places_is_left() {
    let wide = |cases: u16, turns: usize| {
        let switch = Ins::Switch {
            src: Src(VReg(0)),
            table: Table {
                first: 0,
                last: cases - 1,
            },
        };
        let mut ins = vec![switch];
        ins.resize(turns + 1, of::jump(0));
        let mut body = body_of(ins, &[0, 1, 2]);
        body.lists.tables = vec![Label(1); usize::from(cases)];
        let body = made_turn(body).expect("it fits");
        (body.ins.len(), body.turned.len())
    };
    for (cases, turns) in [(32, 32), (1024, 1), (256, 4), (2, 512)] {
        assert_eq!(wide(cases, turns), (turns + 1, turns), "{cases}");
        assert_eq!(wide(cases, turns + 1), (turns + 2, 0), "{cases}");
        assert_eq!(wide(cases + 1, turns), (turns + 1, 0), "{cases}");
    }
}

/// A function that is no loop, or starts with no test, is as it was.
#[test]
fn what_is_no_loop_is_left() {
    for (ins, labels) in [
        (vec![until_zero(1), of::ret(1), of::ret(0)], vec![0, 2]),
        (vec![of::add(0, 0, 1), of::jump(0)], vec![0, 0]),
        (vec![of::ret(0)], vec![0, 0]),
        (
            vec![
                of::get(Some(2), [0, 0], 1),
                of::drop(1),
                of::jump(0),
                of::ret(0),
            ],
            vec![0, 3],
        ),
    ] {
        let was: Vec<String> = ins.iter().map(|i| i.op().name().to_string()).collect();
        let (got, turns) = turned(ins, &labels);
        let got: Vec<String> = got
            .iter()
            .map(|l| l.split(' ').next().expect("a name").to_string())
            .collect();
        assert_eq!((got, turns), (was, Vec::new()));
    }
}

/// Whether `ins` jumps when its first operand stands in `order` to the second.
fn jumps(ins: &Ins<VReg>, order: Ordering) -> bool {
    let order = match ins.op().name() {
        // Those of two registers may have them the other way round.
        _ if swapped(ins) => order.reverse(),
        _ => order,
    };
    !holds(ins, order).expect("a comparison")
}

fn swapped(ins: &Ins<VReg>) -> bool {
    let mut first = None;
    ins.operands(&Lists::default(), &mut |v, _| {
        first.get_or_insert(v);
    });
    first == Some(VReg(1))
}

/// The other way of each comparison jumps where that does not, and an Int that ends on one way ends
/// on the other.
#[test]
fn the_other_way_jumps_where_the_first_does_not() {
    let ends = [None, Some(On::Next), Some(On::Jumping), Some(On::Every)];
    let (a, b, to) = (VReg(0), VReg(1), Label(0));
    let mut tests: Vec<Ins<VReg>> = Vec::new();
    macro_rules! ints {
        ([] $($name:ident $jump:ident $op:path),*) => {$(
            for (x, y) in ends.iter().flat_map(|x| ends.map(|y| (*x, y))) {
                let (a, b) = (IntSrc { reg: a, ends: x }, IntSrc { reg: b, ends: y });
                tests.push(Ins::$jump { a, b, to });
            }
        )*};
    }
    macro_rules! ints_k {
        ([] $($name:ident $jump:ident $op:path),*) => {$(
            for ends in ends {
                tests.push(Ins::$jump { a: IntSrc { reg: a, ends }, k: k(-5).word(), to });
            }
        )*};
    }
    macro_rules! floats {
        ([] $($name:ident $jump:ident $op:path),*) => {$(
            tests.push(Ins::$jump { a: Src(a), b: Src(b), to });
        )*};
    }
    macro_rules! floats_k {
        ([] $($name:ident $jump:ident $op:path),*) => {$(
            tests.push(Ins::$jump { a: Src(a), k: Float::new(0.5), to });
        )*};
    }
    int_compare!(ints);
    int_compare_k!(ints_k);
    float_compare!(floats);
    float_compare_k!(floats_k);
    assert_eq!(tests.len(), 4 * 16 + 6 * 4 + 2 + 4);
    for mut test in tests {
        let mut other = other_way(&test, Label(7)).expect("a comparison has one");
        assert_eq!(targets(&other, &Lists::default()), [Label(7)]);
        for order in [Ordering::Less, Ordering::Equal, Ordering::Greater] {
            assert_ne!(
                jumps(&test, order),
                jumps(&other, order),
                "{test:?} {other:?}"
            );
        }
        let ends = |ins: &mut Ins<VReg>| {
            let mut all = Vec::new();
            ins.int_sources(&mut |int| all.push((int.reg, int.ends)));
            all.sort_unstable_by_key(|(reg, _)| reg.0);
            all
        };
        let (was, now) = (ends(&mut test), ends(&mut other));
        assert_eq!(was.len(), now.len());
        for ((reg, was), (of, now)) in was.into_iter().zip(now) {
            let want = was.map(|on| match on {
                On::Every => On::Every,
                On::Next => On::Jumping,
                On::Jumping => On::Next,
            });
            assert_eq!((reg, want), (of, now), "{test:?} {other:?}");
        }
        // It is the first again the other way.
        let again = other_way(&other, to).expect("a comparison has one");
        assert_eq!(again.op(), test.op());
        assert_eq!(swapped(&again), swapped(&test));
    }
    // Two that are one register stay as they are.
    let one = IntSrc::kept(a);
    let same = Ins::JumpUnlessIntLt { a: one, b: one, to };
    assert!(other_way(&same, to).is_none());
}
