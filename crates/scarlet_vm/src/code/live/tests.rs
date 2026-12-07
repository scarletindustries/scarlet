use super::super::ins::{Arg, ArgList, FieldAt, MaybeDst, Taken};
use super::super::tests::{draft, of};
use super::super::translate::Draft;
use super::super::{DstList, tests::a_ctor};
use super::*;
use crate::heap::Layout;

/// What `d` fails with.
fn fails(mut d: Draft) -> Option<Unfit> {
    settle(&mut d).err()
}

/// A write that misses has written nothing. So a register it would
/// have written is still live before it, when what runs after a miss
/// reads the value the register held.
#[test]
fn a_register_read_after_a_miss_is_live_before_the_write() {
    let before = |write: Ins<VReg>, after_a_miss: u32| {
        let ins = vec![of::constant(3), write, of::ret(3), of::ret(after_a_miss)];
        let mut d = draft(4, 3, ins, &[3]);
        let held = settle(&mut d).expect("a function that loads");
        // Value 3 was written while the operands of the write were held, and
        // clashes with them only if it is not written again before it is read.
        !held.idle[0] && held.clashes.contains(&(VReg(3), VReg(0)))
    };
    let write = || of::write(3, [0, 1, 2], 0);
    let find = || of::find(3, [0, 1], 0);
    assert!(before(write(), 3));
    assert!(before(find(), 3));
    // A value that nothing reads after a miss is not held before the write.
    let d = |miss: u32| {
        let ins = vec![of::mv(4, 0), write(), of::ret(3), of::ret(miss)];
        draft(5, 3, ins, &[3])
    };
    assert_eq!(fails(d(4)), None);
    assert_eq!(fails(d(3)), Some(Unfit::Broken(Broken::ReadBeforeWritten)));
}

/// A value read on some path that did not write it is found, wherever the
/// path goes, and so is a drop of one.
#[test]
fn a_value_read_before_it_is_written_is_refused() {
    let unwritten = Some(Unfit::Broken(Broken::ReadBeforeWritten));
    assert_eq!(fails(draft(1, 0, vec![of::ret(0)], &[])), unwritten);
    let one_side = |dropped: bool| {
        let last = if dropped { of::drop(2) } else { of::len(1, 2) };
        let ins = vec![
            of::unless(0, 0),
            of::constant(2),
            of::len(1, 2),
            last,
            of::halt(0),
        ];
        draft(3, 1, ins, &[3])
    };
    assert_eq!(fails(one_side(false)), unwritten);
    assert_eq!(fails(one_side(true)), unwritten);
    // Written on both, it is not.
    let ins = vec![
        of::unless(0, 0),
        of::constant(2),
        of::jump(1),
        of::constant(2),
        of::ret(2),
    ];
    assert_eq!(fails(draft(3, 1, ins, &[3, 4])), None);
}

#[test]
fn a_jump_back_is_refused() {
    let ins = vec![of::constant(1), of::unless(0, 0), of::ret(1)];
    let back = Some(Unfit::Broken(Broken::JumpsBack));
    assert_eq!(fails(draft(2, 1, ins.clone(), &[0])), back);
    assert_eq!(fails(draft(2, 1, ins.clone(), &[1])), back);
    assert_eq!(fails(draft(2, 1, ins, &[2])), None);
}

/// Another function's code comes right after this one's, so one that may go on
/// past its end is refused, whether it falls off it or jumps there.
#[test]
fn a_function_that_goes_past_its_end_is_refused() {
    let runs_off = Some(Unfit::Broken(Broken::RunsOff));
    assert_eq!(fails(draft(1, 1, Vec::<Step>::new(), &[])), runs_off);
    assert_eq!(fails(draft(2, 1, vec![of::constant(1)], &[])), runs_off);
    let falls = vec![of::unless(0, 0), of::ret(0), of::len(1, 0)];
    assert_eq!(fails(draft(2, 1, falls, &[2])), runs_off);
    assert_eq!(fails(draft(1, 1, vec![of::jump(0)], &[1])), runs_off);
    let jumps = vec![of::unless(0, 0), of::ret(0)];
    assert_eq!(fails(draft(1, 1, jumps.clone(), &[2])), runs_off);
    assert_eq!(fails(draft(1, 1, jumps, &[1])), None);
}

/// A constant that each instruction reading it holds is named by none, and is
/// left out. One that something only drops is not.
#[test]
fn a_constant_nothing_names_is_unread() {
    let ins = vec![
        of::constant(1),
        of::constant(2),
        of::constant(3),
        of::drop(3),
        of::halt(2),
    ];
    let mut d = draft(4, 1, ins, &[]);
    let held = settle(&mut d).expect("a function that loads");
    assert_eq!(held.idle, [true, false, false, false, false]);
    assert_eq!(held.named, [false, false, true, true]);
}

/// As many values as there are registers may be held at once, and one more may
/// not.
#[test]
fn a_function_may_hold_as_many_values_as_there_are_registers() {
    let holding = |n: u32| {
        let mut ins: Vec<_> = (0..n).map(of::constant).collect();
        ins.extend((1..n).map(|v| of::add(0, 0, v)));
        ins.push(of::ret(0));
        draft(n, 0, ins, &[])
    };
    assert_eq!(fails(holding(254)), None);
    assert_eq!(fails(holding(255)), Some(Unfit::TooMany(Limit::Values)));
}

/// The lists beside the code are gone over as the operands in an instruction are, and what they
/// say of one is as it was.
#[test]
fn a_list_of_arguments_is_read_as_the_others_are() {
    let mut d = draft(3, 3, Vec::<Step>::new(), &[]);
    let arg = |v, moved| Arg {
        reg: VReg(v),
        moved,
    };
    let list = [arg(0, false), arg(1, true), arg(0, true)];
    d.lists.args.push(Box::new(list));
    d.steps.push(Step::Ins(Ins::TailCallValueWide {
        callee: Arg::shared(VReg(1)),
        args: ArgList(0),
        gone: Default::default(),
    }));
    let held = settle(&mut d).expect("a function that loads");
    assert_eq!(*d.lists.args[0], list);
    assert_eq!(held.named, [true, true, false]);
}

/// The fields of a cell taken apart are written at once, whether they are in the
/// instruction or in a list, so each clashes with the others and with what is
/// held after, and with the cell only if that is read again. One with no
/// register is no value.
#[test]
fn the_fields_of_a_cell_clash_with_each_other() {
    let listed = || Ins::OpenWide {
        dsts: DstList(0),
        src: Taken(VReg(0)),
        like: Layout::new(a_ctor(), 2),
    };
    for (ins, again) in [
        (of::open([Some(2), Some(3)], 0), false),
        (of::open([Some(2), Some(3)], 0), true),
        (listed(), false),
        (listed(), true),
    ] {
        let end = if again { of::len(4, 0) } else { of::len(4, 1) };
        let mut d = draft(5, 2, vec![ins, end, of::ret(1)], &[]);
        let dsts = [Some(2), None, Some(3)].map(|v| MaybeDst::new(v.map(VReg)));
        d.lists.dsts.push(Box::new(dsts));
        let held = settle(&mut d).expect("a function that loads");
        let pairs = held
            .clashes
            .iter()
            .map(|(a, b)| (a.0.min(b.0), a.0.max(b.0)));
        let mut pairs: Vec<_> = pairs.filter(|(_, b)| *b < 4).collect();
        pairs.sort_unstable();
        let want = [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
        assert_eq!(pairs, want[if again { 0 } else { 2 }..], "{ins:?} {again}");
        assert_eq!(held.named, [true; 5]);
    }
}

/// An instruction that writes several registers needs one for each, even for
/// one that nothing reads, and for one that it writes only when it does not
/// jump. No instruction writes some of each, so this makes the operands of one
/// by hand.
#[test]
fn values_written_together_clash() {
    let mut walk = Walk {
        held: Set::new(6),
        labels: Vec::new(),
        end: End::Other,
        goes_on: false,
        closes_nothing: &[],
        parts: Vec::new(),
        next: Vec::new(),
        out: Held {
            clashes: Vec::new(),
            named: Vec::new(),
            idle: Vec::new(),
            overwritten: Vec::new(),
        },
        doomed: false,
        doomed_writes: Vec::new(),
        operands: Vec::new(),
        targets: Vec::new(),
    };
    for v in [VReg(4), VReg(1)] {
        walk.held.add(v);
    }
    walk.operands = vec![
        (VReg(1), Role::Write { over: false }),
        (VReg(2), Role::WriteOnHit { over: false }),
        (VReg(3), Role::Write { over: false }),
        (VReg(5), Role::Look),
    ];
    let step = of::constant(0).into();
    walk.clash(0, &step, |role| matches!(role, Role::WriteOnHit { .. }));
    walk.clash(0, &step, |role| matches!(role, Role::Write { .. }));
    let mut clashes: Vec<_> = walk.out.clashes.iter().map(|(a, b)| (a.0, b.0)).collect();
    clashes.sort_unstable();
    let want = [
        (1, 2),
        (1, 3),
        (1, 4),
        (2, 1),
        (2, 3),
        (2, 4),
        (3, 1),
        (3, 4),
    ];
    assert_eq!(clashes, want);
}

/// What an instruction writes may take the place of a value that ends straight after it, when the
/// instruction has a form that gives up what it writes over. Whether a `Drop` says that it ends
/// or not is the same.
#[test]
fn a_write_gives_up_what_ends_straight_after() {
    let settled = |steps: Vec<Step>, labels: &[usize]| {
        let mut d = draft(8, 3, steps, labels);
        settle(&mut d).expect("a function that loads")
    };
    let over_by = |writer, step, dropped, written| Overwritten {
        step,
        dropped: VReg(dropped),
        writer,
        written: VReg(written),
    };
    let over = |step, dropped, written| over_by(0, step, dropped, written);
    let add = |dst| Step::from(of::add(dst, 4, 4));
    let (len, ret) = (
        |dst, src| Step::from(of::len(dst, src)),
        || Step::from(of::ret(5)),
    );
    let ends: [fn(u32) -> Step; 2] = [|v| of::drop(v).into(), |v| Step::End(VReg(v))];
    for end in ends {
        let after = |ended: &[u32]| {
            let ended = ended.iter().map(|v| end(*v));
            let steps = [len(4, 0)].into_iter().chain(ended).chain([add(5), ret()]);
            settled(steps.collect(), &[])
        };
        let held = after(&[0]);
        assert_eq!(held.overwritten, [over(1, 0, 4)]);
        assert!(held.clashes.is_empty());
        // Any of several, and whatever else they are of.
        let held = after(&[0, 1, 2]);
        let mut found = held.overwritten.clone();
        found.sort_by_key(|o| o.step);
        assert_eq!(found, [over(1, 0, 4), over(2, 1, 4), over(3, 2, 4)]);
        assert!(held.clashes.is_empty());
        // Not what it wrote itself.
        let held = settled(vec![len(4, 0), end(4), len(5, 1), ret()], &[]);
        assert_eq!(held.overwritten, []);
        // Nor one behind another instruction, or that something jumps to.
        let steps = vec![len(4, 0), of::constant(6).into(), end(0), len(5, 6), ret()];
        let held = settled(steps, &[]);
        assert_eq!(held.overwritten, [over_by(1, 2, 0, 6)]);
        assert!(held.clashes.contains(&(VReg(4), VReg(0))));
        let steps = || {
            let start = [of::constant(4), of::unless(1, 0)].map(Step::from);
            let rest = [len(4, 2), end(0), add(5), ret()];
            start.into_iter().chain(rest).collect::<Vec<_>>()
        };
        let held = settled(steps(), &[3]);
        assert_eq!(held.overwritten, []);
        assert!(held.clashes.contains(&(VReg(4), VReg(0))));
        assert_eq!(settled(steps(), &[4]).overwritten, [over_by(2, 3, 0, 4)]);
        // A read that may miss gives up what ends straight after a hit, and where it jumps the
        // register is as it was.
        let get = Step::from(of::get(Some(4), [0, 2], 0));
        let steps = vec![get, end(1), len(5, 4), ret(), end(0), of::ret(1).into()];
        let held = settled(steps, &[4]);
        assert_eq!(held.overwritten, [over(1, 1, 4)]);
        // So what it writes may be in the register of any value that only the miss needs.
        assert_eq!(held.clashes, []);
        // One with no such form has its register to itself.
        for writer in [of::add(4, 2, 2), of::push(4, 2, 2)] {
            let held = settled(vec![writer.into(), end(0), add(5), ret()], &[]);
            assert_eq!(held.overwritten, []);
            assert_eq!(held.clashes, [(VReg(4), VReg(0))]);
        }
        let write = Step::from(of::write(4, [0, 1, 2], 0));
        let steps = vec![write, end(1), len(5, 4), ret(), end(0), of::ret(1).into()];
        let held = settled(steps, &[4]);
        assert_eq!(held.overwritten, []);
        assert_eq!(held.clashes, [(VReg(4), VReg(1))]);
    }
}

/// The steps of `ins` that do nothing, those where a value ends with no `Drop`, and what
/// clashes.
fn idle_steps(ins: Vec<Ins<VReg>>, labels: &[usize]) -> (Vec<usize>, Vec<(VReg, VReg)>) {
    let mut d = draft(6, 3, ins, labels);
    let held = settle(&mut d).expect("a function that loads");
    let nothing = |i: &usize| matches!(d.steps[*i], Step::End(_)) || held.idle[*i];
    let nothing = (0..d.steps.len()).filter(nothing).collect();
    (nothing, held.clashes)
}

/// A drop straight in front of a return, or in front of such a one, is none: the return gives the
/// value up.
#[test]
fn a_drop_in_front_of_a_return_is_the_returns() {
    let idle = idle_steps;
    let two = vec![of::len(4, 0), of::drop(0), of::drop(1), of::ret(4)];
    assert_eq!(idle(two, &[]), (vec![1, 2], Vec::new()));
    let closure = Ins::RetClosure {
        src: Taken(VReg(4)),
        gone: Default::default(),
    };
    let ins = vec![of::len(4, 0), of::drop(0), closure];
    assert_eq!(idle(ins, &[]).0, [1]);
    // A constant that nothing names goes too, so it does not stand between.
    let ins = vec![of::drop(0), of::constant(5), of::ret(1)];
    assert_eq!(idle(ins, &[]).0, [0, 1]);
    let ins = vec![of::len(4, 0), of::drop(0), of::len(5, 4), of::ret(5)];
    assert_eq!(idle(ins, &[]).0, [0; 0]);
    // A tail call of a function value gives up every register too.
    let ins = vec![of::len(4, 0), of::drop(0), of::drop(4), of::leave(1)];
    assert_eq!(idle(ins, &[]), (vec![1, 2], vec![(VReg(4), VReg(1))]));
    // One that a jump goes to from elsewhere is in front of a return all the
    // same.
    let ins = vec![of::unless(1, 0), of::len(4, 2), of::drop(0), of::ret(1)];
    assert_eq!(idle(ins, &[2]).0, [2]);
}

/// What makes no cell and calls nothing may come between a drop and the return,
/// a jump among it. Anything else may not.
#[test]
fn a_drop_with_little_between_it_and_a_return_is_the_returns() {
    let idle = |ins: Vec<Ins<VReg>>, labels: &[usize]| idle_steps(ins, labels).0;
    let none: [usize; 0] = [];
    let field = |dst: u32, src: u32| Ins::Field {
        dst: Dst(VReg(dst)),
        src: Src(VReg(src)),
        at: FieldAt::new(0),
    };
    let lt = |dst: u32, a: u32, b: u32| Ins::IntLt {
        dst: Dst(VReg(dst)),
        a: Src(VReg(a)).into(),
        b: Src(VReg(b)).into(),
    };
    let ins = vec![
        of::drop(0),
        of::mv(3, 1),
        of::constant(4),
        lt(5, 3, 4),
        of::ret(5),
    ];
    assert_eq!(idle(ins, &[]), [0]);
    let ins = vec![of::drop(0), field(3, 1), of::leave(3)];
    assert_eq!(idle(ins, &[]), [0]);
    // It holds nothing then, so what is written may have its register.
    let ins = vec![of::drop(0), field(3, 1), of::ret(3)];
    assert_eq!(idle_steps(ins, &[]), (vec![0], Vec::new()));
    for other in [
        of::add(3, 1, 2),
        of::len(3, 1),
        of::push(3, 1, 2),
        of::call(3, &[1]),
    ] {
        let ins = vec![of::drop(0), of::mv(4, 1), other, of::ret(3)];
        assert_eq!(idle(ins, &[]), none);
    }
    // Past a jump, when what it goes to is so too.
    let ins = vec![of::drop(0), of::jump(0), of::len(4, 1), of::ret(1)];
    assert_eq!(idle(ins, &[3]), [0]);
    let ins = vec![
        of::drop(0),
        of::jump(0),
        of::ret(1),
        of::len(4, 1),
        of::ret(1),
    ];
    assert_eq!(idle(ins, &[3]), none);
    let branch = |one: Ins<VReg>, other: Ins<VReg>| {
        let ins = vec![
            of::drop(0),
            of::unless(1, 0),
            one,
            of::ret(3),
            other,
            of::ret(3),
        ];
        idle(ins, &[4])
    };
    assert_eq!(branch(of::mv(3, 1), of::mv(3, 2)), [0]);
    assert_eq!(branch(of::len(3, 1), of::mv(3, 2)), none);
    assert_eq!(branch(of::mv(3, 1), of::len(3, 2)), none);
    // A tail call to a function that is known gives up what it does not pass, but
    // by then it may have been written over.
    let steps = vec![of::drop(0).into(), of::enter(1, &[1])];
    let mut d = draft(2, 2, steps, &[]);
    let held = settle(&mut d).expect("a function that loads");
    assert_eq!(held.idle, [false, false]);
}

/// A drop in front of where a cell is taken apart is left out only when nothing
/// was read out of what it is of. That may hold the cell, and then its fields
/// would not move out.
#[test]
fn a_drop_of_what_may_hold_the_cell_stays_in_front_of_taking_it_apart() {
    let idle = |ins: Vec<Ins<VReg>>, labels: &[usize]| idle_steps(ins, labels).0;
    let none: [usize; 0] = [];
    let element = |dst: u32, src: u32| of::split(&[Some(dst)], None, src, 0);
    let field = |dst: u32, src: u32| Ins::Field {
        dst: Dst(VReg(dst)),
        src: Src(VReg(src)),
        at: FieldAt::new(0),
    };
    let opened = || of::open([Some(4), None], 3);
    let ins = vec![of::mv(3, 1), of::drop(0), opened(), of::ret(4)];
    assert_eq!(idle(ins, &[]), [1]);
    let read = field(3, 0);
    let ins = vec![read, of::drop(0), opened(), of::ret(4)];
    assert_eq!(idle(ins, &[]), none);
    // What is dropped after it is in front of the return alone.
    let ins = vec![read, opened(), of::drop(0), of::ret(4)];
    assert_eq!(idle(ins, &[]), [2]);
    // It may be where a jump goes.
    let ins = vec![read, of::drop(0), of::jump(0), opened(), of::ret(4)];
    assert_eq!(idle(ins, &[3]), none);
    for read in [of::find(3, [0, 1], 0), of::get(Some(3), [0, 1], 0)] {
        let ins = vec![read, of::drop(0), opened(), of::ret(4), of::ret(1)];
        assert_eq!(idle(ins, &[4]), none);
    }
    for read in [element(3, 0), of::uncons(Some(3), 2, 0, 0)] {
        let ins = vec![
            read,
            of::unless(0, 0),
            of::drop(0),
            opened(),
            of::ret(4),
            of::ret(1),
        ];
        assert_eq!(idle(ins, &[5]), none);
    }
}

/// Adding, removing and asking agree with a plain set, in any order.
#[test]
fn a_set_holds_what_was_added_and_not_removed() {
    let mut set = Set::new(50);
    let mut plain = std::collections::BTreeSet::new();
    let mut x = 7u32;
    for _ in 0..2000 {
        x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let v = VReg((x >> 8) % 50);
        match (x >> 24) % 40 {
            0 => {
                set.clear();
                plain.clear();
            }
            n if n < 20 => {
                set.add(v);
                plain.insert(v);
            }
            _ => {
                set.remove(v);
                plain.remove(&v);
            }
        }
        let mut items = set.items.clone();
        items.sort();
        assert_eq!(items, plain.iter().copied().collect::<Vec<_>>());
        assert!(
            (0..50)
                .map(VReg)
                .all(|v| (set.at[v.0 as usize] != 0) == plain.contains(&v))
        );
    }
    let before = set.items.len();
    set.add(VReg(50));
    assert_eq!(set.items.len(), before, "past the values there are");
}

/// The compiler gives up nothing on a way that only stops the run. So what is written there goes
/// over nothing that has a count and may be there, and what is written anywhere else may.
#[test]
fn what_may_be_there_in_front_of_a_stop_is_not_written_over() {
    let stop = || {
        Step::from(Ins::Bad {
            why: super::super::WhyId(0),
        })
    };
    // Those that value 3 clashes with, of three parameters, the last of which has no count.
    let clashes = |steps: Vec<Step>, labels: &[usize]| {
        let mut d = draft(5, 3, steps, labels);
        d.kinds[2] = Some(Makes::NoCell);
        let held = settle(&mut d).expect("it loads");
        let with = |(a, b): &(VReg, VReg)| match (*a, *b) {
            (VReg(3), other) | (other, VReg(3)) => Some(other.0),
            _ => None,
        };
        let mut all: Vec<u32> = held.clashes.iter().filter_map(with).collect();
        all.sort_unstable();
        all.dedup();
        all
    };
    let len = || Step::from(of::len(3, 0));
    let get = |miss| Step::from(of::get(Some(3), [0, 1], miss));
    assert_eq!(clashes(vec![len(), stop()], &[]), [0, 1]);
    assert_eq!(clashes(vec![len(), of::ret(3).into()], &[]), [0; 0]);
    assert_eq!(clashes(vec![len(), of::again(&[3, 3, 3])], &[]), [0; 0]);
    // A hit that stops, and a miss that does, which writes nothing.
    let hit = vec![get(0), stop(), of::ret(2).into()];
    assert_eq!(clashes(hit, &[2]), [0, 1]);
    let miss = vec![get(0), of::ret(3).into(), stop()];
    assert_eq!(clashes(miss, &[2]), [0; 0]);
    // Two ways that come together where the run stops, and where it does not.
    let meet = |end: Step| {
        let start = [of::unless(2, 0), of::len(3, 0), of::jump(1)].map(Step::from);
        let all = start.into_iter().chain([Step::from(of::len(4, 1)), end]);
        clashes(all.collect(), &[3, 4])
    };
    // Value 4 is written behind it, in the order they stand.
    assert_eq!(meet(stop()), [0, 1, 4]);
    assert_eq!(meet(of::ret(2).into()), [2]);
}
