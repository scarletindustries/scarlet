use super::super::alloc::allocate;
use super::super::ins::{AnyDst, Arg, Dead, IntSrc, On, Room, Src};
use super::super::layout::lay_out;
use super::super::live::settle;
use super::super::moves::expand;
use super::super::tests::programs::every_draft;
use super::super::tests::ran::{run_regs, run_values};
use super::super::tests::random::random_function;
use super::super::tests::{copy_of, draft, of};
use super::super::translate::TailTo;
use super::*;
use crate::frame::{MAX_SLOTS, MAX_VALUES, WINDOW};

/// How a test shows a step: its kind, the values it names, the ones it writes first, and its slot.
pub(super) fn shown(d: &Draft) -> Vec<String> {
    let name = |v: &VReg| match *v < d.brief {
        true => format!("{}", v.0),
        false => format!("t{}", v.0 - d.brief.0),
    };
    let show = |step: &Step| match step {
        Step::Ins(Ins::Spill { to, src, .. }) => format!("s{} = {}", to.0, name(&src.0)),
        Step::Ins(Ins::Unspill {
            dst, from, leaves, ..
        }) => {
            let lent = match leaves {
                Leaves::Nothing => "",
                Leaves::Value => " lent",
            };
            format!("{} = s{}{lent}", name(&dst.0), from.0)
        }
        Step::Ins(Ins::Jump { to }) => format!("Jump {}", d.labels[to.0 as usize]),
        step => {
            let kind = match step {
                Step::Ins(ins) => ins.op().name(),
                Step::End(_) => "End",
                Step::TailCall { .. } => "TailCall",
            };
            let mut line = kind.to_string();
            step.operands(&d.lists, &mut |v, _| {
                line += " ";
                line += &name(&v);
            });
            step.targets(&d.lists, &mut |Label(l)| {
                line += &format!(" -> {}", d.labels[l as usize]);
            });
            line
        }
    };
    d.steps.iter().map(show).collect()
}

/// `d` with no more than `room` in registers, when it needs slots for that.
fn spilled(d: &Draft, room: usize) -> Draft {
    spill(copy_of(d), room).expect("it can be spilled")
}

/// A push of `item` on the array `rest`, which the instruction takes.
fn push_on(dst: u32, rest: u32, item: u32) -> Ins<VReg> {
    Ins::ArrayPush {
        dst: Dst(VReg(dst)),
        src: Arg::moved(VReg(rest)),
        item: Arg::shared(VReg(item)),
        end: crate::array::End::Back,
    }
}

#[test]
fn a_function_with_room_is_as_it_was() {
    let steps = vec![of::push(2, 0, 1), of::drop(0), of::drop(1), of::ret(2)];
    let d = draft(3, 2, steps, &[]);
    for room in [3, 4, 254] {
        let same = spilled(&d, room);
        assert_eq!(shown(&same), shown(&d));
        assert_eq!((same.slots, same.values), (0, 3));
    }
}

/// One that an instruction only looks at is lent to it,
/// and one that it takes is taken.
#[test]
fn a_value_is_in_a_register_only_where_it_is_named() {
    let steps = vec![
        of::len(2, 0),
        of::len(3, 1),
        push_on(4, 0, 2),
        of::drop(1),
        of::drop(2),
        of::drop(3),
        of::ret(4),
    ];
    let d = draft(5, 2, steps, &[]);
    let all = [
        "s0 = 0",
        "s1 = 1",
        "t0 = s0 lent",
        "ArrayLen t1 t0",
        "s2 = t1",
        "t2 = s1 lent",
        "ArrayLen t3 t2",
        "s3 = t3",
        "t4 = s0",
        "t5 = s2 lent",
        "ArrayPush t6 t4 t5",
        "s4 = t6",
        "t7 = s3",
        "Drop t7",
        "t8 = s2",
        "Drop t8",
        "t9 = s1",
        "Drop t9",
        "t10 = s4",
        "Ret t10",
    ];
    let none = spilled(&d, 0);
    assert_eq!(shown(&none), all);
    assert_eq!(none.slots, 5);
    // A lent one is lent by its kind too, and the others are what they were.
    let kind = |t: u32| none.kinds[(none.brief.0 + t) as usize];
    assert_eq!(kind(0), Some(Makes::Lent));
    assert_eq!(kind(4), Some(Makes::Any));
    // With room for three, one that is not named where there are four goes. What ends in front of
    // the return is turned round.
    let few = [
        "s0 = 1",
        "ArrayLen 2 0",
        "t0 = s0 lent",
        "ArrayLen 3 t0",
        "ArrayPush 4 0 2",
        "Drop 3",
        "Drop 2",
        "t1 = s0",
        "Drop t1",
        "Ret 4",
    ];
    assert_eq!(shown(&spilled(&d, 3)), few);
    assert_eq!(shown(&spilled(&d, 4)), shown(&d));
}

/// What has no count is copied out of its slot, and so is what is lent to the frame.
#[test]
fn what_has_no_count_stays_in_its_slot() {
    let steps = vec![push_on(2, 0, 1), push_on(3, 0, 1), of::drop(2), of::ret(3)];
    let mut d = draft(4, 2, steps, &[]);
    d.kinds[0] = Some(Makes::NoCell);
    d.kinds[1] = Some(Makes::Lent);
    let want = [
        "s0 = 0",
        "s1 = 1",
        "t0 = s0 lent",
        "t1 = s1 lent",
        "ArrayPush t2 t0 t1",
        "s2 = t2",
        "t3 = s0 lent",
        "t4 = s1 lent",
        "ArrayPush t5 t3 t4",
        "s3 = t5",
        "t6 = s2",
        "Drop t6",
        "t7 = s3",
        "Ret t7",
    ];
    let spilled = spilled(&d, 0);
    assert_eq!(shown(&spilled), want);
    assert_eq!(spilled.kinds[4 + 1], Some(Makes::Lent));
    assert_eq!(spilled.kinds[4], Some(Makes::NoCell));
    // What it closes when it ends is the same.
    assert_eq!(spilled.closes_nothing[4..7], [false; 3]);
    d.closes_nothing[1] = true;
    let closes = spill(d, 0).expect("it can be spilled").closes_nothing;
    assert_eq!(closes[4..8], [false, true, false, false]);
}

/// One that is named twice by one instruction is in one register for it, and is taken there when
/// either takes it.
#[test]
fn one_instruction_names_a_value_by_one_register() {
    let both = Ins::ArrayPush {
        dst: Dst(VReg(1)),
        src: Arg::moved(VReg(0)),
        item: Arg::shared(VReg(0)),
        end: crate::array::End::Back,
    };
    let d = draft(3, 1, vec![of::constant(2), both, of::ret(1)], &[]);
    let want = [
        "s0 = 0",
        "Const 2",
        "t0 = s0",
        "ArrayPush t1 t0 t0",
        "s1 = t1",
        "t2 = s1",
        "Ret t2",
    ];
    assert_eq!(shown(&spilled(&d, 0)), want);
}

/// What a probe takes on a hit alone goes back to its slot on the way to the miss. Nothing comes
/// to that from in front, and what did goes over it.
#[test]
fn what_is_not_taken_on_a_way_goes_back_on_that() {
    let apart = |tail, src, miss| Ins::ArrayUncons {
        head: super::super::ins::MaybeHit::new(None),
        tail: super::super::ins::Hit(VReg(tail)),
        src: Arg::moved(VReg(src)),
        miss: Label(miss),
    };
    let d = draft(2, 1, vec![apart(1, 0, 0), of::ret(1), of::ret(0)], &[2]);
    let want = [
        "s0 = 0",
        "t0 = s0",
        "ArrayUncons t1 t0 -> 6",
        "s1 = t1",
        "t2 = s1",
        "Ret t2",
        "s0 = t0",
        "Jump 8",
        "t3 = s0",
        "Ret t3",
    ];
    assert_eq!(shown(&spilled(&d, 0)), want);
    // Here the step in front of the miss goes on to it.
    let steps = vec![apart(1, 0, 0), of::drop(1), of::constant(0), of::ret(0)];
    let d = draft(2, 1, steps, &[3]);
    let got = shown(&spilled(&d, 0));
    let want = [
        "s0 = t3", "Jump 11", "s0 = t0", "Jump 11", "t4 = s0", "Ret t4",
    ];
    assert_eq!(got[got.len() - 6..], want);
    assert!(got.contains(&"ArrayUncons t1 t0 -> 9".to_string()));
}

/// An Int that ends where a test goes on, or where it jumps, is in its slot on the other way.
#[test]
fn an_int_that_ends_on_one_way_is_there_on_the_other() {
    let test = |on| Ins::JumpUnlessIntLt {
        a: IntSrc {
            reg: VReg(0),
            ends: on,
        },
        b: IntSrc::kept(VReg(1)),
        to: Label(0),
    };
    let f = |on| {
        let steps = vec![of::constant(2), test(on), of::ret(1), of::ret(1)];
        shown(&spilled(&draft(3, 2, steps, &[3]), 0))
    };
    let lent = ["t0 = s0 lent", "t1 = s1 lent", "JumpUnlessIntLt t0 t1 -> 8"];
    assert_eq!(f(None)[3..6], lent);
    let taken = ["t0 = s0", "t1 = s1 lent", "JumpUnlessIntLt t0 t1 -> 8"];
    assert_eq!(f(Some(On::Every))[3..6], taken);
    let next = f(Some(On::Next));
    assert_eq!(next[6..10], ["t2 = s1", "Ret t2", "s0 = t0", "Jump 10"]);
    let jumping = f(Some(On::Jumping));
    assert_eq!(
        jumping[5..8],
        ["JumpUnlessIntLt t0 t1 -> 9", "s0 = t0", "t2 = s1"]
    );
}

/// A step that ends a value and a tail call are by other values too, and the lists of an
/// instruction are its own.
#[test]
fn every_kind_of_step_is_renamed() {
    let mut d = draft(4, 4, Vec::<Step>::new(), &[]);
    let args = [1, 2, 1].map(|v| Arg::shared(VReg(v)));
    d.lists.args.push(Box::new(args));
    d.lists.regs.push(Box::new([3, 0].map(VReg)));
    d.steps = vec![
        Step::Ins(Ins::ArrayExtend {
            dst: Dst(VReg(0)),
            src: Arg::moved(VReg(0)),
            items: super::super::ArgList(0),
            end: crate::array::End::Front,
        }),
        Step::Ins(Ins::ConcatWide {
            dst: AnyDst::fresh(VReg(3)),
            parts: super::super::LookList(0),
        }),
        Step::End(VReg(2)),
        Step::TailCall {
            to: TailTo::Own,
            args: [3, 0, 1, 1].map(VReg).into(),
        },
    ];
    let got = shown(&spilled(&d, 0));
    assert!(
        got.contains(&"ArrayExtend t0 t0 t1 t2 t1".to_string()),
        "{got:?}"
    );
    assert!(got.contains(&"ConcatWide t4 t4 t3".to_string()), "{got:?}");
    assert!(got.contains(&"End t5".to_string()), "{got:?}");
    assert!(got.contains(&"TailCall t8 t6 t7 t7".to_string()), "{got:?}");
}

/// Two values have one slot when one is over where the other is made, but not on a way that stops,
/// where what was held is held still.
#[test]
fn a_slot_is_used_again_when_its_value_is_over() {
    let steps = vec![
        of::constant(1),
        of::len(2, 1),
        of::drop(1),
        of::constant(3),
        of::len(4, 3),
        of::drop(3),
        of::ret(4),
    ];
    let d = draft(5, 0, steps, &[]);
    assert_eq!(spilled(&d, 0).slots, 2);
    let stops = Ins::Bad {
        why: super::super::WhyId(0),
    };
    let steps = vec![
        of::unless(0, 0),
        of::drop(1),
        of::ret(0),
        of::constant(2),
        of::len(3, 2),
        of::len(4, 3),
        stops,
    ];
    let d = draft(5, 2, steps, &[3]);
    let spilled = spilled(&d, 0);
    assert_eq!(spilled.slots, 4);
    let want = [false, false, false, true, true, true, true];
    assert_eq!(doomed(&d), Ok(want.to_vec()));
}

/// What is in a register only around one instruction is not there where the run stops, so what is
/// made on the way there may have that register.
#[test]
fn a_way_that_stops_holds_no_more_than_is_there() {
    let n = 250;
    let mut d = draft(n + 20, 1, Vec::<Step>::new(), &[0]);
    let args = (1..=n).map(|v| Arg::moved(VReg(v)));
    d.lists.args.push(args.collect());
    let call = Ins::CallValueWide {
        dst: Dst(VReg(n + 1)),
        callee: Arg::shared(VReg(0)),
        own: OwnRoom::ALL,
        args: super::super::ArgList(0),
    };
    let mut steps: Vec<Step> = (1..=n).map(|v| of::len(v, 0).into()).collect();
    steps.push(call.into());
    steps.push(of::unless(0, 0).into());
    steps.push(of::drop(n + 1).into());
    steps.push(of::ret(0).into());
    d.labels = vec![steps.len()];
    steps.extend((n + 2..n + 18).map(|v| Step::from(of::len(v, 0))));
    let why = super::super::WhyId(0);
    steps.push(Ins::Bad { why }.into());
    d.steps = steps;
    let mut d = spill(d, 0).expect("it can be spilled");
    let held = settle(&mut d).expect("it fits");
    assert!(allocate(d, &held).is_ok());
}

/// Nor is a parameter that goes to its slot where the function starts.
#[test]
fn a_parameter_in_a_slot_is_not_there_on_a_way_that_stops() {
    let n = 250;
    let mut steps: Vec<Step> = vec![of::unless(0, 0).into()];
    steps.extend((1..n).map(|v| Step::from(of::drop(v))));
    steps.push(of::ret(0).into());
    let stops = steps.len();
    steps.extend((n..n + 20).map(|v| Step::from(of::len(v, 0))));
    let why = super::super::WhyId(0);
    steps.push(Ins::Bad { why }.into());
    let mut d = spill(draft(n + 20, n, steps, &[stops]), 0).expect("it can be spilled");
    let held = settle(&mut d).expect("it fits");
    assert!(allocate(d, &held).is_ok());
}

/// A case of a constructor with no fields says that its value is no cell, in a slot as elsewhere.
#[test]
fn a_case_for_no_fields_is_of_the_slot() {
    let mut d = draft(2, 2, vec![of::unless(0, 0), of::ret(0), of::ret(1)], &[2]);
    d.words = vec![(Label(0), VReg(0))];
    let spilled = spilled(&d, 0);
    assert_eq!(spilled.slot_words, [Label(0)]);
    // No register is taken for one that holds no cell.
    assert_eq!(spilled.words, []);
}

/// What goes to many places gives nothing away, so there is no way round to one of them.
#[test]
fn a_switch_that_gave_a_value_away_is_refused() {
    let test = Ins::JumpUnlessIntLt {
        a: IntSrc {
            reg: VReg(0),
            ends: Some(On::Next),
        },
        b: IntSrc::kept(VReg(1)),
        to: Label(0),
    };
    let d = draft(2, 2, vec![test, of::ret(1), of::ret(1)], &[2]);
    let mut rewrite = Rewrite::new(d, vec![Some(Slot(0)), Some(Slot(1))], 2);
    let named = rewrite.named(&Step::Ins(test)).expect("two");
    rewrite.draft.lists.tables = vec![Label(0), Label(0)];
    let table = super::super::ins::Table { first: 0, last: 1 };
    let switch = Step::Ins(Ins::Switch {
        src: Src(VReg(0)),
        table,
    });
    let got = rewrite.detour(&switch, &named);
    assert_eq!(got, Err(Unfit::Broken(Broken::NoPlace)));
}

#[test]
fn a_function_has_no_more_slots_than_a_frame() {
    let holding = |n: u32| {
        let mut steps: Vec<_> = (0..n).map(of::constant).collect();
        steps.extend((0..n).map(|v| Ins::Drop { reg: Dead(VReg(v)) }));
        steps.push(of::constant(n));
        steps.push(of::ret(n));
        draft(n + 1, 0, steps, &[])
    };
    let fits = |n: u32| {
        let mut d = spill(holding(n), 0)?;
        assert_eq!(d.slots, n as usize);
        let held = settle(&mut d)?;
        allocate(d, &held).map(|f| f.own)
    };
    let most = u32::try_from(MAX_SLOTS).expect("a few");
    assert_eq!(fits(most), Ok(Room(u16::MAX)));
    let many = Err(Unfit::TooMany(Limit::Values));
    assert_eq!(fits(most + 1), many);
    assert_eq!(fits(u32::from(u16::MAX) + 10), many);
}

/// A long function that holds thousands of values makes no more clashes than it is long and a frame
/// has registers.
#[test]
fn a_function_that_holds_much_is_gone_over_once() {
    let holding = |n: u32| {
        let mut steps: Vec<_> = (0..n).map(of::constant).collect();
        steps.extend((0..n).map(|v| Ins::Drop { reg: Dead(VReg(v)) }));
        steps.push(of::constant(n));
        steps.push(of::ret(n));
        draft(n + 1, 0, steps, &[])
    };
    let clashes = |n: u32| {
        let mut d = spill(holding(n), MAX_VALUES).expect("it can be spilled");
        settle(&mut d).expect("it fits").clashes.len()
    };
    let (one, four) = (clashes(2000), clashes(8000));
    assert!(four < 5 * one, "{one} {four}");
}

/// Check that `d` does over registers and slots what it does over values, with `room`. Gives
/// whether it fits.
fn check(d: &Draft, room: usize, what: &str) -> bool {
    let spilled = spill(copy_of(d), room);
    let mut spilled = spilled.unwrap_or_else(|why| panic!("{what}: {why:?}"));
    let slots = spilled.slots;
    let held = match settle(&mut spilled) {
        Ok(held) => held,
        Err(Unfit::TooMany(_)) if room > 0 => return false,
        Err(why) => panic!("{what}: {why:?}"),
    };
    let misses = std::mem::take(&mut spilled.misses);
    let body = match allocate(spilled, &held) {
        Ok(assigned) => expand(assigned).unwrap_or_else(|why| panic!("{what}: {why:?}")),
        Err(Unfit::TooMany(_)) if room > 0 => return false,
        Err(why) => panic!("{what}: {why:?}"),
    };
    assert!(slots == 0 || body.own.len() == WINDOW + slots, "{what}");
    let mut want = run_values(d);
    let got = run_regs(&body, &d.words).unwrap_or_else(|wrong| panic!("{what}: {wrong}"));
    // A callee's arguments are not told from the number that follow it.
    for (w, g) in want.iter_mut().zip(&got) {
        if w.0 == 't' && g.1.len() > w.1.len() && g.1.starts_with(&w.1) {
            w.1.clone_from(&g.1);
        }
    }
    assert_eq!(want, got, "{what}");
    lay_out(body, &misses).unwrap_or_else(|why| panic!("{what}: {why:?}"));
    true
}

/// Every function of every program in the repository, and functions made at random, do over
/// registers and slots what they do over values, however few of the values are in registers.
#[test]
fn every_function_does_with_slots_what_it_does_without() {
    let mut fit = 0;
    let mut functions = 0;
    every_draft(&mut |d, what| {
        functions += 1;
        let room = [0, 7][functions % 2];
        fit += usize::from(check(&d, room, &format!("{what} in {room}")));
        true
    });
    assert!(fit > 3000, "{fit}");
    let mut with_slots = 0;
    for seed in 0..1500u64 {
        let steps = 3 + usize::try_from(seed % 60).expect("small");
        let params = 1 + u32::try_from(seed % 11).expect("small");
        let d = random_function(seed + 480_000, params, steps);
        for room in [0, 2, 9] {
            let what = format!("seed {seed} in {room}");
            assert!(check(&d, room, &what), "{what}");
            with_slots += usize::from(spilled(&d, room).slots > 0);
        }
    }
    assert!(with_slots > 3500, "{with_slots}");
}

#[test]
fn a_draft_whose_jump_has_no_place_is_refused() {
    let mut d = draft(1, 1, vec![of::jump(0), of::ret(0)], &[1]);
    d.labels = vec![7];
    assert_eq!(spill(d, 0).err(), Some(Unfit::Broken(Broken::NoPlace)));
}
