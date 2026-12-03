use super::super::super::tests::programs::every_draft;
use super::super::super::tests::random::{Random, random_function};
use super::super::super::tests::{copy_of, draft, of, same_step};
use super::super::spill;
use super::super::tests::shown;
use super::*;

/// `d` with its runs of `Drop`s shared.
fn shared(d: &Draft) -> Draft {
    let mut d = copy_of(d);
    share(&mut d).expect("every label has a place");
    d
}

/// What ends in front of a return ends in the order that a return gives it up in. What a jump goes
/// past, and what ends elsewhere, is as the compiler has it.
#[test]
fn what_ends_at_a_return_ends_last_made_first() {
    let drops = |d: &Draft| {
        let of = |step: &Step| match step {
            Step::Ins(Ins::Drop { reg }) => Some(reg.0.0),
            Step::Ins(_) | Step::End(_) | Step::TailCall { .. } => None,
        };
        d.steps.iter().filter_map(of).collect::<Vec<_>>()
    };
    let run = |steps: Vec<Ins<VReg>>, labels: &[usize]| {
        let mut d = draft(6, 6, steps, labels);
        assert_eq!(last_made_first(&mut d), Ok(()));
        drops(&d)
    };
    let (one, two, three) = (of::drop(1), of::drop(2), of::drop(3));
    assert_eq!(run(vec![one, two, three, of::ret(0)], &[]), [3, 2, 1]);
    assert_eq!(run(vec![one, two, three, of::leave(0)], &[]), [3, 2, 1]);
    let between = vec![one, two, of::len(5, 0), three, of::drop(4), of::ret(5)];
    assert_eq!(run(between, &[]), [1, 2, 4, 3]);
    let brief = vec![one, two, of::constant(5), three, of::drop(4), of::ret(5)];
    assert_eq!(run(brief, &[]), [2, 1, 4, 3]);
    let after = vec![
        one,
        two,
        of::unless(0, 0),
        of::ret(0),
        three,
        of::drop(4),
        of::ret(0),
    ];
    assert_eq!(run(after, &[4]), [2, 1, 4, 3]);
    let calls = vec![
        one,
        two,
        of::unless(0, 0),
        of::ret(0),
        of::len(5, 0),
        of::ret(5),
    ];
    assert_eq!(run(calls, &[4]), [1, 2]);
    let later = vec![one, two, of::jump(0), three, of::len(5, 0), of::ret(5)];
    assert_eq!(run(later, &[4]), [1, 2, 3]);
    let more = vec![one, two, of::constant(4), three, of::len(5, 0), of::ret(5)];
    assert_eq!(run(more, &[]), [1, 2, 3]);
    let tail: Vec<Step> = vec![one.into(), two.into(), of::enter(3, &[0])];
    let mut tail = draft(6, 6, tail, &[]);
    assert_eq!(last_made_first(&mut tail), Ok(()));
    assert_eq!(drops(&tail), [1, 2]);
    let landing = vec![one, two, three, of::ret(0)];
    assert_eq!(run(landing.clone(), &[1]), [1, 3, 2]);
    assert_eq!(run(landing.clone(), &[3]), [1, 2, 3]);
    assert_eq!(run(landing, &[0]), [3, 2, 1]);
    let jumps = vec![one, two, of::jump(0), three, of::drop(4), of::ret(0)];
    assert_eq!(run(jumps, &[3]), [2, 1, 4, 3]);
    // One that has no slots is not changed.
    let d = draft(4, 4, vec![one, two, three, of::ret(0)], &[]);
    assert_eq!(drops(&spill(d, 9).expect("it fits")), [1, 2, 3]);
}

/// Anywhere else what closes nothing comes behind what may close a handle, the last made first, and
/// those that may stay as they are.
#[test]
fn what_closes_nothing_ends_last_made_first() {
    let ends = |v: u32| Step::End(VReg(v));
    let mut steps: Vec<Step> = vec![ends(1), of::drop(2).into(), ends(4), of::drop(3).into()];
    steps.extend([of::drop(5).into(), ends(6)]);
    let shows = |steps: &[Step], returns: bool| {
        let mut steps: Vec<Step> = steps.iter().map(same_step).collect();
        if !returns {
            steps.push(of::len(7, 0).into());
        }
        steps.push(of::ret(0).into());
        let mut d = draft(8, 7, steps, &[]);
        for closes_nothing in [1, 4, 5, 6] {
            d.closes_nothing[closes_nothing] = true;
        }
        assert_eq!(last_made_first(&mut d), Ok(()));
        d.steps.iter().map_while(ended).collect::<Vec<_>>()
    };
    let in_order = |all: &[u32]| all.iter().map(|v| VReg(*v)).collect::<Vec<_>>();
    assert_eq!(shows(&steps, false), in_order(&[2, 3, 6, 5, 4, 1]));
    assert_eq!(shows(&steps, true), in_order(&[6, 5, 3, 4, 2, 1]));
}

/// What one way gives up and then goes on with, another does not have to.
#[test]
fn a_run_goes_on_at_the_rest_of_another() {
    let drops = |all: &[u32]| all.iter().map(|v| of::drop(*v)).collect::<Vec<_>>();
    let mut steps = vec![of::unless(0, 0), of::unless(0, 1), of::ret(0)];
    // Two ways that go on at the end, and the last has the first of what both give up.
    steps.extend(drops(&[5, 3, 2, 1]));
    steps.push(of::jump(2));
    steps.extend(drops(&[4, 3, 2, 1]));
    steps.push(of::len(6, 0));
    steps.push(of::ret(6));
    let d = draft(7, 6, steps, &[3, 8, 12]);
    let want = [
        "JumpIfFalse 0 -> 3",
        "JumpIfFalse 0 -> 5",
        "Ret 0",
        "Drop 5",
        "Jump 6",
        "Drop 4",
        "Drop 3",
        "Drop 2",
        "Drop 1",
        "ArrayLen 6 0",
        "Ret 6",
    ];
    assert_eq!(shown(&shared(&d)), want);
    // It is done once.
    assert_eq!(shown(&shared(&shared(&d))), want);
}

/// A label in a run that goes is where the run goes on, and so is one at a run that nothing is left
/// of. The way that comes there from in front jumps.
#[test]
fn a_label_in_a_run_goes_with_it() {
    let (one, two) = (of::drop(1), of::drop(2));
    let steps = vec![
        of::unless(0, 0),
        of::unless(0, 1),
        of::ret(0),
        two,
        one,
        of::jump(2),
        two,
        one,
        of::constant(3),
        of::ret(3),
    ];
    // The second label is in the middle of the first run.
    let d = draft(4, 3, steps.clone(), &[3, 4, 8]);
    let want = [
        "JumpIfFalse 0 -> 3",
        "JumpIfFalse 0 -> 4",
        "Ret 0",
        "Drop 2",
        "Drop 1",
        "Const 3",
        "Ret 3",
    ];
    assert_eq!(shown(&shared(&d)), want);
    // The step in front goes on to the run.
    let mut steps = steps;
    steps[2] = of::constant(3);
    let d = draft(4, 3, steps, &[3, 4, 8]);
    let mut want = want.map(str::to_string).to_vec();
    want[0] = "JumpIfFalse 0 -> 4".to_string();
    want[1] = "JumpIfFalse 0 -> 5".to_string();
    want[2] = "Const 3".to_string();
    want.insert(3, "Jump 4".to_string());
    assert_eq!(shown(&shared(&d)), want);
}

/// Two that end in the same, and go on elsewhere, are two.
#[test]
fn runs_that_go_on_elsewhere_are_not_shared() {
    let (one, two) = (of::drop(1), of::drop(2));
    let steps = vec![
        of::unless(0, 0),
        two,
        one,
        of::jump(1),
        two,
        one,
        of::len(3, 0),
        of::ret(0),
    ];
    let d = draft(4, 3, steps, &[4, 7]);
    assert_eq!(shown(&shared(&d)), shown(&d));
    // Nor is a `Drop` of another value in front.
    let steps = vec![
        of::unless(0, 0),
        one,
        two,
        of::jump(1),
        two,
        one,
        of::ret(0),
    ];
    let d = draft(4, 3, steps, &[4, 6]);
    assert_eq!(shown(&shared(&d)), shown(&d));
}

#[test]
fn a_jump_that_does_not_go_on_is_refused() {
    for to in [0, 9] {
        let mut d = draft(2, 2, vec![of::drop(1), of::jump(0), of::ret(0)], &[2]);
        d.labels = vec![to];
        assert_eq!(share(&mut d), Err(Unfit::Broken(Broken::NoPlace)));
    }
}

/// What a way through `d` does, but for its jumps. Where a step may jump `seed` says whether it does.
fn way(d: &Draft, seed: u64) -> Vec<String> {
    let (mut at, mut random) = (0, Random(seed + 1));
    let mut done = Vec::new();
    loop {
        let step = &d.steps[at];
        let mut to = Vec::new();
        step.targets(&d.lists, &mut |Label(l)| to.push(d.labels[l as usize]));
        if !matches!(step, Step::Ins(Ins::Jump { .. })) {
            let mut line = match step {
                step if ended(step).is_some() => "End".to_string(),
                Step::Ins(ins) => ins.op().name().to_string(),
                Step::End(_) => unreachable!("it ends a value"),
                Step::TailCall { .. } => "TailCall".to_string(),
            };
            step.operands(&d.lists, &mut |v, _| line += &format!(" {}", v.0));
            done.push(line);
        }
        let mut ways = to;
        ways.extend(step.falls_through().then_some(at + 1));
        match ways.len() {
            0 => return done,
            1 => at = ways[0],
            n => at = ways[random.below(n)],
        }
    }
}

/// Every way through a function does the same, in the same order, with its runs shared. With them
/// put in order first each run gives up the same, and those that may close a handle as they were
/// unless a return comes soon.
#[test]
fn every_way_gives_up_what_it_did() {
    let (mut fewer, mut functions) = (0, 0);
    let mut check = |d: &Draft, what: &str| {
        functions += 1;
        let once = shared(d);
        fewer += d.steps.len() - once.steps.len();
        let mut turned = copy_of(d);
        last_made_first(&mut turned).expect("every label has a place");
        let both = shared(&turned);
        fewer += turned.steps.len() - both.steps.len();
        for seed in 0..24 {
            assert_eq!(way(d, seed), way(&once, seed), "{what} {seed}");
            assert_eq!(way(&turned, seed), way(&both, seed), "{what} {seed}");
            let sorted = |d: &Draft| {
                let mut all = way(d, seed);
                let ends = |line: &String| line.starts_with("End");
                let runs = all.chunk_by_mut(|a, b| ends(a) && ends(b));
                runs.for_each(<[String]>::sort);
                all
            };
            assert_eq!(sorted(d), sorted(&turned), "{what} {seed}");
        }
    };
    every_draft(&mut |d, what| {
        check(&d, what);
        true
    });
    for seed in 0..600u64 {
        let d = random_function(
            seed + 470_000,
            4,
            8 + usize::try_from(seed % 60).expect("a few"),
        );
        check(&d, &format!("seed {seed}"));
    }
    assert!(functions > 3000 && fewer > 200, "{functions} {fewer}");
}

/// A ladder of `n` tests, each of which gives up one thing more where it fails, is as long as `n`
/// and not as its square.
#[test]
fn a_ladder_of_tests_is_as_long_as_its_tests() {
    let ladder = |n: u32| {
        let mut steps: Vec<Step> = Vec::new();
        let mut labels = Vec::new();
        for v in 0..n {
            steps.push(of::len(v + 1, 0).into());
            steps.push(of::unless(v + 1, v).into());
        }
        steps.extend((0..=n).map(|v| Step::from(of::drop(v))));
        steps.push(of::jump(n).into());
        for v in (0..n).rev() {
            labels.push(steps.len());
            steps.extend((0..=v + 1).map(|v| Step::from(of::drop(v))));
            steps.push(of::jump(n).into());
        }
        labels.reverse();
        labels.push(steps.len());
        steps.push(of::constant(n + 1).into());
        steps.push(of::ret(n + 1).into());
        let mut d = draft(n + 2, 1, steps, &labels);
        d.closes_nothing.fill(true);
        let spilled = spill(d, 10).expect("it can be spilled");
        (spilled.steps.len(), spilled.slots)
    };
    let (small, large) = (ladder(100), ladder(400));
    assert!(large.0 < 5 * small.0, "{small:?} {large:?}");
    assert!(large.1 > 380, "{large:?}");
}
