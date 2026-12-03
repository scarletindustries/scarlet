use super::super::super::ins::Makes;
use super::super::super::tests::programs::every_draft;
use super::super::super::tests::random::random_function;
use super::super::super::tests::{copy_of, draft, of};
use super::super::{spans, spill};
use super::*;

/// What `d` holds in front of each step and behind it, whichever is more, with what the step names.
fn held(d: &Draft) -> Vec<usize> {
    use std::collections::BTreeSet;
    let mut at_step: Vec<BTreeSet<VReg>> = vec![BTreeSet::new(); d.steps.len() + 1];
    let mut most = vec![0; d.steps.len()];
    for (at, step) in d.steps.iter().enumerate().rev() {
        let mut held = BTreeSet::new();
        if step.falls_through() {
            held.extend(at_step[at + 1].iter().copied());
        }
        let mut there = BTreeSet::new();
        step.targets(&d.lists, &mut |Label(l)| {
            there.extend(at_step[d.labels[l as usize]].iter().copied());
        });
        held.extend(there.iter().copied());
        let mut behind = held.clone();
        step.operands(&d.lists, &mut |v, role| {
            if role.writes() {
                behind.insert(v);
                let on_hit = matches!(role, Role::WriteOnHit { .. });
                if !(on_hit && there.contains(&v)) {
                    held.remove(&v);
                }
            }
        });
        step.operands(&d.lists, &mut |v, role| {
            if !role.writes() {
                held.insert(v);
            }
        });
        most[at] = held.len().max(behind.len());
        at_step[at] = held;
    }
    most
}

/// Which of its values go to slots.
fn chosen(d: &Draft, room: usize) -> Vec<u32> {
    let spans = spans(d);
    let crowded = crowded(d, &spans, room).expect("every label has a place");
    let all = choose(d, &spans, &crowded, room).expect("every label has a place");
    let all = (0..).zip(all).filter(|(_, goes)| *goes);
    all.map(|(v, _)| v).collect()
}

/// A step is crowded where more is held than there is room for, over every function of every
/// program and over some made at random. A value that a join gets on several ways was made first on
/// one of them alone, so a few steps of a function with one may be missed.
#[test]
fn what_is_crowded_is_known_of_each_step() {
    let (mut seen, mut missed) = ([0; 2], 0);
    let mut check = |d: &Draft, what: &str| {
        let most = held(d);
        let mut written = std::collections::BTreeSet::new();
        let mut twice = false;
        for step in &d.steps {
            step.operands(&d.lists, &mut |v, role| {
                twice |= role.writes() && !written.insert(v);
            });
        }
        for room in [1, 3, 6, 12] {
            let found = crowded(d, &spans(d), room).expect("every label has a place");
            for (at, (found, most)) in found.iter().zip(&most).enumerate() {
                seen[usize::from(*found)] += 1;
                if twice && !found && *most > room {
                    missed += 1;
                    continue;
                }
                assert_eq!(*found, *most > room, "{what}: {most} at {at} in {room}");
            }
            let any = is_crowded(d, room).expect("every label has a place");
            let want = most.iter().any(|most| *most > room);
            assert_eq!(any, want, "{what} in {room}");
        }
    };
    every_draft(&mut |d, what| {
        check(&d, what);
        true
    });
    for seed in 0..400u64 {
        let d = random_function(seed + 460_000, 5, 40);
        check(&d, &format!("seed {seed}"));
    }
    assert!(seen[0] > 100_000 && seen[1] > 100_000, "{seen:?}");
    assert!(missed * 100 < seen[1], "{missed} {seen:?}");
}

/// No more is held in registers than there is room for, but for what one step names and takes on
/// one way alone.
#[test]
fn no_more_is_held_in_registers_than_there_is_room_for() {
    let check = |d: &Draft, room: usize, what: &str| {
        let names = |step: &Step| {
            let mut names = 0;
            step.operands(&d.lists, &mut |_, _| names += 1);
            names
        };
        let widest = d.steps.iter().map(names).max().unwrap_or(0);
        let widest = widest.max(d.params.len());
        let spilled = spill(copy_of(d), room).expect("it can be spilled");
        for (at, most) in held(&spilled).iter().enumerate() {
            assert!(
                *most <= room.max(widest) + 4,
                "{what}: {most} at {at} in {room}"
            );
        }
    };
    every_draft(&mut |d, what| {
        [5, 12, 30].iter().for_each(|room| check(&d, *room, what));
        true
    });
    for seed in 0..200u64 {
        let d = random_function(seed + 490_000, 5, 60);
        [4, 9, 14]
            .iter()
            .for_each(|room| check(&d, *room, &format!("seed {seed}")));
    }
}

/// A function that turns by a short way and holds much on another. `named` is how often what it
/// holds there is.
fn one_wide_way(named: usize) -> Draft {
    let (x, y) = (0, 1);
    let mut steps: Vec<Step> = vec![of::unless(x, 0).into()];
    let wide = 2..12;
    steps.extend(wide.clone().map(|v| Step::from(of::len(v, y))));
    for _ in 1..named {
        steps.extend(wide.clone().map(|v| Step::from(of::add(12, v, v))));
    }
    steps.push(of::len(13, x).into());
    steps.push(of::len(14, y).into());
    steps.push(of::ret(14).into());
    let turns = steps.len();
    steps.push(of::len(15, y).into());
    steps.push(of::again(&[15, y]));
    draft(16, 2, steps, &[turns])
}

/// Where one way is crowded what it holds goes to slots, and not what another way names too, however
/// often the first names it.
#[test]
fn a_way_with_room_pays_for_no_other() {
    for named in [2, 3, 9] {
        let d = one_wide_way(named);
        let goes = chosen(&d, 8);
        assert!(goes.len() > 2, "{goes:?}");
        assert!(
            goes.iter().all(|v| (2..12).contains(v)),
            "{named}: {goes:?}"
        );
    }
    // With no room for anything both go.
    assert!(chosen(&one_wide_way(3), 0).contains(&1));
}

/// Of those on one way it is the ones that are named the least for how long they are held.
#[test]
fn what_is_named_often_stays() {
    let (often, seldom) = (0, 1);
    let mut steps: Vec<Step> = (2..10).map(|v| of::len(v, often).into()).collect();
    steps.extend((2..10).map(|v| Step::from(of::drop(v))));
    steps.push(of::drop(often).into());
    steps.push(of::ret(seldom).into());
    let d = draft(10, 2, steps, &[]);
    assert_eq!(chosen(&d, 9), [seldom]);
    let two = chosen(&d, 8);
    assert!(
        two.len() == 2 && two.contains(&seldom) && !two.contains(&often),
        "{two:?}"
    );
    assert_eq!(chosen(&d, 10), [0; 0]);
}

/// One that only one step names goes to no slot.
#[test]
fn what_one_step_names_has_no_slot() {
    let steps = vec![of::constant(1), of::len(2, 0), of::ret(0)];
    assert_eq!(chosen(&draft(3, 1, steps, &[]), 0), [0]);
}

/// A parameter that goes to a slot goes there where the function starts, which is a move on every
/// way. So one that only the wide way names stays too.
#[test]
fn a_parameter_costs_a_move_where_it_starts() {
    let mut d = one_wide_way(2);
    let z = d.values;
    d.values += 1;
    d.params.push(VReg(z));
    d.kinds.push(Some(Makes::NoCell));
    d.closes_nothing.push(false);
    let last = d.labels[0] - 2;
    d.steps[last] = of::len(14, z).into();
    let goes = chosen(&d, 8);
    assert!(goes.len() > 2 && !goes.contains(&z), "{goes:?}");
}

/// What a probe writes where it hits, and is held where it misses, is held in front of it.
#[test]
fn what_a_miss_holds_is_held_in_front() {
    let steps = vec![
        of::constant(1),
        of::uncons(None, 1, 0, 0),
        of::ret(1),
        of::ret(1),
    ];
    let d = draft(2, 1, steps, &[3]);
    assert_eq!(held(&d), [2, 2, 1, 1]);
    let found = crowded(&d, &spans(&d), 1).expect("every label has a place");
    assert_eq!(found, [true, true, false, false]);
}

/// A value that a step names, and how it does.
fn looks(all: &[u32]) -> Vec<(VReg, Role)> {
    all.iter().map(|v| (VReg(*v), Role::Look)).collect()
}

/// What one step names twice is in one register, and what it names does not go.
#[test]
fn what_is_named_here_is_in_a_register_once() {
    let d = draft(5, 5, vec![of::ret(0)], &[]);
    let rank: Vec<u32> = (0..5).collect();
    let walk = |held: &[u32]| {
        let mut walk = Walk::new(&d, 3, &rank);
        walk.chooses = true;
        held.iter().for_each(|v| walk.held.add(VReg(*v)));
        walk
    };
    let reads = |role: Role| !role.writes();
    let mut one = walk(&[3, 4]);
    one.make_room(0, &looks(&[0, 0, 0]), reads);
    assert_eq!((one.held.items.len(), one.most[0]), (2, 3));
    let mut two = walk(&[0, 1, 2, 3]);
    two.make_room(0, &looks(&[0, 2]), reads);
    assert_eq!(two.gone, [false, true, false, false, false]);
    assert!(!two.held.has(VReg(1)) && two.held.items.len() == 3);
    // Where nothing is chosen what it names may go, and comes back where it is named further up.
    let mut counts = walk(&[0, 1, 2, 3]);
    counts.chooses = false;
    counts.make_room(0, &looks(&[0, 2]), reads);
    assert!(!counts.held.has(VReg(0)) && counts.gone == [false; 5]);
}

/// Whether each step is on a way that is never crowded.
#[test]
fn a_calm_step_has_no_crowd_in_front_or_behind() {
    let steps = vec![
        of::constant(1),
        of::unless(0, 0),
        of::constant(2),
        of::unless(0, 1),
        of::constant(3),
        of::ret(0),
        of::constant(4),
        of::ret(0),
    ];
    let d = draft(5, 1, steps, &[4, 6]);
    let calm = |crowded: usize| {
        let all: Vec<bool> = (0..8).map(|at| at == crowded).collect();
        calm(&d, &all).expect("every label has a place")
    };
    // On every way.
    assert_eq!(calm(0), [false; 8]);
    assert_eq!(calm(1), [false; 8]);
    // On the first way, and on those from there. Step 4 is come to from in front of it too.
    let want = [true, true, false, false, true, true, false, false];
    assert_eq!(calm(2), want);
    let want = [true, true, true, true, true, true, false, false];
    assert_eq!(calm(6), want);
    let want = [true, true, true, true, false, false, true, true];
    assert_eq!(calm(4), want);
}

#[test]
fn a_label_with_no_place_is_refused() {
    let mut d = draft(1, 1, vec![of::jump(0), of::ret(0)], &[1]);
    d.labels = vec![7];
    let lost = Err(Unfit::Broken(Broken::NoPlace));
    assert_eq!(is_crowded(&d, 3).map(|_| ()), lost);
    assert_eq!(crowded(&d, &spans(&d), 3).map(|_| ()), lost);
}
