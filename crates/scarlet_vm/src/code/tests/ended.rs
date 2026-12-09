//! What the compiler states, for the functions made at random: where each value ends.

use std::collections::{BTreeMap, BTreeSet};

use super::super::ins::{Ins, Label, Lists, Makes, Role, VReg};
use super::super::translate::{Draft, Step};
use super::of;
use super::random::Random;

type Values = BTreeSet<VReg>;

/// A jump to `to` that `ends` end on.
type Jump = (Label, Values);

/// `d` with an end for each value on every way, as the compiler gives one: at an operand that
/// takes it, or else where it is read last, or where a way starts on which nothing reads it.
pub(super) fn ended(mut d: Draft, random: &mut Random) -> Draft {
    kinds(&mut d, random);
    let live = live(&d);
    let mut steps = std::mem::take(&mut d.steps);
    // What ends on each jump of a step, and where each place is come to from in front.
    let mut jumps: Vec<Vec<Jump>> = Vec::new();
    let mut falls: BTreeMap<usize, Values> = BTreeMap::new();
    let params: Values = d.params.iter().copied().collect();
    falls.insert(0, params.difference(&live[0]).copied().collect());
    for (at, step) in steps.iter_mut().enumerate() {
        let counted = |v: &VReg| d.kinds[v.0 as usize] != Some(Makes::NoCell);
        let next = match step.falls_through() {
            true => live[at + 1].clone(),
            false => Values::new(),
        };
        take(step, &mut d.lists, &live[at], &next, &counted, random);
        let mut held = live[at].clone();
        step.operands(&d.lists, &mut |v, role| {
            if role.gives_away() {
                held.remove(&v);
            }
        });
        step.operands(&d.lists, &mut |v, role| {
            if role.writes() {
                held.insert(v);
            }
        });
        let mut to = BTreeSet::new();
        step.targets(&d.lists, &mut |l| {
            to.insert(l);
        });
        let ends = |held: &Values, there: &Values| -> Values {
            held.difference(there).copied().filter(counted).collect()
        };
        let there = |l: &Label| &live[d.labels[l.0 as usize]];
        let here = to.into_iter().map(|l| (l, ends(&live[at], there(&l))));
        jumps.push(here.collect());
        if step.falls_through() {
            falls.insert(at + 1, ends(&held, &next));
        }
    }
    place(d, steps, &jumps, &falls, random)
}

/// A value that nothing but constants makes has no count, and one that sums make, and nothing else but
/// constants, is an Int.
fn kinds(d: &mut Draft, random: &mut Random) {
    let mut made: BTreeMap<VReg, BTreeSet<u8>> = BTreeMap::new();
    for step in &d.steps {
        step.operands(&d.lists, &mut |v, role| {
            if role.writes() {
                let kind = match step {
                    Step::Ins(Ins::Const { .. }) => 0,
                    Step::Ins(Ins::IntAdd { .. }) => 1,
                    _ => 2,
                };
                made.entry(v).or_default().insert(kind);
            }
        });
    }
    for (VReg(v), kinds) in made {
        let kinds: Vec<u8> = kinds.into_iter().collect();
        d.kinds[v as usize] = Some(match kinds[..] {
            [0] => Makes::NoCell,
            [1] | [0, 1] => Makes::Int,
            _ => Makes::Any,
        });
        d.closes_nothing[v as usize] = kinds == [1] || random.below(3) == 0;
    }
}

/// The values that are read from each step on before they are written.
fn live(d: &Draft) -> Vec<Values> {
    let mut live = vec![Values::new(); d.steps.len() + 1];
    for (at, step) in d.steps.iter().enumerate().rev() {
        let mut now = match step.falls_through() {
            true => live[at + 1].clone(),
            false => Values::new(),
        };
        step.operands(&d.lists, &mut |v, role| {
            if role.writes() {
                now.remove(&v);
            }
        });
        step.targets(&d.lists, &mut |Label(l)| {
            now.extend(&live[d.labels[l as usize]]);
        });
        step.operands(&d.lists, &mut |v, role| {
            if !role.writes() {
                now.insert(v);
            }
        });
        live[at] = now;
    }
    live
}

/// Have `step` take what it hands on and nothing reads again, most often.
fn take(
    step: &mut Step,
    lists: &mut Lists<VReg>,
    live: &Values,
    next: &Values,
    counted: &impl Fn(&VReg) -> bool,
    random: &mut Random,
) {
    let mut read = Vec::new();
    step.operands(lists, &mut |v, role| {
        if !role.writes() {
            read.push((v, role));
        }
    });
    let Step::Ins(ins) = step else { return };
    let mut left = &read[..];
    ins.hand_over(lists, &mut |v, _| {
        while let Some(((of, role), rest)) = left.split_first() {
            left = rest;
            if *of == v && matches!(role, Role::Pass { .. }) {
                break;
            }
        }
        let again = next.contains(&v) || left.iter().any(|(of, _)| *of == v);
        !again && live.contains(&v) && counted(&v) && random.below(3) != 0
    });
    if let Some(taking) = ins.taking() {
        *ins = taking;
    }
}

/// `steps` with the ends in their places, in front of where each way goes. Where the ways to one
/// place end other values, a jump to it goes to its ends first and on from there.
fn place(
    mut d: Draft,
    steps: Vec<Step>,
    jumps: &[Vec<Jump>],
    falls: &BTreeMap<usize, Values>,
    random: &mut Random,
) -> Draft {
    let mut to: BTreeMap<usize, BTreeSet<Jump>> = BTreeMap::new();
    for jump in jumps.iter().flatten() {
        let at = d.labels[jump.0.0 as usize];
        to.entry(at).or_default().insert(jump.clone());
    }
    let differ = |at: usize| {
        let jumps = to.get(&at).into_iter().flatten().map(|(_, ends)| ends);
        let mut all: BTreeSet<&Values> = jumps.collect();
        all.extend(falls.get(&at));
        all.len() > 1
    };
    // A label for each way with ends of its own, and one for where they all go on.
    let mut next = u32::try_from(d.labels.len()).expect("few");
    let mut label = || {
        next += 1;
        Label(next - 1)
    };
    let mut by_way: BTreeMap<Jump, Label> = BTreeMap::new();
    let mut starts: BTreeMap<usize, Label> = BTreeMap::new();
    for (at, jumps) in to.iter().filter(|(at, _)| differ(**at)) {
        starts.insert(*at, label());
        for jump in jumps.iter().filter(|(_, ends)| !ends.is_empty()) {
            by_way.insert(jump.clone(), label());
        }
    }
    let mut stands: BTreeMap<Label, usize> = BTreeMap::new();
    let mut first: Vec<usize> = Vec::new();
    let mut out: Vec<Step> = Vec::new();
    for (at, mut step) in steps.into_iter().enumerate() {
        match starts.get(&at) {
            Some(start) => {
                if let Some(ends) = falls.get(&at) {
                    put(&mut out, &d, ends, random);
                    out.push(of::jump(start.0).into());
                }
                for jump in &to[&at] {
                    if let Some(here) = by_way.get(jump) {
                        stands.insert(*here, out.len());
                        put(&mut out, &d, &jump.1, random);
                        out.push(of::jump(start.0).into());
                    }
                }
                stands.insert(*start, out.len());
                first.push(out.len());
            }
            None => {
                first.push(out.len());
                let jumped = to.get(&at).and_then(|jumps| jumps.first());
                if let Some(ends) = falls.get(&at).or(jumped.map(|(_, ends)| ends)) {
                    put(&mut out, &d, ends, random);
                }
            }
        }
        let goes = |l: Label| {
            let way = jumps[at].iter().find(|(to, _)| *to == l);
            way.and_then(|way| by_way.get(way)).copied().unwrap_or(l)
        };
        if let Step::Ins(ins) = &mut step {
            go_by(ins, &mut d.lists, &goes);
        }
        out.push(step);
    }
    for l in d.words.clone() {
        let ways = by_way.iter().filter(|((to, _), _)| *to == l);
        d.words.extend(ways.map(|(_, here)| *here));
    }
    let moved = d.labels.iter().map(|at| first[*at]);
    d.labels = moved.chain(stands.into_values()).collect();
    d.steps = out;
    d
}

/// Have `ins` go where `to` says instead of where it goes.
fn go_by(ins: &mut Ins<VReg>, lists: &mut Lists<VReg>, to: &impl Fn(Label) -> Label) {
    match ins {
        Ins::Jump { to: l }
        | Ins::JumpIfFalse { to: l, .. }
        | Ins::ArrayGet { miss: l, .. }
        | Ins::ArraySet { miss: l, .. }
        | Ins::ArrayUncons { miss: l, .. }
        | Ins::ArraySplit { miss: l, .. }
        | Ins::ArraySplitWide { miss: l, .. }
        | Ins::JumpUnlessLength { to: l, .. }
        | Ins::MapGet { miss: l, .. } => *l = to(*l),
        Ins::Switch { table, .. } => {
            let first = table.first as usize;
            let all = &mut lists.tables[first..=first + usize::from(table.last)];
            all.iter_mut().for_each(|l| *l = to(*l));
        }
        Ins::SwitchInt { table, .. } => {
            let first = table.table.first as usize;
            let all = &mut lists.tables[first..=first + usize::from(table.table.last)];
            all.iter_mut().for_each(|l| *l = to(*l));
        }
        Ins::SwitchIntFar { places, to: l, .. } => {
            let all = &mut lists.places[places.0 as usize];
            all.iter_mut().for_each(|(_, l)| *l = to(*l));
            *l = to(*l);
        }
        ins => {
            let mut jumps = 0;
            ins.targets(lists, &mut |_| jumps += 1);
            assert_eq!(jumps, 0, "{ins:?}");
        }
    }
}

fn put(steps: &mut Vec<Step>, d: &Draft, ends: &Values, random: &mut Random) {
    for v in ends {
        let int = d.kinds[v.0 as usize] == Some(Makes::Int);
        // An Int seldom has an instruction for its end, and of what else there is most does.
        let dropped = random.below(8) < if int { 2 } else { 6 };
        steps.push(match dropped {
            true => of::drop(v.0).into(),
            false => Step::End(*v),
        });
    }
}
