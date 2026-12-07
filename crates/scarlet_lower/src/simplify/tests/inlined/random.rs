//! Programs made at random, run before anything is put anywhere and after.

use super::super::random::{LAMBDA_HOLDS, LOOPS, Maker, PARAMS, TAKES, Walker, run, value};
use super::*;
use crate::testkit::Dice;

/// A program of some functions, each of which may call the ones behind it, and some
/// lambdas, which may make the lambdas behind them. When there are lambdas there is a
/// function that takes one, and some that take two and call themselves.
fn program(seed: u64) -> Program {
    let mut dice = Dice(seed << 24 | 5);
    let fns = u32::try_from(2 + dice.below(5)).unwrap();
    let lambdas = u32::try_from(dice.below(4)).unwrap();
    let loops = match lambdas {
        0 => 0,
        _ => u32::try_from(1 + dice.below(3)).unwrap(),
    };
    let takers = fns + lambdas;
    let mut program = Program::default();
    for i in 0..fns {
        let left = [4, 8, 15, 40, 80][dice.below(5)];
        let mut m = Maker::new(Dice(seed << 20 | u64::from(i)), left);
        m.calls = (i + 1..fns).collect();
        m.lambdas = (fns..fns + lambdas).collect();
        m.takers = m
            .lambdas
            .first()
            .map(|_| fns + lambdas)
            .into_iter()
            .collect();
        m.loops = (takers + 1..takers + 1 + loops).collect();
        let depth = m.dice.below(4);
        let body = m.branch(depth);
        program = program.with(&PARAMS, body, ANY);
    }
    for i in 0..lambdas {
        let left = [3, 6, 15, 60][dice.below(4)];
        let makes = (fns + i + 1..fns + lambdas).collect();
        let body = lambda(seed, i, left, makes);
        program = program.with(&[(1, INT)], body, ANY);
    }
    if lambdas > 0 {
        let mut m = Maker::new(Dice(seed << 20 | 200), [10, 20, 40][dice.below(3)]);
        m.scope = (1..).zip(TAKES).collect();
        // It makes none itself, and calls the one that it has.
        let depth = m.dice.below(3);
        let applied = Atom::Call {
            callee: Callee::Local(local(1)),
            args: locals(&[2]),
        };
        m.scope.push((4, ANY));
        let body = all(vec![(4, ANY, applied)], m.branch(depth));
        let params: Vec<_> = (1..).zip(TAKES).collect();
        program = program.with(&params, body, ANY);
    }
    for i in 0..loops {
        let mut m = Maker::new(Dice(seed << 20 | u64::from(300 + i)), 12);
        let body = m.turning();
        let params: Vec<_> = (1..).zip(LOOPS).collect();
        program = program.with(&params, body, ANY);
    }
    program
}

/// What lambda `i` does, which may make those that `makes` says.
fn lambda(seed: u64, i: u32, left: usize, makes: Vec<u32>) -> CoreExpr {
    let mut m = Maker::new(Dice(seed << 20 | u64::from(100 + i)), left);
    m.lambdas = makes;
    m.scope = vec![(1, INT), (2, INT), (3, ANY)];
    m.next = 5;
    let depth = m.dice.below(3);
    let body = m.branch(depth);
    let holds = LAMBDA_HOLDS.into_iter().zip(0..);
    let loads = holds.map(|(ty, i)| (2 + u32::try_from(i).unwrap(), ty, capture(i)));
    all(loads.collect(), body)
}

/// A program of some functions that hand arrays to others, which take them apart. Those may do so
/// too, with the ones behind them. The first calls the second twice, because nothing is unrolled in
/// what runs once.
fn over_arrays(seed: u64) -> Program {
    let mut dice = Dice(seed << 24 | 9);
    let fns = u32::try_from(2 + dice.below(3)).unwrap();
    let lambdas = u32::try_from(1 + dice.below(3)).unwrap();
    let first = fns + lambdas;
    let walkers = (first..first + u32::try_from(1 + dice.below(3)).unwrap()).map(|f| {
        let lambda = dice.one_in(2);
        let elem = if lambda { INT } else { *dice.pick(&[INT, ANY]) };
        Walker { f, elem, lambda }
    });
    let walkers: Vec<Walker> = walkers.collect();
    let all_lambdas = || (fns..first).collect::<Vec<u32>>();
    let twice = [10, 11].map(|l| (l, ANY, call(1, &PARAMS.map(|(p, _)| p))));
    let mut program = Program::default().with(&PARAMS, all(twice.into(), ret(11)), ANY);
    for i in 1..fns {
        let left = [15, 40, 80][dice.below(3)];
        let mut m = Maker::new(Dice(seed << 20 | u64::from(i)), left);
        m.calls = (i + 1..fns).collect();
        m.lambdas = all_lambdas();
        m.walkers = walkers.clone();
        m.longest = 9;
        let depth = m.dice.below(4);
        let body = m.branch(depth);
        program = program.with(&PARAMS, body, ANY);
    }
    for i in 0..lambdas {
        let left = [3, 6, 15, 60][dice.below(4)];
        let makes = (fns + i + 1..first).collect();
        program = program.with(&[(1, INT)], lambda(seed, i, left, makes), ANY);
    }
    for (i, of) in walkers.iter().enumerate() {
        let left = [2, 5, 12][dice.below(3)];
        let mut m = Maker::new(Dice(seed << 20 | u64::from(of.f)), left);
        m.lambdas = all_lambdas();
        m.walkers = walkers[i + 1..].to_vec();
        m.longest = 2;
        let body = m.walking(*of);
        let mut params = vec![(1, ANY), (2, ANY)];
        params.extend(of.lambda.then_some((3, FUN)));
        program = program.with(&params, body, ANY);
    }
    program
}

/// What was done in some programs.
#[derive(Default)]
struct Tally {
    rules: Simplified,
    clones: usize,
    tried: usize,
    fewer_cells: usize,
    fewer_frames: usize,
}

impl Tally {
    /// Each of `rules` was used more than so often.
    fn has(&self, rules: &[&str], least: usize) {
        let done = self.rules.to_string();
        for rule in rules {
            let of = done.split(", ").filter_map(|of| of.strip_prefix(rule));
            let mut n = of.filter_map(|n| n.trim().parse::<usize>().ok());
            assert!(n.next() > Some(least), "{rule}: {done}");
        }
    }
}

/// Whatever the program that is `made` of a seed, it makes the same calls in the same order with the
/// same values and gives the same when its functions were put in one another. It makes no more cells
/// and never has more frames at once. There are so many `cases`, or as many as `INLINE` says. What
/// was done is only told of the first.
fn each_does_the_same(made: fn(u64) -> Program, cases: u64) -> Option<Tally> {
    let number = |of: &str| std::env::var(of).ok().and_then(|n| n.parse::<u64>().ok());
    let asked = number("INLINE");
    let (cases, first) = (asked.unwrap_or(cases), number("INLINE_FROM").unwrap_or(0));
    let mut tally = Tally::default();
    for seed in first..first + cases {
        let program = made(seed);
        let before: Vec<CoreFn> = program.fns.iter().map(|(_, f)| f.clone()).collect();
        let pool = pool();
        let mut passes = Simplify::new(&program, &pool);
        let (parts, tops) = program.parts();
        let Ok(()) = each(parts, tops, &mut passes);
        tally.clones += passes.all.clones.len();
        tally.tried += passes.all.tried;
        let mut consts = passes.consts;
        let after = passes.all.of.into_values();
        let after: Vec<Became> = after.inspect(|b| tally.rules.add(&b.done.rules)).collect();
        // Each simplified with nothing put in it.
        let alone: Vec<CoreFn> = before
            .iter()
            .map(|f| {
                let mut f = lowered(f.clone());
                let around = Around {
                    pool: &pool,
                    shapes: &shapes(),
                    quiet: QUIET,
                };
                let body = Body::Function;
                let done = simplify(around, &mut consts, &mut f, body, None);
                assert!(matches!(done, Ok(Outcome::Done(_))));
                f.core
            })
            .collect();
        // One that nothing was put in is no longer than it would be alone.
        for (became, alone) in after.iter().zip(&alone) {
            let rules = became.done.rules.to_string();
            let by_itself = became.done.has.holds.is_empty();
            if by_itself && !rules.contains("called by name") && !rules.contains("a clone") {
                let (text, alone) = (became.core.to_string(), alone.to_string());
                let no_longer = text.lines().count() <= alone.lines().count();
                assert!(no_longer, "{seed}: {text}\n{alone}");
            }
        }
        let after: Vec<CoreFn> = after.into_iter().map(|b| b.core).collect();
        let mut dice = Dice(seed << 8 | 3);
        for _ in 0..4 {
            let args: Vec<_> = PARAMS.iter().map(|(_, ty)| value(&mut dice, *ty)).collect();
            let (want, _, _) = run(&before, &consts, &args);
            let (same, cells, frames) = run(&alone, &consts, &args);
            let (got, cells_now, frames_now) = run(&after, &consts, &args);
            let text = || {
                let all = |fns: &[CoreFn]| fns.iter().map(CoreFn::to_string).collect::<String>();
                format!("{seed}: {args:?}\n{}\n----\n{}", all(&alone), all(&after))
            };
            assert_eq!(same, want, "{}", text());
            assert_eq!(got, want, "{}", text());
            assert!(
                cells_now <= cells,
                "{cells_now} cells, {cells} before: {}",
                text()
            );
            assert!(
                frames_now <= frames,
                "{frames_now} frames, {frames}: {}",
                text()
            );
            tally.fewer_cells += usize::from(cells_now < cells);
            tally.fewer_frames += usize::from(frames_now < frames);
        }
    }
    asked.is_none().then_some(tally)
}

#[test]
fn a_program_does_the_same_when_functions_are_put_in_one_another() {
    let Some(tally) = each_does_the_same(program, 3_000) else {
        return;
    };
    let Tally { clones, tried, .. } = tally;
    assert!(clones > 300 && tried > clones, "{clones} {tried}");
    let (cells, frames) = (tally.fewer_cells, tally.fewer_frames);
    assert!(cells > 500 && frames > 500, "{cells} {frames}");
    let rules = [
        "inlined small",
        "inlined one call",
        "inlined handed a lambda",
        "inlined lambda",
        "inlined lambda made once",
        "called a clone",
    ];
    tally.has(&rules, 5);
}

#[test]
fn a_program_does_the_same_when_loops_are_unrolled() {
    let Some(tally) = each_does_the_same(over_arrays, 800) else {
        return;
    };
    let (cells, frames) = (tally.fewer_cells, tally.fewer_frames);
    assert!(cells > 500 && frames > 500, "{cells} {frames}");
    tally.has(&["unrolled", "known array", "called a clone"], 100);
}
