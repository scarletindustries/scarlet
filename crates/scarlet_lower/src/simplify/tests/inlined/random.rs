//! Programs made at random, run before anything is put anywhere and after.

use super::super::random::{LAMBDA_HOLDS, LOOPS, Maker, PARAMS, TAKES, run, value};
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
        let mut m = Maker::new(Dice(seed << 20 | u64::from(100 + i)), left);
        m.lambdas = (fns + i + 1..fns + lambdas).collect();
        m.scope = vec![(1, INT), (2, INT), (3, ANY)];
        m.next = 5;
        let depth = m.dice.below(3);
        let body = m.branch(depth);
        let holds = LAMBDA_HOLDS.into_iter().zip(0..);
        let loads = holds.map(|(ty, i)| (2 + u32::try_from(i).unwrap(), ty, capture(i)));
        program = program.with(&[(1, INT)], all(loads.collect(), body), ANY);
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

/// Whatever the program, it makes the same calls in the same order with the same values
/// and gives the same when its functions were put in one another. It makes no more cells
/// and never has more frames at once.
#[test]
fn a_program_does_the_same_when_functions_are_put_in_one_another() {
    let asked = std::env::var("INLINE").ok().and_then(|n| n.parse().ok());
    let cases = asked.unwrap_or(3_000u64);
    let mut done = Simplified::default();
    let (mut clones, mut tried) = (0, 0);
    let (mut fewer_cells, mut fewer_frames) = (0, 0);
    let first = std::env::var("INLINE_FROM")
        .ok()
        .and_then(|n| n.parse().ok());
    let first = first.unwrap_or(0u64);
    for seed in first..first + cases {
        let program = program(seed);
        let before: Vec<CoreFn> = program.fns.iter().map(|(_, f)| f.clone()).collect();
        let pool = pool();
        let mut passes = Simplify::new(&program, &pool);
        let (parts, tops) = program.parts();
        let Ok(()) = each(parts, tops, &mut passes);
        clones += passes.all.clones.len();
        tried += passes.all.tried;
        let mut consts = passes.consts;
        let after = passes.all.of.into_values();
        let after: Vec<Became> = after.inspect(|b| done.add(&b.done.rules)).collect();
        // Each simplified with nothing put in it.
        let alone: Vec<CoreFn> = before
            .iter()
            .map(|f| {
                let mut f = lowered(f.clone());
                let around = Around {
                    pool: &pool,
                    shapes: &shapes(),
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
            fewer_cells += usize::from(cells_now < cells);
            fewer_frames += usize::from(frames_now < frames);
        }
    }
    if asked.is_some() {
        return;
    }
    assert!(clones > 300 && tried > clones, "{clones} {tried}");
    assert!(
        fewer_cells > 500 && fewer_frames > 500,
        "{fewer_cells} {fewer_frames}"
    );
    let done = done.to_string();
    for rule in [
        "inlined small",
        "inlined one call",
        "inlined handed a lambda",
        "inlined lambda",
        "inlined lambda made once",
        "called a clone",
    ] {
        let of = done.split(", ").filter_map(|of| of.strip_prefix(rule));
        let mut n = of.filter_map(|n| n.trim().parse::<usize>().ok());
        let found = n.next();
        assert!(found > Some(5), "{rule}: {done}");
    }
}
