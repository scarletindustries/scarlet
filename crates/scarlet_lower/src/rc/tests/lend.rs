//! What calls lend, and what the frames that something is lent to do with it.

use scarlet_ir::core_ir::{Borrows, LoweredFn, Program, verify};

use super::*;
use crate::testkit::Dice;
use crate::testkit::ownership::{named, stub, whole};

fn known(f: u32) -> Callee {
    Callee::Known(FuncIdx(f))
}

fn calls(to: u32, args: &[u32]) -> Atom {
    let args = args.iter().copied().map(LocalId).collect();
    Atom::Call {
        callee: known(to),
        args,
    }
}

/// `fns` with their counts, and behind them the versions that they ask for.
fn together(pool: &ResolvedPool, fns: &[CoreFn]) -> Vec<LoweredFn> {
    let lending = &mut Lending::new(pool, fns.iter().map(Ok), &Default::default())
        .expect("they are well made");
    let mut out: Vec<LoweredFn> = Vec::new();
    while let Some(this) = lending.version(FuncIdx(u32::try_from(out.len()).unwrap())) {
        let f = &fns[this.of.0 as usize];
        let Version { of, lent } = this;
        let this = Some(this);
        let reached = f.body.always_reached();
        let calls = Calls { lending, this };
        let types = Types {
            pool,
            any: ANY,
            shapes: &shapes(),
            quiet: &mut |_| Ok(false),
        };
        let core = count(types, types_of(f), &reached, f.clone(), calls);
        let borrows = (!lent.none()).then_some(Borrows { of, lent });
        let core = core.expect("every local is typed");
        out.push(LoweredFn {
            borrows,
            ..named(core)
        });
    }
    out
}

fn program(pool: &ResolvedPool, fns: Vec<LoweredFn>) -> Program {
    let ty = fns[0].core.ret_ty;
    whole(pool, &fields, fns, stub(0, ty))
}

/// The lines of each of `fns` and of their versions, which the checker has to pass.
fn all_lines(pool: &ResolvedPool, fns: &[CoreFn]) -> Vec<Vec<String>> {
    let fns = together(pool, fns);
    let program = program(pool, fns.clone());
    if let Err(why) = verify(&program) {
        panic!("{why}\n{program}");
    }
    fns.iter().map(|f| untyped(&f.core)).collect()
}

/// A function of two that calls itself and keeps neither.
fn look(t: RTy) -> CoreFn {
    let again = bound(bind(2, t), calls(0, &[0, 1]), ret(2));
    func(vec![bind(0, t), bind(1, t)], again, t)
}

/// The steps down a list that a caller still holds.
#[test]
fn a_walk_over_what_the_caller_holds_is_lent_it() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 1), int_ty(&mut p));
    let walk = func(
        vec![bind(0, t), bind(1, int)],
        switch(
            0,
            vec![(
                vec![0],
                field(bind(2, t), 0, 1, tail_call(Callee::Self_, &[2, 1])),
            )],
            Some(ret(1)),
        ),
        int,
    );
    // The first call is of what is read again, and the second of what ends.
    let body = bound(
        bind(2, int),
        calls(0, &[0, 1]),
        tail_call(known(0), &[0, 2]),
    );
    let twice = func(vec![bind(0, t), bind(1, int)], body, int);
    let lines = all_lines(&p, &[walk, twice]);
    assert_eq!(
        lines[0],
        [
            "switch %0",
            "  | 0.0 ->",
            "    open %0 0.0(1: %2)",
            "    tail call self(%2, %1)",
            "  | _ ->",
            "    drop %0",
            "    ret %1",
        ]
    );
    assert_eq!(
        lines[1],
        ["let %2 = call fn#2(lend %0, %1)", "tail call fn#0(%0, %2)",]
    );
    assert_eq!(
        lines[2],
        [
            "switch %0",
            "  | 0.0 ->",
            "    let %2 = Field(1)(part %0)",
            "    tail call self(lend %2, %1)",
            "  | _ ->",
            "    ret %1",
        ]
    );
    assert_eq!(lines.len(), 3);
}

/// Each with a program of these, what the first is, and what the version of it that is lent its
/// first parameter is.
#[test]
fn what_is_kept_of_something_lent_gets_a_reference() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 1), int_ty(&mut p));
    let version = |reads: CoreExpr| {
        let f = func(
            vec![bind(0, t), bind(1, int)],
            switch(
                0,
                vec![(vec![0], reads), (vec![2], tail_call(known(0), &[0, 1]))],
                Some(CoreExpr::NoArm),
            ),
            t,
        );
        let body = bound(
            bind(2, t),
            calls(0, &[0, 1]),
            bound(bind(3, t), ctor(&[0, 2, 1]), ret(3)),
        );
        let caller = func(vec![bind(0, t), bind(1, int)], body, t);
        let keeps = func(vec![bind(0, t)], ret(0), t);
        let lines = &mut all_lines(&p, &[f, caller, keeps]);
        assert_eq!(lines.len(), 4);
        assert_eq!(lines[1][0], "let %2 = call fn#3(lend %0, copy %1)");
        let version = lines.remove(3);
        let case = version.iter().position(|l| l == "  | 0.0 ->");
        let next = version.iter().position(|l| l == "  | 0.2 ->");
        version[case.expect("a case") + 1..next.expect("another")].to_vec()
    };
    // A part that is returned.
    assert_eq!(
        version(field(bind(2, t), 0, 0, ret(2))),
        ["    drop %1", "    let %2 = Field(0)(%0)", "    ret %2",]
    );
    // A part of a part, where only the second is kept.
    let inner = field(bind(3, t), 2, 0, ret(3));
    let inner = switch(2, vec![(vec![0], inner)], Some(CoreExpr::NoArm));
    assert_eq!(
        version(field(bind(2, t), 0, 0, inner)),
        [
            "    drop %1",
            "    let %2 = Field(0)(part %0)",
            "    switch %2",
            "      | 0.0 ->",
            "        let %3 = Field(0)(%2)",
            "        ret %3",
            "      | _ ->",
            "        no arm",
        ]
    );
    // One that is passed to what keeps it.
    assert_eq!(
        version(field(bind(2, t), 0, 0, tail_call(known(2), &[2]))),
        [
            "    drop %1",
            "    let %2 = Field(0)(%0)",
            "    tail call fn#2(%2)",
        ]
    );
    // An Int is the frame's own.
    assert_eq!(
        version(field(
            bind(2, int),
            0,
            0,
            bound(bind(3, t), ctor(&[2, 2, 1]), ret(3))
        )),
        [
            "    let %2 = Field(0)(%0)",
            "    let %3 = ctor 0.0(copy %2, %2, %1)",
            "    ret %3",
        ]
    );
}

/// A call lends what its frame holds behind it, or what is lent to the frame, and nothing else.
#[test]
fn a_call_lends_what_is_there_when_it_returns() {
    let mut p = pool();
    let (t, flag) = (con(&mut p, 1), word(&mut p, 2));
    let new = |id, end| bound(bind(id, t), ctor(&[]), end);
    let look = look(t);
    let first = |body: CoreExpr| {
        let caller = func(vec![bind(0, t), bind(1, t), bind(8, flag)], body, t);
        let mut lines = all_lines(&p, &[look.clone(), caller]);
        (lines.remove(1), lines.len())
    };
    // Both are read again.
    let pair = || new(6, bound(bind(5, t), ctor(&[0, 1, 4]), ret(5)));
    let (lines, n) = first(bound(bind(4, t), calls(0, &[0, 1]), pair()));
    assert_eq!(
        (lines[0].as_str(), n),
        ("let %4 = call fn#2(lend %0, lend %1)", 2)
    );
    // One of them is not.
    let one = || bound(bind(5, t), ctor(&[0, 4, 4]), ret(5));
    let (lines, n) = first(bound(bind(4, t), calls(0, &[0, 1]), one()));
    assert_eq!(
        (lines[0].as_str(), n),
        ("let %4 = call fn#2(lend %0, %1)", 2)
    );
    // The same for both, where it is read again and where it is not.
    let (lines, _) = first(bound(bind(4, t), calls(0, &[0, 0]), one()));
    assert_eq!(lines[1], "let %4 = call fn#2(lend %0, lend %0)");
    let (lines, n) = first(bound(bind(4, t), calls(0, &[0, 0]), ret(4)));
    assert_eq!(lines[1], "let %4 = call fn#0(copy %0, %0)");
    assert_eq!(n, 1);
    // What ends at a tail call is given to it.
    let (lines, n) = first(tail_call(known(0), &[0, 1]));
    assert_eq!((lines[0].as_str(), n), ("tail call fn#0(%0, %1)", 1));
    let (lines, n) = first(tail_call(known(0), &[0, 0]));
    assert_eq!((lines[1].as_str(), n), ("tail call fn#0(copy %0, %0)", 1));
    // So has what is a constructor with no fields in its case.
    let call = |id: u32| {
        let kept = bound(bind(id + 1, t), ctor(&[0, id, id]), ret(id + 1));
        bound(bind(id, t), calls(0, &[0, 1]), kept)
    };
    let (lines, _) = first(switch(0, vec![(vec![1, 3], call(10))], Some(call(20))));
    let has = |call: &str| lines.iter().any(|l| l.trim_start() == call);
    assert!(has("let %10 = call fn#0(copy %0, %1)"), "{lines:?}");
    assert!(has("let %20 = call fn#2(lend %0, %1)"), "{lines:?}");
    // What is no cell has nothing to lend.
    let (lines, n) = first(bound(bind(4, t), calls(0, &[0, 8]), one()));
    assert_eq!(
        (lines[1].as_str(), n),
        ("let %4 = call fn#2(lend %0, %8)", 2)
    );
}

/// A frame that nothing is lent to lends nothing to a function that does not call itself.
#[test]
fn a_call_that_is_no_walk_lends_nothing() {
    let mut p = pool();
    let t = con(&mut p, 1);
    let new = bound(bind(2, t), ctor(&[]), ret(2));
    let plain = func(vec![bind(0, t), bind(1, t)], new, t);
    let body = bound(bind(3, t), ctor(&[0, 1, 2]), ret(3));
    let body = bound(bind(2, t), calls(0, &[0, 1]), body);
    let caller = func(vec![bind(0, t), bind(1, t)], body, t);
    let lines = all_lines(&p, &[plain.clone(), caller.clone()]);
    assert_eq!(lines.len(), 2);
    assert_eq!(lines[1][0], "let %2 = call fn#0(copy %0, copy %1)");
    // One that something is lent to does.
    let body = bound(bind(2, t), calls(2, &[0, 1]), tail_call(known(0), &[1, 0]));
    let walk = func(vec![bind(0, t), bind(1, t)], body, t);
    let body = bound(bind(3, t), ctor(&[0, 1, 2]), ret(3));
    let body = bound(bind(2, t), calls(2, &[0, 1]), body);
    let caller = func(vec![bind(0, t), bind(1, t)], body, t);
    let lines = all_lines(&p, &[plain, caller, walk]);
    assert_eq!(
        lines[3],
        [
            "let %2 = call fn#3(lend %0, lend %1)",
            "drop %2",
            "tail call fn#4(lend %1, lend %0)",
        ]
    );
}

/// A frame that something is lent to hands it on in a tail call, once, and a call of what can be
/// lent nothing gets a reference of its own.
#[test]
fn what_is_lent_is_lent_on() {
    let mut p = pool();
    let t = con(&mut p, 1);
    let look = look(t);
    let body = iff(
        2,
        tail_call(known(0), &[0, 0]),
        bound(
            bind(4, t),
            calls(3, &[0, 1]),
            bound(bind(5, t), calls(0, &[4, 1]), tail_call(known(0), &[1, 5])),
        ),
    );
    let body = bound(bind(6, t), calls(1, &[0, 1, 2]), body);
    let on = func(vec![bind(0, t), bind(1, t), bind(2, t)], body, t);
    let body = bound(
        bind(3, t),
        calls(1, &[0, 1, 2]),
        bound(bind(4, t), ctor(&[0, 1, 3]), ret(4)),
    );
    let caller = func(vec![bind(0, t), bind(1, t), bind(2, t)], body, t);
    let all = [look.clone(), on, caller, look];
    let fns = together(&p, &all);
    let lines = all_lines(&p, &all);
    let of = |lent: &[usize], of: u32| {
        let lent = lent.iter().copied().fold(Lent::NONE, Lent::with);
        let of = FuncIdx(of);
        let at = fns
            .iter()
            .position(|f| f.borrows == Some(Borrows { of, lent }));
        at.unwrap_or_else(|| panic!("{lent:?} of {of}"))
    };
    let on = &lines[of(&[0, 1], 1)];
    let (first, both, second) = (of(&[0], 0), of(&[0, 1], 3), of(&[1], 0));
    let itself = of(&[0, 1, 2], 1);
    assert_eq!(
        *on,
        [
            format!("let %6 = call fn#{itself}(lend %0, lend %1, lend %2)"),
            "drop %6".to_string(),
            "if %2".to_string(),
            "  drop %2".to_string(),
            format!("  tail call fn#{first}(lend %0, copy %0)"),
            "else".to_string(),
            "  drop %2".to_string(),
            format!("  let %4 = call fn#{both}(lend %0, lend %1)"),
            format!("  let %5 = call fn#{second}(%4, lend %1)"),
            format!("  tail call fn#{first}(lend %1, %5)"),
        ]
    );
}

/// Makes a program at random of functions that look at what they are passed, keep some of it, and
/// call one another.
struct Maker {
    dice: Dice,
    next: u32,
    joins: u32,
    heap: RTy,
    int: RTy,
    /// The type of each parameter of each function.
    fns: Vec<Vec<RTy>>,
    of: BTreeMap<u32, RTy>,
    /// The locals that are the first constructor, which has three fields.
    known: Vec<u32>,
}

impl Maker {
    fn bind(&mut self, ty: RTy) -> CoreBind {
        self.next += 1;
        self.of.insert(self.next, ty);
        bind(self.next, ty)
    }

    fn ty(&mut self) -> RTy {
        *self.dice.pick(&[self.heap, self.heap, self.int])
    }

    /// A local of `scope` that is of type `ty`.
    fn local(&mut self, ty: RTy, scope: &[u32]) -> Option<u32> {
        let fit = scope.iter().copied().filter(|l| self.of[l] == ty);
        let fit: Vec<u32> = fit.collect();
        (!fit.is_empty()).then(|| *self.dice.pick(&fit))
    }

    /// A function to call, and what to pass it, when there is something for each parameter.
    fn call(&mut self, scope: &[u32]) -> Option<(Callee, Vec<LocalId>)> {
        let to = self.dice.below(self.fns.len());
        let types = self.fns[to].clone().into_iter();
        let args = types.map(|ty| self.local(ty, scope).map(LocalId));
        let args = args.collect::<Option<_>>()?;
        Some((known(u32::try_from(to).unwrap()), args))
    }

    /// What makes a value, with its type.
    fn atom(&mut self, scope: &[u32]) -> (RTy, Atom) {
        if !self.known.is_empty() && self.dice.one_in(2) {
            let cell = local(*self.dice.pick(&self.known));
            let field = u16::try_from(self.dice.below(3)).unwrap();
            let ty = self.ty();
            return (ty, Atom::prim(PrimOp::Field(field), vec![cell]));
        }
        if !self.dice.one_in(4)
            && let Some((callee, args)) = self.call(scope)
        {
            return (self.ty(), Atom::Call { callee, args });
        }
        let fields = match self.dice.one_in(3) {
            true => vec![*self.dice.pick(scope)],
            false => Vec::new(),
        };
        (self.heap, ctor(&fields))
    }

    fn end(&mut self, scope: &[u32], joins: &[(u32, RTy)]) -> CoreExpr {
        if !joins.is_empty() && !self.dice.one_in(4) {
            let (to, ty) = *self.dice.pick(joins);
            if let Some(x) = self.local(ty, scope) {
                return jump(to, &[x]);
            }
        }
        if self.dice.one_in(2)
            && let Some((callee, args)) = self.call(scope)
        {
            return CoreExpr::TailCall { callee, args };
        }
        if !self.dice.one_in(8)
            && let Some(x) = self.local(self.int, scope)
        {
            return ret(x);
        }
        let new = self.bind(self.heap);
        bound(new, ctor(&[]), ret(new.id.0))
    }

    fn expr(&mut self, size: usize, scope: &[u32], joins: &[(u32, RTy)]) -> CoreExpr {
        let with = |bind: CoreBind| -> Vec<u32> { [scope, &[bind.id.0]].concat() };
        let half = size / 2;
        if size == 0 {
            return self.end(scope, joins);
        }
        match self.dice.below(8) {
            0 | 1 => {
                let Some(scrut) = self.local(self.heap, scope) else {
                    return self.end(scope, joins);
                };
                self.known.push(scrut);
                let first = self.expr(half, scope, joins);
                self.known.pop();
                let rest = self.expr(half, scope, joins);
                switch(scrut, vec![(vec![0], first), (vec![1, 3], rest)], {
                    let last = self.expr(half, scope, joins);
                    Some(last)
                })
            }
            2 => {
                self.joins += 1;
                let (id, ty) = (self.joins, self.ty());
                let bind = self.bind(ty);
                let cont = self.expr(half, &with(bind), joins);
                let body = self.expr(half, scope, &[joins, &[(id, ty)]].concat());
                join(id, vec![bind], body, cont)
            }
            3 => {
                let then = self.expr(half, scope, joins);
                iff(scope[0], then, self.expr(half, scope, joins))
            }
            4 => {
                let (op, n) = *self.dice.pick(&[
                    (ProbeOp::ArrayGet, 2),
                    (ProbeOp::ArraySlice, 3),
                    (ProbeOp::ArraySet, 3),
                    (ProbeOp::ArraySwap, 3),
                ]);
                let args: Vec<u32> = (0..n).map(|_| *self.dice.pick(scope)).collect();
                let bind = self.bind(self.heap);
                let hit = self.expr(half, &with(bind), joins);
                probe(op, &args, Some(bind), hit, self.expr(half, scope, joins))
            }
            _ => {
                let (ty, rhs) = self.atom(scope);
                let new = self.bind(ty);
                let rest = self.expr(size - 1, &with(new), joins);
                bound(new, rhs, rest)
            }
        }
    }

    /// A program of `n` functions.
    fn program(&mut self, n: usize) -> Vec<CoreFn> {
        self.fns = (0..n)
            .map(|_| (0..self.dice.below(3) + 1).map(|_| self.ty()).collect())
            .collect();
        let fns = self.fns.clone();
        let make = |types: Vec<RTy>| {
            (self.next, self.joins) = (0, 0);
            self.of.clear();
            let params: Vec<CoreBind> = types.into_iter().map(|ty| self.bind(ty)).collect();
            let scope: Vec<u32> = params.iter().map(|p| p.id.0).collect();
            let size = self.dice.below(14);
            let body = self.expr(size, &scope, &[]);
            func(params, body, self.int)
        };
        fns.into_iter().map(make).collect()
    }
}

/// Programs made at random, with the pool their types are in.
fn programs(n: u64, mut each: impl FnMut(u64, &ResolvedPool, &[CoreFn])) {
    let mut p = pool();
    let (heap, int) = (con(&mut p, 7), int_ty(&mut p));
    for seed in 1..=n {
        let mut maker = Maker {
            dice: Dice(seed),
            next: 0,
            joins: 0,
            heap,
            int,
            fns: Vec::new(),
            of: BTreeMap::new(),
            known: Vec::new(),
        };
        let n = maker.dice.below(4) + 2;
        each(seed, &p, &maker.program(n));
    }
}

/// What is lent to each of `fns`.
fn lends(fns: &[LoweredFn]) -> Vec<Lent> {
    fns.iter().map(LoweredFn::lent).collect()
}

/// What each way through `f` says of it, where `lends` is what is lent to each function.
fn ways(p: &ResolvedPool, f: &CoreFn<Counted>, lent: Lent, lends: &[Lent]) -> Result<(), Wrong> {
    let to = |f: FuncIdx| lends.get(f.0 as usize).copied().unwrap_or(Lent::NONE);
    Ways::check_version(p, &fields, f, lent, &to)
}

/// The checker and the walk over every way find nothing wrong with any version of any function,
/// and of each change of a count in one they say the same.
#[test]
fn programs_that_lend_balance_and_changes_of_them_are_seen() {
    let (mut versions, mut parts, mut lent_on) = (0usize, 0usize, 0usize);
    let (mut same, mut stricter, mut long) = ([0usize; 2], 0usize, 0usize);
    programs(5_000, |seed, p, fns| {
        let fns = together(p, fns);
        let to = lends(&fns);
        let whole = program(p, fns.clone());
        if let Err(why) = verify(&whole) {
            panic!("{seed}: {why}\n{whole}");
        }
        for (at, f) in fns.iter().enumerate().filter(|(_, f)| f.borrows.is_some()) {
            versions += 1;
            let text = f.core.body.to_string();
            parts += usize::from(text.contains("part "));
            lent_on += usize::from(text.contains("lend "));
            let got = ways(p, &f.core, f.lent(), &to);
            assert!(
                matches!(got, Ok(()) | Err(Wrong::Long)),
                "{seed}: {got:?}\n{f}"
            );
            if seed % 8 != 0 {
                continue;
            }
            for (place, l, how) in changes(&f.core) {
                let mut changed = f.clone();
                change(&mut changed.core, place, how);
                let ways = ways(p, &changed.core, f.lent(), &to);
                if ways == Err(Wrong::Long) {
                    long += 1;
                    continue;
                }
                let mut fns = fns.clone();
                fns[at] = changed;
                let whole = program(p, fns);
                let checker = verify(&whole);
                if checker.is_ok() == ways.is_ok() {
                    same[usize::from(ways.is_ok())] += 1;
                    continue;
                }
                let stops = text.contains("no arm");
                let more = ways.is_ok() && stops;
                let checker = checker.err();
                assert!(more, "{seed} {l} {how:?}: {ways:?} {checker:?}\n{f}");
                stricter += 1;
            }
        }
    });
    assert!(
        versions > 1_000 && parts > 50 && lent_on > 800,
        "{versions} {parts} {lent_on}"
    );
    assert!(same.iter().all(|n| *n > 1_000), "{same:?}");
    assert!(
        long < same[0] / 100 && stricter < same[0] / 100,
        "{long} {stricter}"
    );
}

/// Where a version says that something else is lent to it than was, the checker refuses the version
/// or a caller of it, and so does the walk over every way.
#[test]
fn what_a_version_is_lent_is_checked_in_it_and_in_its_callers() {
    let mut refused = 0usize;
    programs(1_500, |seed, p, fns| {
        let fns = together(p, fns);
        for (at, f) in fns.iter().enumerate() {
            let Some(Borrows { of, lent }) = f.borrows else {
                continue;
            };
            for (i, _) in f.core.params.iter().enumerate() {
                let lent = match lent.has(i) {
                    true => lent.without(i),
                    false => lent.with(i),
                };
                let mut fns = fns.clone();
                fns[at].borrows = (!lent.none()).then_some(Borrows { of, lent });
                let to = lends(&fns);
                let each = fns.iter().map(|f| ways(p, &f.core, f.lent(), &to));
                let each: Vec<Result<(), Wrong>> = each.collect();
                if each.contains(&Err(Wrong::Long)) {
                    continue;
                }
                let ways = each.iter().all(|f| f.is_ok());
                let whole = program(p, fns);
                let checker = verify(&whole);
                assert_eq!(
                    checker.is_ok(),
                    ways,
                    "{seed} {at} {i} {each:?} {:?}",
                    checker.err()
                );
                refused += usize::from(!ways);
            }
        }
    });
    assert!(refused > 1_000, "{refused}");
}
