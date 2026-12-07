//! What is put in the places of calls.

use std::collections::BTreeMap;
use std::convert::Infallible;
use std::sync::Arc;

use scarlet_types::name::ModuleKey;

use super::*;
use crate::inline::{Cloned, Code, Parts, Passes, each};
use crate::specialise::Key;
use crate::split::{Split, split};
use scarlet_ir::intrinsic::Intrinsic;

mod clones;
mod loops;
mod random;
mod rests;

/// A program made by hand. Function 0 runs by itself.
#[derive(Default)]
struct Program {
    fns: Vec<(ModuleKey, CoreFn)>,
    tops: Vec<(ModuleKey, CoreFn)>,
    /// The types of which the end of a value can be seen.
    loud: Vec<RTy>,
}

/// What became of one of its functions.
struct Became {
    core: CoreFn,
    done: Done,
    locals: TiVec<LocalId, RTy>,
    within: crate::Within<Arc<Key>>,
}

/// What became of each.
struct All {
    of: BTreeMap<FuncIdx, Became>,
    /// The order they were gone over in, and whether something could be put in each.
    order: Vec<(u32, bool)>,
    /// Which copies there are, and how often one was made.
    clones: BTreeMap<FuncIdx, Key>,
    /// The rests of functions that were split, with the function of each.
    rests: BTreeMap<FuncIdx, FuncIdx>,
    tried: usize,
    /// What became of the toplevels.
    tops: Vec<Became>,
}

struct Simplify<'p> {
    program: &'p Program,
    pool: &'p ResolvedPool,
    consts: Consts,
    all: All,
}

impl Simplify<'_> {
    fn new<'p>(program: &'p Program, pool: &'p ResolvedPool) -> Simplify<'p> {
        Simplify {
            program,
            pool,
            consts: consts(),
            all: All {
                of: BTreeMap::new(),
                order: Vec::new(),
                clones: BTreeMap::new(),
                rests: BTreeMap::new(),
                tried: 0,
                tops: Vec::new(),
            },
        }
    }

    fn walks(
        &mut self,
        mut lowered: Lowered,
        body: Body,
        host: Option<Host<'_>>,
    ) -> (Lowered, Done) {
        let shapes = shapes();
        let around = Around {
            pool: self.pool,
            shapes: &shapes,
            quiet: &|ty| Ok(!self.program.loud.contains(&ty)),
        };
        let mut check = |core: &CoreFn, locals: &TiVec<LocalId, RTy>| {
            counted(self.pool, locals, core, body);
        };
        let consts = &mut self.consts;
        let done = walks(around, consts, &mut lowered, body, host, &mut check);
        (lowered, done)
    }
}

fn became(of: Lowered, done: Done) -> Became {
    let Lowered {
        core,
        locals,
        within,
        ..
    } = of;
    Became {
        core,
        done,
        locals,
        within,
    }
}

impl Passes for Simplify<'_> {
    type Error = Infallible;

    fn lower(&mut self, code: Code) -> Result<Lowered, Infallible> {
        Ok(match code {
            Code::Function(f) => lowered(self.program.fns[f.index()].1.clone()),
            Code::Top(i) => lowered(self.program.tops[i].1.clone()),
        })
    }

    fn walk_back(&mut self, lowered: Lowered) -> Result<Lowered, Infallible> {
        let shapes = shapes();
        let around = Around {
            pool: self.pool,
            shapes: &shapes,
            quiet: QUIET,
        };
        let walked = walked_back(around, &mut self.consts, lowered, Body::Function);
        Ok(walked.expect("it is well made"))
    }

    fn simplify(
        &mut self,
        code: Code,
        lowered: Lowered,
        host: Option<Host<'_>>,
    ) -> Result<(Lowered, Done), Infallible> {
        Ok(match code {
            Code::Function(f) => {
                self.all.order.push((f.0, host.is_some()));
                self.walks(lowered, Body::Function, host)
            }
            Code::Top(_) => self.walks(lowered, Body::Toplevel, host),
        })
    }

    fn simplify_clone(
        &mut self,
        lowered: Lowered,
        host: Host<'_>,
    ) -> Result<Option<(Lowered, Done)>, Infallible> {
        self.all.tried += 1;
        let most = host.most();
        let (lowered, done) = self.walks(lowered, Body::Function, Some(host));
        let full = held::most(&lowered.core) > most;
        Ok((!full).then_some((lowered, done)))
    }

    fn finish(&mut self, code: Code, simple: Lowered, done: Done) -> Result<(), Infallible> {
        let became = became(simple, done);
        match code {
            Code::Function(f) => {
                let before = self.all.of.insert(f, became);
                assert!(before.is_none(), "{f} is gone over twice");
            }
            Code::Top(_) => self.all.tops.push(became),
        }
        Ok(())
    }

    fn split(
        &mut self,
        f: FuncIdx,
        simple: &Lowered,
        first: usize,
    ) -> Result<Option<Split>, Infallible> {
        Ok(split(self.pool, simple, f, first).expect("it is well made"))
    }

    fn ends_quietly(&mut self, ty: RTy) -> Result<bool, Infallible> {
        Ok(!self.program.loud.contains(&ty))
    }

    fn finish_rest(
        &mut self,
        f: FuncIdx,
        of: FuncIdx,
        simple: Lowered,
        done: Done,
    ) -> Result<(), Infallible> {
        self.all.rests.insert(f, of);
        self.finish(Code::Function(f), simple, done)
    }

    fn finish_clone(
        &mut self,
        f: FuncIdx,
        of: &Cloned,
        simple: Lowered,
        done: Done,
    ) -> Result<(), Infallible> {
        let made = self.all.clones.len() + self.all.rests.len();
        assert_eq!(f.index(), self.program.fns.len() + made);
        self.all.clones.insert(f, of.key.clone());
        self.finish(Code::Function(f), simple, done)
    }
}

impl Program {
    fn with(mut self, params: &[(u32, RTy)], body: CoreExpr, ret_ty: RTy) -> Program {
        let params = params.iter().map(|(id, ty)| bind(*id, *ty)).collect();
        let f = func(params, body, ret_ty);
        self.fns.push((ModuleKey::main(), f));
        self
    }

    /// The last function is of this module.
    fn of(mut self, module: &str) -> Program {
        let path = module.split('/').map(String::from).collect();
        self.fns.last_mut().expect("there is one").0 = ModuleKey::of(&path);
        self
    }

    /// A toplevel.
    fn top(mut self, body: CoreExpr) -> Program {
        self.tops.push((ModuleKey::main(), func(vec![], body, INT)));
        self
    }

    fn parts(&self) -> (Parts, Vec<(ModuleKey, Lowered)>) {
        let each = |(module, f): &(ModuleKey, CoreFn)| (module.clone(), lowered(f.clone()));
        let tops: Vec<_> = self.tops.iter().map(each).collect();
        let fns = self.fns.iter().map(each).collect();
        (Parts::new(fns, &tops, Some(FuncIdx(0))), tops)
    }

    fn all(&self) -> All {
        let pool = pool();
        let mut passes = Simplify::new(self, &pool);
        let (parts, tops) = self.parts();
        let Ok(()) = each(parts, tops, &mut passes);
        let all = passes.all;
        assert_eq!(
            all.of.len(),
            self.fns.len() + all.clones.len() + all.rests.len()
        );
        all
    }

    /// What became of the function that runs by itself.
    fn first(&self) -> Became {
        let mut all = self.all();
        all.of.remove(&FuncIdx(0)).expect("it is there")
    }
}

impl Became {
    fn text(&self) -> String {
        self.core.body.to_string()
    }

    fn count(&self, of: &str) -> usize {
        self.text().matches(of).count()
    }

    fn rules(&self) -> String {
        let all = self.done.rules.to_string();
        let mut ours = all.split(", ").filter(|rule| rule.contains("inlined"));
        ours.next().map_or(String::new(), |first| {
            ours.fold(first.to_string(), |all, rule| all + ", " + rule)
        })
    }

    fn holds(&self) -> Vec<u32> {
        self.done.has.holds.iter().map(|f| f.0).collect()
    }
}

fn closure(f: u32, captures: &[u32]) -> Atom {
    Atom::Closure {
        func_idx: FuncIdx(f),
        captures: locals(captures),
    }
}

fn call_value(f: u32, of: &[u32]) -> Atom {
    Atom::Call {
        callee: Callee::Local(LocalId(f)),
        args: locals(of),
    }
}

fn capture(i: i32) -> Atom {
    Atom::Load(Load::Capture(CaptureIdx(i)))
}

fn add(a: u32, b: u32) -> Atom {
    prim(PrimOp::IntAdd, &[a, b])
}

/// `n` additions to `%0`, and its return.
fn adds(n: u32) -> CoreExpr {
    let lets = (1..=n).map(|i| (i, INT, add(i - 1, 0)));
    all(lets.collect(), ret(n))
}

/// A function of a `V` that takes each constructor's first field, or 0.
fn first_field() -> CoreExpr {
    switch(
        0,
        vec![
            (vec![0], all(vec![(1, INT, part(0, 0))], ret(1))),
            (vec![2], all(vec![(2, INT, part(0, 0))], ret(2))),
        ],
        Some(all(vec![(3, INT, constant(0))], ret(3))),
    )
}

#[test]
fn a_small_function_is_put_wherever_it_is_called() {
    let host = all(
        vec![(1, INT, call(1, &[0])), (2, INT, call(1, &[1]))],
        tail_call(Callee::Known(FuncIdx(1)), &[2]),
    );
    for (nodes, put) in [(1, true), (16, true), (17, false)] {
        let program = Program::default()
            .with(&[(0, INT)], host.clone(), INT)
            .with(&[(0, INT)], adds(nodes - 1), INT);
        let got = program.first();
        assert_eq!(got.count("call"), if put { 0 } else { 3 });
        assert_eq!(got.rules(), if put { "inlined small 3" } else { "" });
        let added = usize::try_from(3 * (nodes - 1)).unwrap();
        assert_eq!(got.count("IntAdd"), if put { added } else { 0 });
        assert_eq!(got.holds(), if put { vec![1] } else { vec![] });
        assert!(got.done.has.taken.is_empty());
    }
}

/// However large it is, a function that is called in one place is put there. It has its
/// own body all the same.
#[test]
fn a_function_that_is_called_in_one_place_is_put_there() {
    let program = Program::default()
        .with(&[(0, INT)], all(vec![(1, INT, call(1, &[0]))], ret(1)), INT)
        .with(&[(0, INT)], adds(500), INT);
    let got = program.all();
    let host = &got.of[&FuncIdx(0)];
    assert_eq!(host.rules(), "inlined one call 1");
    assert_eq!(host.count("IntAdd"), 500);
    assert_eq!(host.done.has.taken, [FuncIdx(1)].into());
    assert_eq!(got.of[&FuncIdx(1)].count("IntAdd"), 500);
    assert_eq!(got.order, [(0, true), (1, false)]);
    // One more place, and it is in neither.
    let twice = all(
        vec![(1, INT, call(1, &[0])), (2, INT, call(1, &[1]))],
        ret(2),
    );
    let program =
        Program::default()
            .with(&[(0, INT)], twice, INT)
            .with(&[(0, INT)], adds(500), INT);
    let got = program.all();
    assert_eq!(got.of[&FuncIdx(0)].rules(), "");
    assert_eq!(got.order, [(1, true), (0, true)]);
}

/// Where each function of a chain is called in one place, all of it is in the first, and
/// each is walked over there and by itself, and no more.
#[test]
fn a_chain_is_put_in_its_first() {
    let n = 400;
    let mut program = Program::default();
    for i in 0..n {
        let lets = vec![
            (1, INT, constant(1)),
            (2, INT, add(0, 1)),
            (3, INT, call(i + 1, &[2])),
            (4, INT, add(3, 3)),
        ];
        program = program.with(&[(0, INT)], all(lets, ret(4)), INT);
    }
    let program = program.with(&[(0, INT)], ret(0), INT);
    let got = program.all();
    let first = &got.of[&FuncIdx(0)];
    assert_eq!(first.count("call"), 0);
    assert_eq!(first.count("IntAdd"), 2 * usize::try_from(n).unwrap());
    let holds: Vec<u32> = (1..=n).collect();
    assert_eq!(first.holds(), holds);
    for i in 1..n {
        assert_eq!(got.of[&FuncIdx(i)].count("IntAdd"), 2, "{i}");
    }
}

/// Where each of them holds a value across the next, a function takes as many as may make it
/// hold more. The next is gone over by itself then, and takes those behind it.
#[test]
fn a_chain_that_holds_more_at_each_is_put_in_parts() {
    let n = 100;
    let mut program = Program::default();
    for i in 0..n {
        let lets = vec![(1, INT, call(i + 1, &[0])), (2, INT, add(1, 0))];
        program = program.with(&[(0, INT)], all(lets, ret(2)), INT);
    }
    let got = program.with(&[(0, INT)], ret(0), INT).all();
    let hosts: Vec<u32> = got.order.iter().filter(|o| o.1).map(|o| o.0).collect();
    let mut next = 0;
    for host in hosts {
        assert_eq!(host, next);
        let of = &got.of[&FuncIdx(host)];
        let holds = of.holds();
        let last = host + u32::try_from(holds.len()).unwrap();
        assert_eq!(holds, (host + 1..=last).collect::<Vec<_>>());
        assert!(
            holds.len() >= 12 && holds.len() <= 16 || last == n,
            "{last}"
        );
        assert_eq!(of.count("call"), usize::from(last < n));
        next = last + 1;
    }
    assert_eq!(next, n + 1);
    assert_eq!(got.order.len(), usize::try_from(n + 1).unwrap());
}

#[test]
fn what_calls_itself_is_put_nowhere() {
    // 0 calls 1 once, which calls 2 once, which calls 1. So 1 has 2 in it, and 0 has neither.
    let to = |f| all(vec![(1, INT, call(f, &[0]))], ret(1));
    let program = Program::default()
        .with(&[(0, INT)], to(1), INT)
        .with(&[(0, INT)], to(2), INT)
        .with(&[(0, INT)], to(1), INT)
        .all();
    let rules = program.of.values().map(Became::rules);
    assert_eq!(rules.collect::<Vec<_>>(), ["", "inlined in a ring 1", ""]);
    let itself = all(
        vec![(
            1,
            INT,
            Atom::Call {
                callee: Callee::Self_,
                args: locals(&[0]),
            },
        )],
        ret(1),
    );
    let program = Program::default()
        .with(&[(0, INT)], to(1), INT)
        .with(&[(0, INT)], itself, INT);
    assert_eq!(program.first().rules(), "");
}

/// A function that branches gives its value to a join. Where it is called last it
/// returns, and what it calls last is called last.
#[test]
fn a_function_that_branches_gives_its_value_to_a_join() {
    let goes_on = all(
        vec![(1, INT, call(1, &[0])), (2, INT, call(9, &[1, 1]))],
        ret(2),
    );
    let program = |host| {
        Program::default()
            .with(&[(0, V)], host, INT)
            .with(&[(0, V)], first_field(), INT)
    };
    let got = program(goes_on).first();
    assert_eq!(got.rules(), "inlined one call 1");
    assert_eq!(got.count("jump"), 3, "{}", got.text());
    assert_eq!(got.count("call fn#9"), 1);
    let got = program(tail_call(Callee::Known(FuncIdx(1)), &[0])).first();
    assert_eq!((got.count("jump"), got.count("ret")), (0, 3));
    // What it calls last is called and goes on, unless it is called last.
    let program = |host| {
        Program::default().with(&[(0, INT)], host, INT).with(
            &[(0, INT)],
            tail_call(Callee::Known(FuncIdx(9)), &[0, 0]),
            INT,
        )
    };
    let goes_on = all(vec![(1, INT, call(1, &[0])), (2, INT, add(1, 0))], ret(2));
    let got = lines_of(&program(goes_on).first());
    let want = ["call fn#9(%0, %0)", "IntAdd", "ret"];
    assert_eq!(got.len(), 3);
    assert!(got.iter().zip(want).all(|(l, want)| l.contains(want)));
    let got = program(tail_call(Callee::Known(FuncIdx(1)), &[0])).first();
    assert_eq!(lines_of(&got), ["tail call fn#9(%0, %0)"]);
}

fn lines_of(of: &Became) -> Vec<String> {
    of.text().lines().map(|l| l.trim().to_string()).collect()
}

/// A value that is made of what a function gives is not made where it is put.
#[test]
fn what_a_function_gives_is_known() {
    let pair = all(vec![(1, PAIR, tuple(&[0, 0]))], ret(1));
    let host = all(
        vec![
            (1, PAIR, call(1, &[0])),
            (2, INT, elem(1, 0)),
            (3, INT, call(9, &[2])),
        ],
        ret(3),
    );
    let program = Program::default()
        .with(&[(0, INT)], host, INT)
        .with(&[(0, INT)], pair, PAIR);
    let got = program.first();
    assert_eq!(got.count("MakeTuple"), 0);
    assert_eq!(lines_of(&got).len(), 2);
}

/// A lambda that is made and called once is put where it is called, whatever it is, and
/// what it captured is read there. Nothing makes it then.
#[test]
fn a_lambda_that_is_called_once_is_put_there() {
    // `f` takes %0 and captures two, and is in a cycle with what it is made in.
    let mut lets = vec![(1, INT, capture(1)), (2, ANY, capture(0))];
    lets.extend((3..100).map(|i| (i, INT, add(i - 1, 1))).skip(1));
    lets.insert(2, (3, INT, add(0, 1)));
    lets.push((100, ANY, call(0, &[99, 2])));
    let lambda = all(lets, ret(100));
    let host = |calls: u32| {
        let mut lets = vec![(2, FUN, closure(1, &[1, 0]))];
        lets.extend((0..calls).map(|i| (3 + i, ANY, call_value(2, &[0]))));
        all(lets, ret(3))
    };
    let program = |calls| {
        Program::default()
            .with(&[(0, INT), (1, ANY)], host(calls), ANY)
            .with(&[(0, INT)], lambda.clone(), ANY)
    };
    let got = program(1).first();
    assert_eq!(got.rules(), "inlined lambda made once 1");
    assert_eq!((got.count("closure"), got.count("capture")), (0, 0));
    assert_eq!(got.count("IntAdd"), 97);
    assert!(got.text().contains("call fn#0(%"), "{}", got.text());
    let got = program(2).first();
    assert_eq!((got.rules().as_str(), got.count("closure")), ("", 1));
    // One that goes anywhere else is not called once.
    let host = all(
        vec![
            (2, FUN, closure(1, &[1, 0])),
            (3, ANY, call(9, &[2])),
            (4, ANY, call_value(2, &[0])),
        ],
        ret(4),
    );
    let got = Program::default()
        .with(&[(0, INT), (1, ANY)], host, ANY)
        .with(&[(0, INT)], lambda, ANY)
        .first();
    assert_eq!((got.rules().as_str(), got.count("closure")), ("", 1));
}

/// One that is in a cycle is not copied, and one that calls itself is put nowhere.
#[test]
fn a_lambda_in_a_cycle_is_not_copied() {
    let host = |calls: u32| {
        let mut lets = vec![(2, FUN, closure(1, &[1]))];
        lets.extend((0..calls).map(|i| (3 + i, ANY, call_value(2, &[0]))));
        all(lets, ret(3))
    };
    let program = |calls, lambda: CoreExpr| {
        Program::default()
            .with(&[(0, INT), (1, ANY)], host(calls), ANY)
            .with(&[(0, INT)], lambda, ANY)
            .first()
    };
    let back = all(
        vec![(1, ANY, capture(0)), (2, ANY, call(0, &[0, 1]))],
        ret(2),
    );
    let got = program(2, back);
    assert_eq!((got.rules().as_str(), got.count("closure")), ("", 1));
    let again = Atom::Call {
        callee: Callee::Self_,
        args: locals(&[0]),
    };
    for itself in [again, Atom::Load(Load::SelfClosure)] {
        for calls in [1, 2] {
            let got = program(calls, all(vec![(2, ANY, itself.clone())], ret(2)));
            assert_eq!((got.rules().as_str(), got.count("closure")), ("", 1));
        }
    }
}

/// A lambda that is copied makes its own lambdas in each place, so each of those is made in
/// more than one, and is put nowhere whole.
#[test]
fn what_a_copied_lambda_makes_is_made_in_each_place() {
    // 0 calls 1 twice, and 1 makes 2, which is in a cycle with 0, and calls it.
    let host = all(
        vec![
            (2, FUN, closure(1, &[1])),
            (3, ANY, call_value(2, &[0])),
            (4, ANY, call_value(2, &[0])),
        ],
        ret(4),
    );
    let middle = all(
        vec![
            (1, ANY, capture(0)),
            (2, FUN, closure(2, &[1])),
            (3, ANY, call_value(2, &[0])),
        ],
        ret(3),
    );
    let inner = all(
        vec![(1, ANY, capture(0)), (2, ANY, call(0, &[0, 1]))],
        ret(2),
    );
    let got = Program::default()
        .with(&[(0, INT), (1, ANY)], host, ANY)
        .with(&[(0, INT)], middle, ANY)
        .with(&[(0, INT)], inner, ANY)
        .first();
    // All three are in a cycle, so the first call of 1 stays, and 1 is not called once.
    assert_eq!(got.rules(), "");
    // Where none is in one, the first of these is copied, and what it makes is large.
    let itself = all(
        vec![
            (1, INT, capture(0)),
            (2, FUN, closure(3, &[1])),
            (3, INT, call_value(2, &[0])),
        ],
        ret(3),
    );
    let host = all(
        vec![
            (2, FUN, closure(1, &[1])),
            (3, INT, call_value(2, &[0])),
            (4, INT, call_value(2, &[0])),
        ],
        ret(4),
    );
    let large = {
        let mut lets = vec![(100, INT, capture(0))];
        lets.extend((1..90).map(|i| (i, INT, add(i - 1, 100))));
        all(lets, ret(89))
    };
    let got = Program::default()
        .with(&[(0, INT), (1, INT)], host, INT)
        .with(&[(0, INT)], itself, INT)
        .with(&[(0, INT)], ret(0), INT)
        .with(&[(0, INT)], large, INT)
        .first();
    assert_eq!(got.rules(), "inlined lambda 2", "{}", got.text());
    assert_eq!(got.count("closure fn#3"), 2, "{}", got.text());
    assert_eq!(got.count("IntAdd"), 0);
}

/// What only one function names is gone over behind that, with what may be put in it, when
/// it was not put there, also where what names it was.
#[test]
fn what_stays_behind_is_gone_over_too() {
    let itself = |calls: u32| {
        let again = Atom::Call {
            callee: Callee::Self_,
            args: locals(&[0]),
        };
        all(vec![(1, INT, call(calls, &[0])), (2, INT, again)], ret(2))
    };
    let to = |f: u32| all(vec![(1, INT, call(f, &[0]))], ret(1));
    // 0 names 1 and nothing else does. 1 names 2, which calls itself.
    let program = Program::default()
        .with(&[(0, INT)], to(1), INT)
        .with(&[(0, INT)], to(2), INT)
        .with(&[(0, INT)], itself(3), INT)
        .with(&[(0, INT)], adds(40), INT);
    let got = program.all();
    assert_eq!(got.of[&FuncIdx(0)].holds(), [1]);
    assert_eq!(got.of[&FuncIdx(2)].holds(), [3]);
    assert_eq!(got.order[..2], [(0, true), (2, true)]);
    // The same of one that the first names itself.
    let program = Program::default()
        .with(&[(0, INT)], to(1), INT)
        .with(&[(0, INT)], itself(2), INT)
        .with(&[(0, INT)], adds(40), INT);
    let got = program.all();
    assert_eq!(got.of[&FuncIdx(1)].holds(), [2]);
}

/// A function that the VM does not run yet stops when it is called, so it is put nowhere.
#[test]
fn a_function_that_stops_is_called() {
    let body = |intrinsic| {
        let rhs = Atom::Intrinsic {
            intrinsic,
            args: Vec::new(),
        };
        all(vec![(1, INT, rhs)], ret(1))
    };
    for (intrinsic, put) in [
        (Intrinsic::InternalCellsMade, true),
        (Intrinsic::InternalLiveSubjects, false),
    ] {
        for lambda in [false, true] {
            let host = match lambda {
                true => vec![(1, FUN, closure(1, &[])), (2, INT, call_value(1, &[0]))],
                false => vec![(2, INT, call(1, &[0]))],
            };
            let got = Program::default()
                .with(&[(0, INT)], all(host, ret(2)), INT)
                .with(&[(0, INT)], body(intrinsic), INT)
                .first();
            assert_eq!(!got.holds().is_empty(), put, "{intrinsic:?} {lambda}");
        }
    }
}

/// One that is not in a cycle and not large is copied to each place that calls it.
#[test]
fn a_lambda_that_is_not_large_is_copied() {
    for (nodes, put) in [(60, true), (61, false)] {
        let mut lets = vec![(100, INT, capture(0))];
        lets.extend((1..nodes - 1).map(|i| (i, INT, add(i - 1, 100))));
        let lambda = all(lets, ret(nodes - 2));
        let host = all(
            vec![
                (1, FUN, closure(1, &[0])),
                (2, INT, call_value(1, &[0])),
                (3, INT, call_value(1, &[2])),
            ],
            ret(3),
        );
        let got = Program::default()
            .with(&[(0, INT)], host, INT)
            .with(&[(0, INT)], lambda, INT)
            .first();
        assert_eq!(got.count("closure"), if put { 0 } else { 1 });
        // The second is the only call left when the first has been put, and is of one that
        // is elsewhere all the same.
        assert_eq!(got.rules(), if put { "inlined lambda 2" } else { "" });
        assert!(got.done.has.taken.is_empty());
    }
}

/// A function that only a lambda names is called by each copy of the lambda, so it is gone
/// over like any other, and is in none of them.
#[test]
fn what_a_copied_lambda_calls_is_gone_over() {
    for calls in [1, 2] {
        // 0 calls 1 so often, which calls 2, which is large and calls 3.
        let mut host = vec![(1, FUN, closure(1, &[]))];
        host.extend((2..2 + calls).map(|i| (i, INT, call_value(1, &[0]))));
        let mut large: Vec<_> = (1..80).map(|i| (i, INT, add(i - 1, 0))).collect();
        large.extend((80..84).map(|i| (i, INT, call(3, &[i - 1]))));
        let got = Program::default()
            .with(&[(0, INT)], all(host, ret(1 + calls)), INT)
            .with(&[(0, INT)], all(vec![(1, INT, call(2, &[0]))], ret(1)), INT)
            .with(&[(0, INT)], all(large, ret(83)), INT)
            .with(&[(0, INT)], adds(3), INT)
            .all();
        let first = &got.of[&FuncIdx(0)];
        let once = calls == 1;
        let want = match once {
            true => "inlined small 4, inlined one call 1, inlined lambda made once 1",
            false => "inlined lambda 2",
        };
        assert_eq!(first.rules(), want);
        assert_eq!(first.count("call fn#2"), if once { 0 } else { 2 });
        // It has what it calls in it where it is called.
        let in_host = |f: u32| got.order.contains(&(f, true));
        assert_eq!((in_host(2), in_host(3)), (!once, true));
        let of = &got.of[&FuncIdx(2)];
        assert_eq!(of.count("call fn#3"), if once { 4 } else { 0 });
        // So has the lambda by itself, which takes nothing that its copies call.
        assert_eq!(got.of[&FuncIdx(1)].count("call fn#2"), 1);
    }
}

/// A function that is handed a lambda that is made here is put there when it is not
/// large, and then the lambda is called here.
#[test]
fn a_function_that_is_handed_a_lambda_is_put_there() {
    for (nodes, put) in [(60, true), (61, false)] {
        // It calls what it is handed, and is called in two places.
        let mut lets = vec![(100, INT, call_value(1, &[0]))];
        lets.extend((101..99 + nodes).map(|i| (i, INT, add(i - 1, 0))));
        let takes = all(lets, ret(98 + nodes));
        let host = all(
            vec![
                (2, FUN, closure(2, &[])),
                (3, INT, call(1, &[0, 2])),
                (4, INT, call(1, &[0, 1])),
                (5, INT, add(3, 4)),
            ],
            ret(5),
        );
        let got = Program::default()
            .with(&[(0, INT), (1, FUN)], host, INT)
            .with(&[(0, INT), (1, FUN)], takes, INT)
            .with(&[(0, INT)], adds(20), INT)
            .first();
        let want = if put {
            "inlined handed a lambda 1, inlined lambda made once 1"
        } else {
            ""
        };
        assert_eq!(got.rules(), want, "{}", got.text());
        assert_eq!(got.count("closure"), usize::from(!put));
    }
}

/// A function in which a sum is worked out once counts as large as it was before, and so does one
/// that has it in it. So what is put where does not depend on it.
#[test]
fn a_sum_that_is_worked_out_once_still_counts() {
    let twice = |f: u32| {
        let calls = vec![(1, INT, call(f, &[0])), (2, INT, call(f, &[1]))];
        all(calls, ret(2))
    };
    let mul = |a, b| prim(PrimOp::IntMul, &[a, b]);
    let chain = |from: u32, n: u32| (from + 1..=from + n).map(move |i| (i, INT, mul(i - 1, 0)));
    let sums = vec![
        (10, INT, add(0, 0)),
        (11, INT, add(0, 0)),
        (12, INT, mul(10, 11)),
    ];
    for (n, put) in [(12, true), (13, false)] {
        let body = all(
            sums.iter().cloned().chain(chain(12, n)).collect(),
            ret(12 + n),
        );
        let got = Program::default()
            .with(&[(0, INT)], twice(1), INT)
            .with(&[(0, INT)], body, INT)
            .all();
        assert_eq!(got.of[&FuncIdx(1)].count("IntAdd"), 1);
        assert_eq!(got.of[&FuncIdx(0)].count("call"), if put { 0 } else { 2 });
        let has = all(
            [(12, INT, call(2, &[0]))]
                .into_iter()
                .chain(chain(12, n))
                .collect(),
            ret(12 + n),
        );
        let got = Program::default()
            .with(&[(0, INT)], twice(1), INT)
            .with(&[(0, INT)], has, INT)
            .with(&[(0, INT)], all(sums.clone(), ret(12)), INT)
            .with(&[(0, INT)], twice(2), INT)
            .top(all(
                vec![(0, INT, constant(1)), (1, INT, call(3, &[0]))],
                ret(1),
            ))
            .all();
        assert_eq!(got.of[&FuncIdx(1)].holds(), [2]);
        assert_eq!(got.of[&FuncIdx(0)].count("call"), if put { 0 } else { 2 });
    }
}

/// What is made of a function that captures nothing is called by its name.
#[test]
fn a_function_that_is_known_is_called_by_its_name() {
    let host = all(
        vec![
            (1, FUN, closure(1, &[])),
            (2, INT, call_value(1, &[0])),
            (3, INT, call(9, &[1])),
            (4, INT, add(2, 3)),
        ],
        iff(5, ret(4), tail_call(Callee::Local(local(1)), &[4])),
    );
    let got = Program::default()
        .with(&[(0, INT), (5, BOOL)], host, INT)
        .with(&[(0, INT)], adds(100), INT)
        .first();
    assert!(got.done.rules.to_string().contains("called by name 2"));
    assert_eq!(got.count("call fn#1"), 2);
    // One that captures something has to be called as what it is.
    let host = all(
        vec![
            (1, FUN, closure(1, &[0])),
            (2, INT, call_value(1, &[0])),
            (3, INT, call_value(1, &[0])),
        ],
        ret(3),
    );
    let got = Program::default()
        .with(&[(0, INT)], host, INT)
        .with(&[(0, INT)], adds(100), INT)
        .first();
    assert_eq!((got.count("call %1"), got.rules().as_str()), (2, ""));
}

/// A frame that calls a value last gives way to what it calls, and one that goes on is there
/// until the call is over. So a function that does the first is put where it goes on only
/// when what it calls is put there too, or is called by its name.
#[test]
fn what_gives_way_is_put_where_nothing_goes_on() {
    let applies = tail_call(Callee::Local(local(1)), &[0]);
    let host = |made: Vec<(u32, RTy, Atom)>, last: bool| {
        if last {
            return all(made, tail_call(Callee::Known(FuncIdx(1)), &[0, 2]));
        }
        let mut lets = made;
        lets.push((3, INT, call(1, &[0, 2])));
        lets.push((4, INT, call(1, &[3, 2])));
        all(lets, ret(4))
    };
    let got = |made: Vec<(u32, RTy, Atom)>, last, large| {
        let mut params = vec![(0, INT), (1, ANY)];
        if made.is_empty() {
            params.push((2, FUN));
        }
        Program::default()
            .with(&params, host(made, last), INT)
            .with(&[(0, INT), (1, FUN)], applies.clone(), INT)
            .with(
                &[(0, INT)],
                all(
                    vec![(400, ANY, capture(0)), (401, ANY, call(9, &[400]))],
                    adds(if large { 100 } else { 5 }),
                ),
                INT,
            )
            .with(&[(0, INT)], adds(100), INT)
            .first()
    };
    // Nothing is known of what it is handed.
    assert_eq!(got(vec![], false, false).rules(), "");
    assert_eq!(got(vec![], true, false).rules(), "inlined one call 1");
    // It is a lambda, which is copied, or is too large for that.
    let lambda = || vec![(2, FUN, closure(2, &[1]))];
    let small = got(lambda(), false, false);
    assert_eq!(small.count("call %"), 0);
    let large = got(lambda(), false, true);
    assert_eq!((large.rules().as_str(), large.count("call fn#1")), ("", 2));
    // What a function has come to call last counts, and not what it called before.
    let passes_on = tail_call(Callee::Known(FuncIdx(2)), &[0, 1]);
    let host = all(
        vec![(3, INT, call(1, &[0, 2])), (4, INT, call(1, &[3, 2]))],
        ret(4),
    );
    let further = Program::default()
        .with(&[(0, INT), (2, FUN)], host, INT)
        .with(&[(0, INT), (1, FUN)], passes_on, INT)
        .with(&[(0, INT), (1, FUN)], applies.clone(), INT)
        .all();
    assert_eq!(further.of[&FuncIdx(1)].rules(), "inlined one call 1");
    assert_eq!(further.of[&FuncIdx(0)].rules(), "");
    // It holds nothing.
    let plain = got(vec![(2, FUN, closure(3, &[]))], false, true);
    assert_eq!(plain.count("call fn#1"), 0);
    assert_eq!(plain.count("call fn#3"), 2);
}

/// What is taken is put in one place, and code goes only where it may.
#[test]
fn code_goes_only_where_it_may() {
    let to = |f: u32| all(vec![(1, INT, call(f, &[0]))], ret(1));
    for (caller, callee, put) in [
        ("main", "main", true),
        ("main", "scarlet/array", true),
        ("main", "scarlet", true),
        ("scarlet/json", "scarlet/array", true),
        ("main", "other", false),
        ("other", "main", false),
        ("scarlet/array", "main", false),
        ("main", "scarlets/array", false),
    ] {
        // By each rule: it is small, it is called once, it is a lambda.
        let small = Program::default()
            .with(
                &[(0, INT)],
                all(
                    vec![(1, INT, call(1, &[0])), (2, INT, call(1, &[1]))],
                    ret(2),
                ),
                INT,
            )
            .of(caller)
            .with(&[(0, INT)], adds(2), INT)
            .of(callee);
        let once = Program::default()
            .with(&[(0, INT)], to(1), INT)
            .of(caller)
            .with(&[(0, INT)], adds(40), INT)
            .of(callee);
        let lambda = Program::default()
            .with(
                &[(0, INT)],
                all(
                    vec![(1, FUN, closure(1, &[0])), (2, INT, call_value(1, &[0]))],
                    ret(2),
                ),
                INT,
            )
            .of(caller)
            .with(&[(0, INT)], adds(40), INT)
            .of(callee);
        for program in [small, once, lambda] {
            let got = program.first();
            assert_eq!(!got.holds().is_empty(), put, "{caller} {callee}");
            assert_eq!(got.count("call") == 0, put, "{caller} {callee}");
        }
    }
}

/// What a function came to be is what is put further on, and what it holds is held there.
#[test]
fn what_was_put_in_one_is_put_further_on() {
    let twice = |f: u32| {
        all(
            vec![(1, INT, call(f, &[0])), (2, INT, call(f, &[1]))],
            ret(2),
        )
    };
    let program = Program::default()
        .with(&[(0, INT)], twice(1), INT)
        .with(&[(0, INT)], twice(2), INT)
        .with(&[(0, INT)], adds(1), INT);
    let got = program.all();
    assert_eq!(got.of[&FuncIdx(1)].holds(), [2]);
    assert_eq!(got.of[&FuncIdx(0)].holds(), [1, 2]);
    assert_eq!(got.of[&FuncIdx(0)].count("IntAdd"), 4);
    assert_eq!(got.order, [(2, true), (1, true), (0, true)]);
}

/// A function that has many others in it is not copied, so that a chain of functions that
/// only call the next does not say all of what is behind it in each.
#[test]
fn what_has_many_in_it_is_called() {
    let n = 400;
    let mut program = Program::default();
    // Function `2 * i` only calls the next of these, and the one behind it does too, so
    // that none of them is called in one place.
    for i in 0..n {
        let next = 2 * i + 2;
        let last = tail_call(Callee::Known(FuncIdx(next)), &[0]);
        program = program.with(&[(0, INT)], last, INT);
        let lets = vec![(1, INT, call(next, &[0])), (2, INT, call(next + 1, &[1]))];
        program = program.with(&[(0, INT)], all(lets, ret(2)), INT);
    }
    let program = program.with(&[(0, INT)], ret(0), INT);
    let mut program = program.with(&[(0, INT)], ret(0), INT);
    // The first starts both.
    program.fns[0].1.body = all(
        vec![(1, INT, call(2, &[0])), (2, INT, call(1, &[1]))],
        ret(2),
    );
    let got = program.all();
    let holds = |of: &Became| of.done.has.holds.len();
    let most = got.of.iter().filter(|(f, _)| f.0 % 2 == 0 && f.0 > 0);
    let most = most.map(|(_, became)| holds(became)).max();
    assert!(most >= Some(60) && most <= Some(65), "{most:?}");
}

/// A fan that would double at each level stops where it is no more small, and one of
/// lambdas where there is no more room.
#[test]
fn what_would_double_does_not_grow_without_end() {
    let levels = 30;
    let mut program = Program::default();
    for i in 0..levels {
        let lets = vec![
            (1, INT, call(i + 1, &[0])),
            (2, INT, call(i + 1, &[1])),
            (3, INT, add(1, 2)),
        ];
        program = program.with(&[(0, INT)], all(lets, ret(3)), INT);
    }
    let got = program.with(&[(0, INT)], adds(3), INT).all();
    let largest = got.of.values().map(|b| b.text().lines().count()).max();
    assert!(largest < Some(40), "{largest:?}");
    // Each calls the next twice with what it is handed, and the first hands a lambda.
    let mut program = Program::default().with(
        &[(0, INT)],
        all(
            vec![(1, FUN, closure(1, &[0])), (2, INT, call(2, &[0, 1]))],
            ret(2),
        ),
        INT,
    );
    program = program.with(
        &[(0, INT)],
        all(vec![(1, INT, capture(0)), (2, INT, add(0, 1))], ret(2)),
        INT,
    );
    for i in 2..levels {
        let next = |of: u32| call(i + 1, &[of, 1]);
        let lets = vec![(2, INT, next(0)), (3, INT, next(2)), (4, INT, add(2, 3))];
        program = program.with(&[(0, INT), (1, FUN)], all(lets, ret(4)), INT);
    }
    let last = all(vec![(2, INT, call_value(1, &[0]))], ret(2));
    let got = program.with(&[(0, INT), (1, FUN)], last, INT).all();
    let largest = got.of.values().map(|b| b.text().lines().count()).max();
    assert!(largest > Some(1000) && largest < Some(7000), "{largest:?}");
}

#[test]
fn a_function_that_is_full_takes_no_more() {
    let large = std::thread::Builder::new().stack_size(64 << 20);
    let run = large.spawn(|| {
        let lets = (1..=2000).map(|i| (i, INT, call(1, &[i - 1])));
        let got = Program::default()
            .with(&[(0, INT)], all(lets.collect(), ret(2000)), INT)
            .with(&[(0, INT)], adds(9), INT)
            .first();
        let (put, left) = (got.count("IntAdd") / 9, got.count("call"));
        assert_eq!(put + left, 2000);
        // 2,001 nodes are its own, and each that is put is 10.
        assert_eq!(put, 99);
    });
    run.expect("a thread").join().expect("it ends");
}

/// Where functions that branch are called one in another they nest no deeper than passes
/// can go, and the rest are called.
#[test]
fn what_is_put_is_no_deep_nest() {
    let large = std::thread::Builder::new().stack_size(16 << 20);
    let run = large.spawn(|| {
        for last in [false, true] {
            let n = 300;
            let mut program = Program::default();
            for i in 0..n {
                let then = match last {
                    true => tail_call(Callee::Known(FuncIdx(i + 1)), &[0, 1]),
                    false => all(
                        vec![(2, ANY, call(i + 1, &[0, 1])), (3, ANY, call(900, &[2]))],
                        ret(3),
                    ),
                };
                let other = all(vec![(4, ANY, call(901, &[1]))], ret(4));
                let body = all(vec![(5, BOOL, call(902, &[0]))], iff(5, other, then));
                program = program.with(&[(0, BOOL), (1, ANY)], body, ANY);
            }
            let got = program.with(&[(0, BOOL), (1, ANY)], ret(1), ANY).all();
            let depth = |of: &Became| {
                let text = of.text();
                let deep = text.lines().map(|l| l.len() - l.trim_start().len());
                deep.max().unwrap_or(0) / 2
            };
            let deepest = got.of.values().map(depth).max().unwrap();
            assert!((40..=140).contains(&deepest), "{deepest}");
        }
    });
    run.expect("a thread").join().expect("it ends");
}

/// Where a function is put, its type variables are what the call says they are.
#[test]
fn a_type_variable_is_what_it_is_at_the_call() {
    // It gives the first of two, or asks another for one.
    let body = iff(1, ret(0), all(vec![(2, VAR, call(9, &[0]))], ret(2)));
    let host = all(
        vec![
            (2, FLOAT, call(1, &[0, 1])),
            (3, FLOAT, prim(PrimOp::FloatNeg, &[2])),
        ],
        ret(3),
    );
    let got = Program::default()
        .with(&[(0, FLOAT), (1, BOOL)], host, FLOAT)
        .with(&[(0, VAR), (1, BOOL)], body, VAR)
        .first();
    let text = got.text();
    let line = text.lines().find(|l| l.contains("call fn#9")).unwrap();
    assert!(line.contains(&format!(":{FLOAT} = ")), "{text}");
    // So does what it gives alone, and what it is passed alone.
    let host = || {
        all(
            vec![(2, FLOAT, call(1, &[0])), (3, FLOAT, call(8, &[2]))],
            ret(3),
        )
    };
    let of = |ty, param, body: CoreExpr, gives| {
        let got = Program::default()
            .with(&[(0, ty)], host(), FLOAT)
            .with(&[(0, param)], body, gives)
            .first();
        got.text()
    };
    let asks = |ty, gives: Vec<(u32, RTy, Atom)>| {
        let mut lets = vec![(1, ty, call(9, &[0]))];
        lets.extend(gives);
        let last = lets.len();
        all(lets, ret(u32::try_from(last).unwrap()))
    };
    let typed = |text: &str, of: &str, ty: RTy| {
        let line = text.lines().find(|l| l.contains(of));
        let line = line.unwrap_or_else(|| panic!("no {of} in {text}"));
        assert!(line.contains(&format!(":{ty} = ")), "{text}");
    };
    typed(&of(INT, INT, asks(VAR, vec![]), VAR), "call fn#9", FLOAT);
    let passed = asks(VAR, vec![(2, FLOAT, call(7, &[1]))]);
    typed(&of(BOOL, VAR, passed, FLOAT), "call fn#9", BOOL);
    // One that the call does not say stays, and what it gives is copied to a local of the
    // type that it is here. So is what it is passed, where nothing is known of that.
    let text = of(INT, INT, asks(VAR2, vec![]), VAR);
    typed(&text, "call fn#9", VAR2);
    let copied = |text: &str| text.lines().any(|l| l.contains(&format!(":{FLOAT} = %")));
    assert!(copied(&text), "{text}");
    let text = of(VAR2, FLOAT, asks(FLOAT, vec![]), FLOAT);
    assert!(copied(&text), "{text}");
    // The same where the call is the last, and its value is the caller's.
    let last = tail_call(Callee::Known(FuncIdx(1)), &[0]);
    let got = Program::default()
        .with(&[(0, INT)], last, FLOAT)
        .with(&[(0, INT)], asks(VAR2, vec![]), VAR)
        .first();
    assert!(copied(&got.text()), "{}", got.text());
}

/// What has its one call in a function is put there as long as that does not come to hold
/// much more for it, and less the fewer of its runs may come to the call.
#[test]
fn a_body_that_would_make_a_function_hold_much_more_is_called() {
    // It makes so many values and then passes them to what nobody knows.
    let many = |from: u32, n: u32, gives: u32| {
        let lets = (from..from + n).map(|i| (i, ANY, call(900, &[])));
        let names: Vec<u32> = (from..from + n).collect();
        lets.chain([(gives, ANY, call(901, &names))])
            .collect::<Vec<_>>()
    };
    // Function 0 holds eight, and then as many as `across` while it calls 1, behind a branch
    // that halves what comes there so often. It is large.
    let host = |halves: u32, across: u32| {
        let mut first = many(10, 8, 1);
        first.extend((0..across).map(|i| (30 + i, ANY, call(902, &[1]))));
        first.extend((40..60).map(|i| (i, ANY, call(904, &[]))));
        let names: Vec<u32> = (30..30 + across).collect();
        let calls = vec![(2, ANY, call(1, &[1])), (3, ANY, call(903, &names))];
        let mut end = all(calls, ret(3));
        for i in 0..halves {
            let cond = 60 + i;
            end = all(vec![(cond, BOOL, call(905, &[]))], iff(cond, ret(1), end));
        }
        all(first, end)
    };
    let is_put = |halves: u32, across: u32, n: u32| {
        let got = Program::default()
            .with(&[(0, ANY)], host(halves, across), ANY)
            .with(&[(0, ANY)], all(many(1, n, 80), ret(80)), ANY)
            .first();
        got.holds() == [1]
    };
    // The most values that the callee may hold.
    let most = |halves: u32, across: u32| {
        let put: Vec<u32> = (1..60).filter(|n| is_put(halves, across, *n)).collect();
        let last = *put.last().expect("one is put");
        assert_eq!(put, (1..=last).collect::<Vec<_>>());
        last
    };
    let all_come = most(0, 0);
    assert!((22..=26).contains(&all_come), "{all_come}");
    // Half as much more where half may come there, and so on, and no more in the end.
    for (halves, less) in [(1, 8), (2, 12), (3, 14), (4, 15), (5, 16), (70, 16)] {
        assert_eq!(most(halves, 0), all_come - less, "{halves}");
    }
    // What is held across the call is held with it.
    for (across, less) in [(1, 1), (4, 4)] {
        assert_eq!(most(0, across), all_come - less, "{across}");
        assert_eq!(most(1, across), all_come - 8 - less, "{across}");
    }
    // So is what is held across the call of what calls it.
    let is_put = |around: CoreExpr, first: u32, n: u32| {
        let mut lets = (1..=first)
            .map(|i| (i, ANY, call(900, &[])))
            .collect::<Vec<_>>();
        lets.push((20, ANY, call(2, &[0])));
        let names: Vec<u32> = (1..=first).collect();
        lets.push((21, ANY, call(901, &names)));
        let got = Program::default()
            .with(&[(0, ANY)], around, ANY)
            .with(&[(0, ANY)], all(lets, ret(21)), ANY)
            .with(&[(0, ANY)], all(many(1, n, 80), ret(80)), ANY)
            .first();
        got.holds()
    };
    for (halves, across, less) in [(0, 0, 4), (0, 3, 7), (1, 0, 12), (1, 1, 13)] {
        let of = |n| is_put(host(halves, across), 4, n);
        assert_eq!(of(all_come - less), [1, 2], "{halves} {across}");
        assert_eq!(of(all_come - less + 1), [1], "{halves} {across}");
    }
}

/// The same of a large lambda that is made once and called once.
#[test]
fn a_lambda_that_would_make_a_function_hold_much_more_is_called() {
    for (n, put) in [(5, true), (40, false)] {
        // It holds `n` values and is large.
        let mut lets: Vec<_> = (1..=n).map(|i| (i, ANY, call(900, &[]))).collect();
        lets.extend((100..170).map(|i| (i, ANY, call(901, &[0]))));
        let names: Vec<u32> = (1..=n).collect();
        lets.push((200, ANY, call(902, &names)));
        let host = all(
            vec![(1, FUN, closure(1, &[])), (2, ANY, call_value(1, &[0]))],
            ret(2),
        );
        let got = Program::default()
            .with(&[(0, INT)], host, ANY)
            .with(&[(0, INT)], all(lets, ret(200)), ANY)
            .first();
        let want = if put {
            "inlined lambda made once 1"
        } else {
            ""
        };
        assert_eq!(got.rules(), want);
        // It captures nothing, so it is called by its name then.
        assert_eq!(got.count("call fn#1("), usize::from(!put));
    }
}

/// What only one function names is walked back over for that, and is as it would be when it
/// is not put there. A part that is read for nothing but a join that nothing jumps to says
/// what an update of its value holds.
#[test]
fn what_was_walked_back_over_is_as_it_would_be() {
    let (pool, shapes) = (pool(), shapes());
    let around = Around {
        pool: &pool,
        shapes: &shapes,
        quiet: QUIET,
    };
    let dead = all(vec![(5, INT, call(900, &[4]))], ret(5));
    let body = all(
        vec![(6, ANY, part(2, 1)), (7, INT, call(901, &[6]))],
        ret(7),
    );
    let body = all(
        vec![(2, S, update(0, s(), &[(0, 1)])), (4, ANY, part(0, 1))],
        join(0, vec![bind(3, INT)], body, dead),
    );
    let f = func(vec![bind(0, S), bind(1, INT)], body, INT);
    let simple = |walked: bool| {
        let mut f = lowered(f.clone());
        let mut consts = consts();
        if walked {
            let body = Body::Function;
            f = walked_back(around, &mut consts, f, body).expect("it is well made");
        }
        let done = simplify(around, &mut consts, &mut f, Body::Function, None);
        assert!(matches!(done, Ok(Outcome::Done(_))));
        f.core.to_string()
    };
    assert_eq!(simple(true), simple(false));
    assert!(!simple(true).contains("update"), "{}", simple(true));
}

/// A small function that is put wherever it is called is given nothing that would make it
/// large, where it may do without. One that is called once is.
#[test]
fn a_small_function_that_is_copied_stays_small() {
    let program = |calls: u32, branch: bool, nodes: u32| {
        // The first is large.
        let lets = (1..=calls).map(|i| (i, INT, call(1, &[i - 1])));
        let more = (20..40).map(|i| (i, INT, call(901, &[0])));
        let lets = lets.chain(more).collect();
        let body = all(vec![(1, INT, call(2, &[0]))], ret(1));
        let body = match branch {
            true => all(vec![(2, BOOL, call(900, &[0]))], iff(2, ret(0), body)),
            false => body,
        };
        Program::default()
            .with(&[(0, INT)], all(lets, ret(calls)), INT)
            .with(&[(0, INT)], body, INT)
            .with(&[(0, INT)], adds(nodes - 1), INT)
            .all()
    };
    let rules = |calls, branch, nodes| {
        let got = program(calls, branch, nodes);
        (
            got.of[&FuncIdx(0)].rules(),
            got.of[&FuncIdx(1)].rules(),
            got.of[&FuncIdx(0)].count("call fn#2"),
        )
    };
    let (small, one) = ("inlined small 2".to_string(), "inlined one call 1");
    // Two nodes, or five with the branch, and those of the other.
    assert_eq!(rules(2, true, 11), (small.clone(), one.into(), 0));
    assert_eq!(rules(2, true, 30), (small, String::new(), 2));
    // Together they would be large, and the other is small by itself.
    let twice = "inlined small 4".to_string();
    assert_eq!(rules(2, true, 12), (twice, String::new(), 0));
    // All that call it come there.
    assert_eq!(rules(2, false, 30), (String::new(), one.into(), 0));
    // It is in one place, so it is not copied.
    let both = "inlined one call 2".to_string();
    assert_eq!(rules(1, true, 30), (both, String::new(), 0));
}

/// A function that would hold too much with what is copied to it is as it would be without.
#[test]
fn a_function_that_would_hold_too_much_is_taken_back() {
    let (pool, shapes) = (pool(), shapes());
    let around = Around {
        pool: &pool,
        shapes: &shapes,
        quiet: QUIET,
    };
    // Function 0 holds so many values across two calls of 1, which is small and holds `n`.
    let full = |n: u32, own: u32| {
        let many = |from: u32, n: u32| (from..from + n).map(|i| (i, ANY, call(900, &[])));
        let names = |from: u32, n: u32| (from..from + n).collect::<Vec<u32>>();
        let calls = [(1, ANY, call(1, &[0])), (2, ANY, call(1, &[1]))];
        let last = (3, ANY, call(901, &names(10, own)));
        let host = all(many(10, own).chain(calls).chain([last]).collect(), ret(3));
        let gives = (90, ANY, call(901, &names(10, n)));
        let small = all(many(10, n).chain([gives]).collect(), ret(90));
        let program = Program::default()
            .with(&[(0, ANY)], host, ANY)
            .with(&[(0, ANY)], small, ANY);
        let mut got = Took {
            around,
            consts: consts(),
            full: None,
        };
        let (parts, tops) = program.parts();
        let Ok(()) = each(parts, tops, &mut got);
        got.full.expect("it was gone over")
    };
    // Up to 16, or up to twice what it held.
    for (n, own, is_full) in [
        (12, 2, false),
        (14, 2, true),
        (14, 7, true),
        (14, 16, false),
        (14, 180, false),
        (14, 190, true),
    ] {
        assert_eq!(full(n, own), is_full, "{n} {own}");
    }
}

/// Says whether function 0 is too full with what is put in it.
struct Took<'p> {
    around: Around<'p>,
    consts: Consts,
    full: Option<bool>,
}

impl Passes for Took<'_> {
    type Error = Infallible;

    fn lower(&mut self, code: Code) -> Result<Lowered, Infallible> {
        panic!("{code:?} is lowered again")
    }

    fn simplify_clone(
        &mut self,
        _: Lowered,
        _: Host<'_>,
    ) -> Result<Option<(Lowered, Done)>, Infallible> {
        panic!("there are no copies")
    }

    fn finish_clone(
        &mut self,
        _: FuncIdx,
        _: &Cloned,
        _: Lowered,
        _: Done,
    ) -> Result<(), Infallible> {
        panic!("there are no copies")
    }

    fn walk_back(&mut self, lowered: Lowered) -> Result<Lowered, Infallible> {
        Ok(lowered)
    }

    fn simplify(
        &mut self,
        code: Code,
        mut lowered: Lowered,
        host: Option<Host<'_>>,
    ) -> Result<(Lowered, Done), Infallible> {
        let (around, consts) = (self.around, &mut self.consts);
        let got = simplify(around, consts, &mut lowered, Body::Function, host);
        let done = match got.expect("it is well made") {
            Outcome::Done(done) => Some(done),
            Outcome::Full { .. } => None,
        };
        if code == Code::Function(FuncIdx(0)) {
            self.full = Some(done.is_none());
        }
        Ok((lowered, done.unwrap_or_default()))
    }

    fn finish(&mut self, _: Code, _: Lowered, _: Done) -> Result<(), Infallible> {
        Ok(())
    }

    fn split(&mut self, _: FuncIdx, _: &Lowered, _: usize) -> Result<Option<Split>, Infallible> {
        Ok(None)
    }

    fn ends_quietly(&mut self, _: RTy) -> Result<bool, Infallible> {
        Ok(true)
    }

    fn finish_rest(
        &mut self,
        _: FuncIdx,
        _: FuncIdx,
        _: Lowered,
        _: Done,
    ) -> Result<(), Infallible> {
        panic!("nothing is split")
    }
}

/// What cannot be put anywhere is refused.
#[test]
fn a_body_that_is_not_well_made_is_refused() {
    let (pool, shapes) = (pool(), shapes());
    let around = Around {
        pool: &pool,
        shapes: &shapes,
        quiet: QUIET,
    };
    struct Tried<'p>(Around<'p>, Option<LinkError>);
    impl Passes for Tried<'_> {
        type Error = Infallible;

        fn lower(&mut self, code: Code) -> Result<Lowered, Infallible> {
            panic!("{code:?} is lowered again")
        }

        fn simplify_clone(
            &mut self,
            _: Lowered,
            _: Host<'_>,
        ) -> Result<Option<(Lowered, Done)>, Infallible> {
            panic!("there are no copies")
        }

        fn finish_clone(
            &mut self,
            _: FuncIdx,
            _: &Cloned,
            _: Lowered,
            _: Done,
        ) -> Result<(), Infallible> {
            panic!("there are no copies")
        }

        fn walk_back(&mut self, lowered: Lowered) -> Result<Lowered, Infallible> {
            Ok(lowered)
        }

        fn simplify(
            &mut self,
            code: Code,
            mut lowered: Lowered,
            host: Option<Host<'_>>,
        ) -> Result<(Lowered, Done), Infallible> {
            let mut consts = consts();
            if code == Code::Function(FuncIdx(0)) {
                let body = Body::Function;
                let got = simplify(self.0, &mut consts, &mut lowered, body, host);
                self.1 = got.err();
            }
            Ok((lowered, Done::default()))
        }

        fn finish(&mut self, _: Code, _: Lowered, _: Done) -> Result<(), Infallible> {
            Ok(())
        }

        fn split(
            &mut self,
            _: FuncIdx,
            _: &Lowered,
            _: usize,
        ) -> Result<Option<Split>, Infallible> {
            Ok(None)
        }

        fn ends_quietly(&mut self, _: RTy) -> Result<bool, Infallible> {
            Ok(true)
        }

        fn finish_rest(
            &mut self,
            _: FuncIdx,
            _: FuncIdx,
            _: Lowered,
            _: Done,
        ) -> Result<(), Infallible> {
            panic!("nothing is split")
        }
    }
    let why = |body: CoreExpr| {
        let program = Program::default()
            .with(
                &[(0, ANY)],
                all(
                    vec![(1, FUN, closure(1, &[0])), (2, ANY, call_value(1, &[0]))],
                    ret(2),
                ),
                ANY,
            )
            .with(&[(0, ANY)], body, ANY);
        let mut tried = Tried(around, None);
        let (parts, tops) = program.parts();
        let Ok(()) = each(parts, tops, &mut tried);
        tried.1
    };
    assert_eq!(why(ret(0)), None);
    let third = CaptureIdx(2);
    assert_eq!(
        why(all(vec![(1, ANY, capture(2))], ret(1))),
        Some(InternalLinkError::NoCapture(third).into())
    );
    let below = all(vec![(1, ANY, capture(-1))], ret(1));
    let before = CaptureIdx(-1);
    assert_eq!(
        why(below),
        Some(InternalLinkError::NoCapture(before).into())
    );
    let sets = CoreExpr::SetGlobal {
        slot: GlobalSlot(0),
        value: local(0),
        body: Box::new(ret(0)),
    };
    assert_eq!(why(sets), Some(InternalLinkError::ToplevelCopied.into()));
    assert_eq!(
        why(ret(7)),
        Some(InternalLinkError::UntypedLocal(local(7)).into())
    );
    let out = CoreExpr::Jump {
        to: JoinId(4),
        args: Vec::new(),
    };
    assert_eq!(
        why(out),
        Some(InternalLinkError::UnboundJoin(JoinId(4)).into())
    );
}

/// A join that is in the body of one that is put is known as any other in the same walk:
/// how deep it nests, and whether a branch goes to it.
#[test]
fn a_body_that_is_put_is_simplified_like_the_rest() {
    // It makes a tuple in each of two branches and takes it apart.
    let body = join(
        0,
        vec![bind(3, PAIR)],
        iff(
            0,
            all(vec![(4, PAIR, tuple(&[2, 1]))], jump(0, &[4])),
            all(vec![(5, PAIR, tuple(&[2, 1]))], jump(0, &[5])),
        ),
        all(vec![(6, INT, elem(3, 0))], ret(6)),
    );
    let host = all(
        vec![(3, INT, call(1, &[0, 1, 2])), (4, ANY, call(9, &[3]))],
        ret(4),
    );
    let params = [(0, BOOL), (1, ANY), (2, INT)];
    let got = Program::default()
        .with(&params, host, ANY)
        .with(&params, body, INT)
        .first();
    assert_eq!(got.count("MakeTuple"), 0, "{}", got.text());
    assert!(got.done.rules.to_string().contains("flattened 2"));
}
