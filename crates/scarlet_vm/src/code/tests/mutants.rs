//! The checker of counts is checked by changing one count at a time, in every function that
//! the compiler makes from the programs in the repository.

use std::collections::{BTreeMap, BTreeSet};

use scarlet_ir::core_ir::{FuncIdx, JoinId, LocalId, LoweredFn, Operand, Pass, Program, verify};
use scarlet_ir::rty::Repr;

use super::super::{Cases, CoreExpr, CoreFn};
use super::programs::changes::{Change, change, changes};
use super::programs::every_program;

/// Why a changed function may be as right as it was.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Why {
    /// The local's type has no cells.
    Word,
    /// The local is a constructor with no fields in the case that the place is in.
    Plain,
    /// Nothing comes there.
    Unreached,
}

/// What is known where a walk over a function has come.
#[derive(Clone)]
struct At {
    plain: BTreeSet<LocalId>,
    can_be: BTreeMap<LocalId, BTreeSet<u16>>,
    reached: bool,
}

/// Goes over a function as [`each_stated`] does, and says what is known at one place.
struct Find<'p> {
    program: &'p Program,
    /// The joins that something jumps to.
    jumped: BTreeSet<JoinId>,
    /// The number of the next place, and the one that is looked for.
    n: usize,
    want: usize,
}

impl<'p> Find<'p> {
    /// Pass `n` places. Whether the one that is looked for is among them.
    fn pass(&mut self, n: usize) -> bool {
        let here = (self.n..self.n + n).contains(&self.want);
        self.n += n;
        here
    }

    /// What is known where the place is.
    fn find(&mut self, f: &CoreFn) -> At {
        let start = At {
            plain: BTreeSet::new(),
            can_be: BTreeMap::new(),
            reached: true,
        };
        let mut work = vec![(&f.body, start)];
        while let Some((e, at)) = work.pop() {
            match e {
                CoreExpr::Let { rhs, body, .. } => {
                    let mut n = 0;
                    rhs.for_each_use(|_, _| n += 1);
                    if self.pass(n) {
                        return at;
                    }
                    work.push((body, at));
                }
                CoreExpr::LetParts {
                    callee, args, body, ..
                } => {
                    let n = callee.operand().into_iter().count() + args.len();
                    if self.pass(n) {
                        return at;
                    }
                    work.push((body, at));
                }
                CoreExpr::SetGlobal { body, .. } | CoreExpr::Drop { body, .. } => {
                    if self.pass(1) {
                        return at;
                    }
                    work.push((body, at));
                }
                CoreExpr::Open { body, .. } => work.push((body, at)),
                CoreExpr::Join { id, cont, body, .. } => {
                    let mut behind = at.clone();
                    behind.reached &= self.jumped.contains(id);
                    work.extend([(&**cont, behind), (&**body, at)]);
                }
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default,
                } => {
                    if self.pass(1) {
                        return at;
                    }
                    work.extend(self.cases(scrut.local(), cases, default.as_deref(), &at));
                }
                CoreExpr::If { then, els, .. } => {
                    if self.pass(1) {
                        return at;
                    }
                    work.extend([(&**then, at.clone()), (&**els, at)]);
                }
                CoreExpr::Probe {
                    args, hit, miss, ..
                } => {
                    if self.pass(args.len()) {
                        return at;
                    }
                    work.extend([(&**hit, at.clone()), (&**miss, at)]);
                }
                CoreExpr::NoArm => {}
                CoreExpr::Ret(_) | CoreExpr::RetParts(_) => {
                    if self.pass(1) {
                        return at;
                    }
                }
                CoreExpr::TailCall { callee, args } => {
                    if self.pass(args.len() + usize::from(callee.operand().is_some())) {
                        return at;
                    }
                }
                CoreExpr::Jump { args, .. } => {
                    if self.pass(args.len()) {
                        return at;
                    }
                }
            }
        }
        panic!("no place {}", self.want);
    }

    fn cases<'e>(
        &self,
        scrut: LocalId,
        cases: &'e Cases,
        default: Option<&'e CoreExpr>,
        at: &At,
    ) -> Vec<(&'e CoreExpr, At)> {
        let all = cases.arms().into_iter().chain(default);
        let Cases::Variant { ty, arms } = cases else {
            return all.map(|e| (e, at.clone())).collect();
        };
        let fields: Vec<usize> = match self.program.types.get(ty) {
            Some(names) => names.variants.iter().map(|v| v.fields.len()).collect(),
            None => return all.map(|e| (e, at.clone())).collect(),
        };
        let named: BTreeSet<u16> = arms.iter().flat_map(|(v, _)| v.iter().copied()).collect();
        let rest = (0..).zip(&fields).map(|(v, _)| v);
        let rest: Vec<u16> = rest.filter(|v| !named.contains(v)).collect();
        let keys = arms.iter().map(|(v, _)| v.clone()).chain([rest]);
        let one = |(e, keys): (&'e CoreExpr, Vec<u16>)| {
            let mut at = at.clone();
            let mut can_be: BTreeSet<u16> = keys.iter().copied().collect();
            if let Some(left) = at.can_be.get(&scrut) {
                can_be.retain(|v| left.contains(v));
            }
            at.reached &= !can_be.is_empty();
            at.can_be.insert(scrut, can_be);
            if keys.iter().all(|v| fields[usize::from(*v)] == 0) {
                at.plain.insert(scrut);
            }
            (e, at)
        };
        all.zip(keys).map(one).collect()
    }
}

/// Why `f` may be as right with a change of `l` at the place `at`, when it may.
fn why(program: &Program, f: &CoreFn, at: usize, l: LocalId) -> Option<Why> {
    let mut types = BTreeMap::new();
    let mut jumped = BTreeSet::new();
    let mut work = vec![&f.body];
    f.params.iter().for_each(|p| {
        types.insert(p.id, p.ty);
    });
    while let Some(e) = work.pop() {
        match e {
            CoreExpr::Let { bind, body, .. } => {
                types.insert(bind.id, bind.ty);
                work.push(body);
            }
            CoreExpr::LetParts { binds, body, .. } => {
                types.extend(binds.iter().map(|b| (b.id, b.ty)));
                work.push(body);
            }
            CoreExpr::SetGlobal { body, .. } | CoreExpr::Drop { body, .. } => work.push(body),
            CoreExpr::Open { fields, body, .. } => {
                types.extend(fields.iter().map(|(_, b)| (b.id, b.ty)));
                work.push(body);
            }
            CoreExpr::Join {
                params, cont, body, ..
            } => {
                types.extend(params.iter().map(|p| (p.id, p.ty)));
                work.extend([&**cont, &**body]);
            }
            CoreExpr::Switch { cases, default, .. } => {
                work.extend(cases.arms());
                work.extend(default.as_deref());
            }
            CoreExpr::If { then, els, .. } => work.extend([&**then, &**els]),
            CoreExpr::Probe {
                binds, hit, miss, ..
            } => {
                types.extend(binds.iter().flatten().map(|b| (b.id, b.ty)));
                work.extend([&**hit, &**miss]);
            }
            CoreExpr::Jump { to, .. } => {
                jumped.insert(*to);
            }
            CoreExpr::NoArm
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. } => {}
        }
    }
    let ty = types.get(&l).expect("it is bound");
    if program.pool.repr(*ty) == Ok(Repr::Word) {
        return Some(Why::Word);
    }
    let mut find = Find {
        program,
        jumped,
        n: 0,
        want: at,
    };
    let here = find.find(f);
    if !here.reached {
        return Some(Why::Unreached);
    }
    here.plain.contains(&l).then_some(Why::Plain)
}

/// Put `core` in the place of the function `at`, or of the toplevel.
pub(super) fn put(holds: &mut Program, at: Option<FuncIdx>, core: CoreFn) {
    match at {
        Some(at) => holds.fns.get_mut(at).expect("it is there").core = core,
        None => holds.toplevel.core = core,
    }
}

/// `program` with nothing in any of its functions.
pub(super) fn emptied(program: &Program) -> Program {
    let empty = |f: &LoweredFn| {
        let mut f = f.clone();
        f.core.body = CoreExpr::NoArm;
        f
    };
    let fns = (&program.fns).into_iter().map(empty).collect();
    Program {
        fns,
        consts: Vec::new(),
        inits: program.inits.iter().map(empty).collect(),
        toplevel: empty(&program.toplevel),
        main: program.main,
        globals: program.globals,
        types: program.types.clone(),
        abi: program.abi,
        pool: program.pool.clone(),
    }
}

/// Every change of one count in any function that the compiler makes is refused, but where
/// nothing is counted: of a value that has no cells, of one that has none in the case that it
/// is in, and where nothing comes.
#[test]
fn every_wrong_count_is_refused() {
    let mut seen = BTreeSet::new();
    let (mut refused, mut left) = (0usize, BTreeMap::<Why, usize>::new());
    let mut kinds = BTreeMap::<&str, usize>::new();
    every_program(&mut |program, what| {
        let mut holds = emptied(program);
        // Its place among the functions, or among the toplevels.
        let all = (&program.fns).into_iter().enumerate();
        let all = all.map(|(i, f)| (Some(i), f));
        let tops = program.inits.iter().chain([&program.toplevel]);
        for (at, f) in all.chain(tops.map(|f| (None, f))) {
            if !seen.insert(format!("{}.{} {}", f.module, f.name, f.core)) {
                continue;
            }
            let at = at.map(|i| FuncIdx(u32::try_from(i).expect("a few")));
            let name = format!("{what}: {}.{}", f.module, f.name);
            put(&mut holds, at, f.core.clone());
            assert!(verify(&holds).is_ok(), "{name}");
            let mut kept = None;
            for (place, l, how) in changes(&f.core) {
                let mut changed = f.core.clone();
                change(&mut changed, place, how);
                put(&mut holds, at, changed);
                if verify(&holds).is_err() {
                    refused += 1;
                    let kind = match how {
                        Change::Pass { is: Pass::Lend, .. } => "lend",
                        Change::Pass { is: Pass::Give, .. } => "give",
                        Change::Pass { is: Pass::Copy, .. } => "copy",
                        Change::Pass { is: Pass::Part, .. } => "part",
                        Change::Leave(_) => "leave",
                        Change::Again(_) => "again",
                    };
                    *kinds.entry(kind).or_default() += 1;
                    continue;
                }
                let why = why(program, &f.core, place, l);
                let why = why.unwrap_or_else(|| panic!("{name}: {l} {how:?}\n{}", f.core));
                // Whatever is there, a place that keeps is not lent it, and one that looks is
                // not handed a copy.
                let marked = match how {
                    Change::Pass { was, is } => was == Pass::Give || is == Pass::Give,
                    Change::Leave(_) | Change::Again(_) => true,
                };
                assert!(marked || why == Why::Unreached, "{name}: {l} {how:?}");
                let again = kept.replace(place) == Some(place);
                let both = again && matches!(how, Change::Pass { .. }) && why != Why::Unreached;
                assert!(!both, "{name}: {l} {how:?}");
                *left.entry(why).or_default() += 1;
            }
            let mut empty = f.core.clone();
            empty.body = CoreExpr::NoArm;
            put(&mut holds, at, empty);
        }
    });
    assert!(refused > 50_000, "{refused}");
    let left = |why| left.get(&why).copied().unwrap_or(0);
    assert!(left(Why::Word) < refused / 20, "{}", left(Why::Word));
    let rare = left(Why::Plain) + left(Why::Unreached);
    assert!(rare < refused / 2000, "{rare}");
    assert!(
        kinds.len() == 6 && kinds.values().all(|n| *n > 1000),
        "{kinds:?}"
    );
}
