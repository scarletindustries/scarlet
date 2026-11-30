//! Functions made at random, run before they are simplified and after each walk.

use std::collections::{BTreeMap, HashMap};

use super::*;
use crate::testkit::Dice;

#[derive(Debug, Clone, PartialEq)]
enum Val {
    Int(i64),
    Float(u64),
    Bool(bool),
    /// What a call made, by what it was called with.
    Any(u64),
    Ctor(VariantRef, Vec<Val>),
    Tuple(Vec<Val>),
}

/// What a run did: each call with what it was given, and what it gave in the end.
#[derive(Debug, Default, PartialEq)]
struct Run {
    calls: Vec<(u32, Vec<Val>)>,
    gave: Option<Val>,
}

struct Machine<'m> {
    consts: &'m Consts,
    run: Run,
    /// How many cells were made, with one for each update, which may make one.
    cells: usize,
}

enum Next {
    Jump(JoinId, Vec<Val>),
    Done,
}

impl Machine<'_> {
    fn expr(&mut self, mut e: &CoreExpr, env: &mut HashMap<LocalId, Val>) -> Next {
        loop {
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    let val = self.atom(rhs, bind.ty, env);
                    assert!(env.insert(bind.id, val).is_none(), "{} again", bind.id);
                    e = body;
                }
                CoreExpr::Join {
                    id,
                    params,
                    cont,
                    body,
                } => match self.expr(body, &mut env.clone()) {
                    Next::Jump(to, args) if to == *id => {
                        assert_eq!(args.len(), params.len());
                        env.extend(params.iter().map(|p| p.id).zip(args));
                        e = cont;
                    }
                    out @ (Next::Jump(..) | Next::Done) => return out,
                },
                CoreExpr::If { cond, then, els } => {
                    e = match env[cond] == Val::Bool(true) {
                        true => then,
                        false => els,
                    };
                }
                CoreExpr::Switch {
                    scrut,
                    cases: Cases::Variant { ty, arms },
                    default,
                } => {
                    let Val::Ctor(is, _) = &env[scrut] else {
                        panic!("a switch on {:?}", env[scrut])
                    };
                    assert_eq!(is.type_id, *ty);
                    let arm = arms.iter().find(|(keys, _)| keys.contains(&is.variant_idx));
                    e = match (arm, default) {
                        (Some((_, arm)), _) => arm,
                        (None, Some(default)) => default,
                        (None, None) => panic!("no arm for {is:?}"),
                    };
                }
                CoreExpr::Ret(l) => {
                    self.run.gave = Some(env[l].clone());
                    return Next::Done;
                }
                CoreExpr::TailCall {
                    callee: Callee::Known(f),
                    args,
                } => {
                    let args = args.iter().map(|l| env[l].clone()).collect();
                    self.run.calls.push((f.0, args));
                    return Next::Done;
                }
                CoreExpr::Jump { to, args } => {
                    return Next::Jump(*to, args.iter().map(|l| env[l].clone()).collect());
                }
                other => panic!("{other}"),
            }
        }
    }

    fn atom(&mut self, atom: &Atom, ty: RTy, env: &HashMap<LocalId, Val>) -> Val {
        let get = |l: &LocalId| env.get(l).unwrap_or_else(|| panic!("{l} is not there"));
        let all = |of: &[LocalId]| of.iter().map(|l| get(l).clone()).collect::<Vec<_>>();
        match atom {
            Atom::Local(l) => get(l).clone(),
            Atom::Const(c) => match self.consts.get(*c) {
                Some(Const::Int(n)) => Val::Int(*n),
                Some(Const::Float(x)) => Val::Float(x.to_bits()),
                other => panic!("{other:?}"),
            },
            Atom::Bool(b) => Val::Bool(*b),
            Atom::Ctor { variant, fields } => {
                self.cells += usize::from(!fields.is_empty());
                Val::Ctor(*variant, all(fields))
            }
            Atom::Update {
                base,
                variant,
                sets,
            } => {
                let Val::Ctor(is, mut fields) = get(base).clone() else {
                    panic!("an update of {:?}", get(base))
                };
                self.cells += 1;
                assert_eq!(is, *variant);
                for (i, l) in sets {
                    fields[usize::from(*i)] = get(l).clone();
                }
                Val::Ctor(is, fields)
            }
            Atom::Call {
                callee: Callee::Known(f),
                args,
            } => {
                let args = all(args);
                let mut seed = u64::from(f.0);
                for b in format!("{args:?}").bytes() {
                    seed = seed.wrapping_mul(0x100_0000_01b3) ^ u64::from(b);
                }
                self.run.calls.push((f.0, args));
                value(&mut Dice(seed), ty)
            }
            Atom::PrimOp { op, args } => {
                if *op == PrimOp::MakeTuple {
                    self.cells += 1;
                }
                prim_of(*op, &all(args))
            }
            other => panic!("{other}"),
        }
    }
}

fn prim_of(op: PrimOp, args: &[Val]) -> Val {
    let at = usize::from;
    match (op, args) {
        (PrimOp::Field(i), [Val::Ctor(_, parts)]) => parts[at(i)].clone(),
        (PrimOp::TupleField(i), [Val::Tuple(parts)]) => parts[at(i)].clone(),
        (PrimOp::MakeTuple, parts) => Val::Tuple(parts.to_vec()),
        (PrimOp::IntAdd, [Val::Int(a), Val::Int(b)]) => Val::Int(a.wrapping_add(*b)),
        (PrimOp::IntNeg, [Val::Int(a)]) => Val::Int(a.wrapping_neg()),
        (PrimOp::IntLt, [Val::Int(a), Val::Int(b)]) => Val::Bool(a < b),
        (PrimOp::IntEq, [Val::Int(a), Val::Int(b)]) => Val::Bool(a == b),
        (PrimOp::Not, [Val::Bool(b)]) => Val::Bool(!b),
        (PrimOp::FloatMul, [Val::Float(a), Val::Float(b)]) => {
            Val::Float((f64::from_bits(*a) * f64::from_bits(*b)).to_bits())
        }
        (op, args) => panic!("{op:?} of {args:?}"),
    }
}

/// A value of type `ty`.
fn value(dice: &mut Dice, ty: RTy) -> Val {
    let any = |dice: &mut Dice| Val::Any(u64::try_from(dice.below(1000)).unwrap());
    let int = |dice: &mut Dice| Val::Int(i64::try_from(dice.below(5)).unwrap() - 2);
    match ty {
        INT => int(dice),
        FLOAT => Val::Float((dice.below(4) as f64 - 1.5).to_bits()),
        BOOL => Val::Bool(dice.below(2) == 0),
        V => {
            let i = u16::try_from(dice.below(4)).unwrap();
            let parts = match SHAPE[usize::from(i)] {
                0 => vec![],
                2 => vec![int(dice), any(dice)],
                _ => vec![int(dice), any(dice), Val::Bool(dice.below(2) == 0)],
            };
            Val::Ctor(v(i), parts)
        }
        S => Val::Ctor(s(), vec![int(dice), any(dice)]),
        PAIR => Val::Tuple(vec![int(dice), any(dice)]),
        TRIPLE => Val::Tuple(vec![int(dice), Val::Bool(dice.below(2) == 0), any(dice)]),
        _ => any(dice),
    }
}

/// Makes a function.
struct Maker {
    dice: Dice,
    next: u32,
    joins: u32,
    /// How much may still be made.
    left: usize,
    /// What is in scope.
    scope: Vec<(u32, RTy)>,
    /// What is known to be a constructor where it is.
    known: BTreeMap<u32, u16>,
    /// Which constructors a local can be where it is, when that is not all of them.
    can_be: BTreeMap<u32, Vec<u16>>,
    /// The joins in scope and what they take.
    open: Vec<(u32, Vec<RTy>)>,
}

const TYPES: [RTy; 8] = [INT, BOOL, ANY, V, S, PAIR, TRIPLE, FLOAT];

impl Maker {
    fn ty(&mut self) -> RTy {
        *self.dice.pick(&TYPES)
    }

    fn bind(&mut self, ty: RTy) -> CoreBind {
        self.next += 1;
        bind(self.next, ty)
    }

    /// A local of type `ty`, which is made when there is none or sometimes anyway.
    fn local(&mut self, ty: RTy, out: &mut Vec<(u32, RTy, Atom)>) -> u32 {
        let of: Vec<u32> = self
            .scope
            .iter()
            .filter(|(_, t)| *t == ty)
            .map(|(l, _)| *l)
            .collect();
        if !of.is_empty() && !self.dice.one_in(4) {
            // Mostly a late one.
            let back = self.dice.below(3).min(of.len() - 1);
            return of[of.len() - 1 - back];
        }
        self.made(ty, out)
    }

    fn made(&mut self, ty: RTy, out: &mut Vec<(u32, RTy, Atom)>) -> u32 {
        self.left = self.left.saturating_sub(1);
        let mut known = None;
        let simple = self.left == 0;
        let rhs = match ty {
            INT if simple => constant(u32::try_from(self.dice.below(3)).unwrap()),
            BOOL if simple => Atom::Bool(self.dice.one_in(2)),
            FLOAT if simple => constant(3),
            _ if simple => call(u32::try_from(self.dice.below(3)).unwrap(), &[]),
            INT => match self.dice.below(8) {
                0 => constant(u32::try_from(self.dice.below(3)).unwrap()),
                1 => {
                    let args = [self.local(INT, out), self.local(INT, out)];
                    prim(PrimOp::IntAdd, &args)
                }
                2 => prim(PrimOp::IntNeg, &[self.local(INT, out)]),
                3 => part(self.local(S, out), 0),
                4 => elem(self.local(PAIR, out), 0),
                5 => elem(self.local(TRIPLE, out), 0),
                _ => self.part_of_known(INT).unwrap_or_else(|| constant(1)),
            },
            BOOL => match self.dice.below(6) {
                0 => Atom::Bool(self.dice.one_in(2)),
                1 => {
                    let args = [self.local(INT, out), self.local(INT, out)];
                    prim(*self.dice.pick(&[PrimOp::IntLt, PrimOp::IntEq]), &args)
                }
                2 => prim(PrimOp::Not, &[self.local(BOOL, out)]),
                3 => elem(self.local(TRIPLE, out), 1),
                _ => self.part_of_known(BOOL).unwrap_or(Atom::Bool(true)),
            },
            FLOAT => match self.dice.below(3) {
                0 => constant(3),
                1 => call(5, &[]),
                _ => {
                    let args = [self.local(FLOAT, out), self.local(FLOAT, out)];
                    prim(PrimOp::FloatMul, &args)
                }
            },
            ANY => match self.dice.below(6) {
                0 => part(self.local(S, out), 1),
                1 => elem(self.local(PAIR, out), 1),
                2 => elem(self.local(TRIPLE, out), 2),
                3 => call(2, &[self.local(INT, out)]),
                _ => self.part_of_known(ANY).unwrap_or_else(|| call(1, &[])),
            },
            V => match self.dice.below(7) {
                0 => call(6, &[self.local(INT, out)]),
                1 => {
                    known = Some(1);
                    made(v(1), &[])
                }
                2 => {
                    known = Some(3);
                    made(v(3), &[])
                }
                3 | 4 => {
                    known = Some(2);
                    made(v(2), &[self.local(INT, out), self.local(ANY, out)])
                }
                5 => match self.known_as(&[0, 2]) {
                    Some((base, variant)) => {
                        known = Some(variant);
                        let set = match self.dice.one_in(2) {
                            true => (0, self.local(INT, out)),
                            false => (1, self.local(ANY, out)),
                        };
                        update(base, v(variant), &[set])
                    }
                    None => call(6, &[]),
                },
                _ => {
                    known = Some(0);
                    let parts = [INT, ANY, BOOL].map(|ty| self.local(ty, out));
                    made(v(0), &parts)
                }
            },
            S => match self.dice.below(6) {
                0 => call(7, &[]),
                4 | 5 => {
                    let of = self.local(S, out);
                    let parts = [(0, INT), (1, ANY)].map(|(i, ty)| {
                        let b = self.bind(ty);
                        out.push((b.id.0, ty, part(of, i)));
                        b.id.0
                    });
                    made(s(), &parts)
                }
                1 | 2 => {
                    let base = self.local(S, out);
                    let set = match self.dice.one_in(2) {
                        true => (0, self.local(INT, out)),
                        false => (1, self.local(ANY, out)),
                    };
                    update(base, s(), &[set])
                }
                _ => made(s(), &[self.local(INT, out), self.local(ANY, out)]),
            },
            PAIR => tuple(&[self.local(INT, out), self.local(ANY, out)]),
            _ => match self.dice.below(4) {
                0 => call(8, &[]),
                _ => {
                    let parts = [INT, BOOL, ANY].map(|ty| self.local(ty, out));
                    tuple(&parts)
                }
            },
        };
        let rhs = match self.dice.one_in(12) {
            true => match self.scope.iter().rev().find(|(_, t)| *t == ty) {
                Some((l, _)) => {
                    known = self.known.get(l).copied();
                    Atom::Local(local(*l))
                }
                None => rhs,
            },
            false => rhs,
        };
        let b = self.bind(ty);
        out.push((b.id.0, ty, rhs));
        self.scope.push((b.id.0, ty));
        if let Some(variant) = known {
            self.known.insert(b.id.0, variant);
        }
        b.id.0
    }

    /// One in scope that is known to be one of `variants`.
    fn known_as(&mut self, variants: &[u16]) -> Option<(u32, u16)> {
        let is = |(l, _): &(u32, RTy)| Some((*l, *self.known.get(l)?));
        let all = self.scope.iter().filter_map(is);
        let all: Vec<_> = all.filter(|(_, v)| variants.contains(v)).collect();
        (!all.is_empty()).then(|| *self.dice.pick(&all))
    }

    /// A part of type `ty` of one in scope that is known to have it.
    fn part_of_known(&mut self, ty: RTy) -> Option<Atom> {
        let (l, variant) = self.known_as(&[0, 2])?;
        match (ty, variant) {
            (INT, _) => Some(part(l, 0)),
            (ANY, _) => Some(part(l, 1)),
            (BOOL, 0) => Some(part(l, 2)),
            _ => None,
        }
    }

    /// What goes in a branch, where what is made in it is not in scope behind it.
    fn branch(&mut self, depth: usize) -> CoreExpr {
        let (scope, known) = (self.scope.len(), self.known.clone());
        let e = self.expr(depth);
        self.scope.truncate(scope);
        self.known = known;
        e
    }

    /// What goes in a case for `scrut` being one of `keys`.
    fn case(&mut self, scrut: u32, keys: &[u16], depth: usize) -> CoreExpr {
        let (known, can_be) = (self.known.clone(), self.can_be.clone());
        self.known.remove(&scrut);
        if let [only] = keys {
            self.known.insert(scrut, *only);
        }
        self.can_be.insert(scrut, keys.to_vec());
        let e = self.branch(depth);
        (self.known, self.can_be) = (known, can_be);
        e
    }

    fn expr(&mut self, depth: usize) -> CoreExpr {
        let mut out = Vec::new();
        for _ in 0..self.dice.below(4) {
            let ty = self.ty();
            match self.dice.below(4) {
                0 => {
                    self.made(ty, &mut out);
                }
                _ => {
                    self.local(ty, &mut out);
                }
            }
            if self.dice.one_in(3) {
                let arg = self.local(ty, &mut out);
                let b = self.bind(INT);
                out.push((b.id.0, INT, call(9, &[arg])));
                self.scope.push((b.id.0, INT));
            }
        }
        let end = self.end(depth, &mut out);
        all(out, end)
    }

    fn end(&mut self, depth: usize, out: &mut Vec<(u32, RTy, Atom)>) -> CoreExpr {
        let kind = match depth == 0 || self.left == 0 {
            true => 0,
            false => self.dice.below(10),
        };
        match kind {
            0 => self.leave(out),
            1 | 2 => {
                let cond = self.local(BOOL, out);
                iff(cond, self.branch(depth - 1), self.branch(depth - 1))
            }
            3 | 4 => {
                let scrut = self.local(V, out);
                let mut left = self.can_be.get(&scrut).cloned();
                let left = left.get_or_insert_with(|| vec![0, 1, 2, 3]);
                let mut arms = Vec::new();
                while !left.is_empty() && !self.dice.one_in(4) {
                    let at = self.dice.below(left.len());
                    let mut keys = vec![left.remove(at)];
                    if !left.is_empty() && self.dice.one_in(4) {
                        keys.push(left.remove(0));
                    }
                    let arm = self.case(scrut, &keys, depth - 1);
                    arms.push((keys, arm));
                }
                let named: usize = arms.iter().map(|(keys, _)| keys.len()).sum();
                let default = match left.is_empty() {
                    true if named == SHAPE.len() => None,
                    // It cannot be any other.
                    true => Some(CoreExpr::NoArm),
                    false => Some(self.case(scrut, left, depth - 1)),
                };
                if arms.is_empty() {
                    return default.expect("there is one of them");
                }
                switch(scrut, arms, default)
            }
            _ => {
                let id = self.joins;
                self.joins += 1;
                let n = self.dice.below(3);
                let tys: Vec<RTy> = match self.dice.one_in(6) {
                    true => vec![BOOL],
                    false => (0..n).map(|_| self.ty()).collect(),
                };
                self.open.push((id, tys.clone()));
                let body = self.branch(depth - 1);
                self.open.pop();
                let params: Vec<CoreBind> = tys.iter().map(|ty| self.bind(*ty)).collect();
                self.scope.extend(params.iter().map(|p| (p.id.0, p.ty)));
                // Often it starts by taking a parameter apart.
                let cont = match params.iter().find(|p| p.ty == V || p.ty == BOOL) {
                    // Or with a join whose body does.
                    Some(p) if p.ty == BOOL && self.dice.one_in(3) => {
                        let id = self.joins;
                        self.joins += 1;
                        let ty = self.ty();
                        self.open.push((id, vec![ty]));
                        let starts = iff(p.id.0, self.branch(depth - 1), self.branch(depth - 1));
                        self.open.pop();
                        let given = self.bind(ty);
                        self.scope.push((given.id.0, ty));
                        join(id, vec![given], starts, self.branch(depth - 1))
                    }
                    Some(p) if p.ty == BOOL && self.dice.one_in(2) => {
                        iff(p.id.0, self.branch(depth - 1), self.branch(depth - 1))
                    }
                    Some(p) if p.ty == V && self.dice.one_in(2) => {
                        let arms = [0, 2].map(|i| (vec![i], self.case(p.id.0, &[i], depth - 1)));
                        let rest = self.case(p.id.0, &[1, 3], depth - 1);
                        switch(p.id.0, arms.into(), Some(rest))
                    }
                    Some(_) | None => self.branch(depth - 1),
                };
                join(id, params, body, cont)
            }
        }
    }

    fn leave(&mut self, out: &mut Vec<(u32, RTy, Atom)>) -> CoreExpr {
        let open = self.open.clone();
        if open.is_empty() || self.dice.one_in(6) {
            let ty = self.ty();
            let arg = self.local(ty, out);
            if self.dice.one_in(3) {
                return tail_call(Callee::Known(FuncIdx(11)), &[arg]);
            }
            let b = self.bind(ANY);
            out.push((b.id.0, ANY, call(10, &[arg])));
            return ret(b.id.0);
        }
        let back = self.dice.below(2).min(open.len() - 1);
        let (to, tys) = &open[open.len() - 1 - back];
        let args: Vec<u32> = tys.iter().map(|ty| self.local(*ty, out)).collect();
        jump(*to, &args)
    }
}

const PARAMS: [(u32, RTy); 5] = [(1, INT), (2, ANY), (3, V), (4, S), (5, TRIPLE)];

fn function(seed: u64) -> CoreFn {
    let mut m = Maker {
        dice: Dice(seed << 20),
        next: 5,
        joins: 0,
        left: 120,
        scope: PARAMS.to_vec(),
        known: BTreeMap::new(),
        can_be: BTreeMap::new(),
        open: Vec::new(),
    };
    let depth = 2 + m.dice.below(4);
    let body = m.branch(depth);
    let params = PARAMS.iter().map(|(id, ty)| bind(*id, *ty)).collect();
    func(params, body, ANY)
}

/// Whatever the function, after each walk it makes the same calls in the same order with
/// the same values, gives the same, makes no more cells, and gives each value up once.
#[test]
fn a_function_does_the_same_after_each_walk() {
    let cases = std::env::var("SIMPLIFY").ok().and_then(|n| n.parse().ok());
    let first = std::env::var("SIMPLIFY_FROM")
        .ok()
        .and_then(|n| n.parse().ok());
    let (cases, first) = (cases.unwrap_or(4_000), first.unwrap_or(0u64));
    let (mut walked, mut fewer) = (0, 0);
    let mut done = Simplified::default();
    let (pool, shapes) = (pool(), shapes());
    for seed in first..first + cases {
        let core = function(seed);
        let mut dice = Dice(seed << 8 | 1);
        let given: Vec<Vec<Val>> = (0..6)
            .map(|_| PARAMS.iter().map(|(_, ty)| value(&mut dice, *ty)).collect())
            .collect();
        let before_consts = consts();
        let run = |core: &CoreFn, consts: &Consts, args: &[Val]| {
            let mut machine = Machine {
                consts,
                run: Run::default(),
                cells: 0,
            };
            let params = core.params.iter().map(|p| p.id);
            let mut env = params.zip(args.iter().cloned()).collect();
            if let Next::Jump(to, _) = machine.expr(&core.body, &mut env) {
                panic!("a jump out to {to}");
            }
            (machine.run, machine.cells)
        };
        let want: Vec<_> = given
            .iter()
            .map(|args| run(&core, &before_consts, args))
            .collect();
        let mut f = lowered(core.clone());
        let mut all_consts = consts();
        let around = Around {
            pool: &pool,
            shapes: &shapes,
        };
        let mut after = Vec::new();
        let mut each = |core: &CoreFn, locals: &TiVec<LocalId, RTy>| {
            counted(&pool, locals, core, Body::Function);
            after.push(core.clone());
        };
        done.add(&walks(
            around,
            &mut all_consts,
            &mut f,
            Body::Function,
            &mut each,
        ));
        for now in &after {
            walked += 1;
            for (args, (want, cells)) in given.iter().zip(&want) {
                let (got, made) = run(now, &all_consts, args);
                assert_eq!(got, *want, "{seed}: {args:?}\n{core}{now}");
                assert!(
                    made <= *cells,
                    "{seed}: {made} cells, {cells} before\n{core}{now}"
                );
                fewer += usize::from(made < *cells);
            }
        }
    }
    let cases = usize::try_from(cases).unwrap();
    assert!(walked > cases && fewer > cases, "{walked} {fewer} {done}");
    let done = done.to_string();
    for rule in [
        "copy",
        "known part",
        "common",
        "known variant",
        "known bool",
        "flipped",
        "flattened",
        "threaded",
        "moved",
        "rebuilt",
        "dead",
        "negated",
        "folded",
        "merged",
        "one jump",
    ] {
        let n = done.split(", ").find_map(|of| of.strip_prefix(rule));
        let n: usize = n.map_or(0, |n| n.trim().parse().expect("a number"));
        assert!(n > 50, "{rule} {n}: {done}");
    }
}
