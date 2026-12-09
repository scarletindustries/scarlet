//! Functions made at random, run before they are simplified and after each walk.

use std::collections::{BTreeMap, HashMap};

use super::*;
use crate::testkit::Dice;

#[derive(Debug, Clone, PartialEq)]
pub(super) enum Val {
    Int(i64),
    Float(u64),
    Bool(bool),
    /// What a call made, by what it was called with.
    Any(u64),
    Ctor(VariantRef, Vec<Val>),
    Tuple(Vec<Val>),
    Array(Vec<Val>),
    Closure(u32, Vec<Val>),
}

/// What a run did: each call of what the program does not have, with what it was given, and
/// what the run gave in the end.
#[derive(Debug, Default, PartialEq)]
pub(super) struct Run {
    calls: Vec<(u32, Vec<Val>)>,
    gave: Option<Val>,
}

struct Machine<'m> {
    consts: &'m Consts,
    /// The functions of the program.
    fns: &'m [CoreFn],
    run: Run,
    /// How many cells were made, with one for each update, which may make one.
    cells: usize,
    /// How many frames there are, and the most there were.
    frames: usize,
    most: usize,
    /// The function that runs, and what it captured.
    this: u32,
    captured: Vec<Val>,
}

enum Next {
    Jump(JoinId, Vec<Val>),
    /// It calls this last.
    Call(Val, Vec<Val>),
    Done,
}

impl Machine<'_> {
    /// Call `f`, and give what it gives.
    fn call(&mut self, f: Val, args: Vec<Val>, ty: RTy) -> Val {
        let outer = (self.this, std::mem::take(&mut self.captured));
        self.frames += 1;
        self.most = self.most.max(self.frames);
        let (mut f, mut args) = (f, args);
        let gave = loop {
            let Val::Closure(i, captures) = f else {
                panic!("a call of {f:?}")
            };
            let Some(body) = self.fns.get(usize::try_from(i).unwrap()) else {
                let mut seed = u64::from(i);
                for b in format!("{args:?}").bytes() {
                    seed = seed.wrapping_mul(0x100_0000_01b3) ^ u64::from(b);
                }
                self.run.calls.push((i, args));
                break value(&mut Dice(seed), ty);
            };
            assert_eq!(body.params.len(), args.len());
            (self.this, self.captured) = (i, captures);
            let mut env = body.params.iter().map(|p| p.id).zip(args).collect();
            match self.expr(&body.body, &mut env) {
                Next::Done => break self.run.gave.take().expect("it gave something"),
                Next::Call(to, with) => (f, args) = (to, with),
                Next::Jump(to, _) => panic!("a jump out to {to}"),
            }
        };
        self.frames -= 1;
        (self.this, self.captured) = outer;
        gave
    }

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
                    out @ (Next::Jump(..) | Next::Call(..) | Next::Done) => return out,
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
                CoreExpr::Probe {
                    op: ProbeOp::ArrayUncons,
                    args,
                    binds,
                    hit,
                    miss,
                } => {
                    let Val::Array(all) = &env[&args[0]] else {
                        panic!("the first of {:?}", env[&args[0]])
                    };
                    let found = all.split_first();
                    let found = found.map(|(first, rest)| [first.clone(), Val::Array(rest.into())]);
                    e = match found {
                        Some(found) => {
                            let binds = binds.iter().zip(found);
                            env.extend(binds.filter_map(|(b, val)| Some(((*b)?.id, val))));
                            hit
                        }
                        None => miss,
                    };
                }
                CoreExpr::Ret(l) => {
                    self.run.gave = Some(env[l].clone());
                    return Next::Done;
                }
                CoreExpr::TailCall { callee, args } => {
                    let args = args.iter().map(|l| env[l].clone()).collect();
                    return Next::Call(called(*callee, self.this, env), args);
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
            Atom::Call { callee, args } => {
                let args = all(args);
                self.call(called(*callee, self.this, env), args, ty)
            }
            Atom::Closure { func_idx, captures } => {
                self.cells += usize::from(!captures.is_empty());
                Val::Closure(func_idx.0, all(captures))
            }
            Atom::Load(Load::Capture(i)) => {
                self.captured[usize::try_from(i.0).expect("one of them")].clone()
            }
            Atom::PrimOp { op, args } => {
                let makes = match op {
                    PrimOp::MakeTuple => true,
                    _ => *op == PrimOp::MakeArray && !args.is_empty(),
                };
                self.cells += usize::from(makes);
                prim_of(*op, &all(args))
            }
            other => panic!("{other}"),
        }
    }
}

/// What `callee` is in the function `this`.
fn called(callee: Callee, this: u32, env: &HashMap<LocalId, Val>) -> Val {
    match callee {
        Callee::Known(f) => Val::Closure(f.0, Vec::new()),
        Callee::Local(l) => env[&l].clone(),
        Callee::Self_ => Val::Closure(this, Vec::new()),
    }
}

fn prim_of(op: PrimOp, args: &[Val]) -> Val {
    let at = usize::from;
    match (op, args) {
        (PrimOp::Field(i), [Val::Ctor(_, parts)]) => parts[at(i)].clone(),
        (PrimOp::TupleField(i), [Val::Tuple(parts)]) => parts[at(i)].clone(),
        (PrimOp::MakeTuple, parts) => Val::Tuple(parts.to_vec()),
        (PrimOp::MakeArray, elems) => Val::Array(elems.to_vec()),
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
pub(super) fn value(dice: &mut Dice, ty: RTy) -> Val {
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
pub(super) struct Maker {
    pub(super) dice: Dice,
    pub(super) next: u32,
    joins: u32,
    /// How much may still be made.
    left: usize,
    /// What is in scope.
    pub(super) scope: Vec<(u32, RTy)>,
    /// The functions of the program that it may call, and the lambdas that it may make.
    pub(super) calls: Vec<u32>,
    pub(super) lambdas: Vec<u32>,
    /// Those that take a lambda, an Int and anything, and those that take two lambdas and
    /// call themselves.
    pub(super) takers: Vec<u32>,
    pub(super) loops: Vec<u32>,
    /// Those that take an array apart, and the most elements that they are given.
    pub(super) walkers: Vec<Walker>,
    pub(super) longest: usize,
    /// What is known to be a constructor where it is.
    known: BTreeMap<u32, u16>,
    /// Which constructors a local can be where it is, when that is not all of them.
    can_be: BTreeMap<u32, Vec<u16>>,
    /// The joins in scope and what they take.
    open: Vec<(u32, Vec<RTy>)>,
}

/// A function that takes an array of `elem`s and anything, and perhaps a lambda that it calls with
/// each element.
#[derive(Clone, Copy)]
pub(super) struct Walker {
    pub(super) f: u32,
    pub(super) elem: RTy,
    pub(super) lambda: bool,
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
            _ if simple && ty != FUN => {
                call(FOREIGN + u32::try_from(self.dice.below(3)).unwrap(), &[])
            }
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
                1 => call(FOREIGN + 5, &[]),
                _ => {
                    let args = [self.local(FLOAT, out), self.local(FLOAT, out)];
                    prim(PrimOp::FloatMul, &args)
                }
            },
            FUN => {
                let of = *self.dice.pick(&self.lambdas.clone());
                let captures = LAMBDA_HOLDS.map(|ty| self.local(ty, out));
                Atom::Closure {
                    func_idx: FuncIdx(of),
                    captures: locals(&captures),
                }
            }
            ANY if !self.walkers.is_empty() && self.dice.one_in(2) => self.walked(out),
            ANY if !self.calls.is_empty() && self.dice.one_in(3) => {
                let f = *self.dice.pick(&self.calls.clone());
                let args = PARAMS.map(|(_, ty)| self.local(ty, out));
                call(f, &args)
            }
            ANY if !self.lambdas.is_empty() && self.dice.one_in(3) => {
                let f = self.local(FUN, out);
                let arg = self.local(INT, out);
                Atom::Call {
                    callee: Callee::Local(local(f)),
                    args: locals(&[arg]),
                }
            }
            ANY if !self.takers.is_empty() && self.dice.one_in(3) => {
                let f = *self.dice.pick(&self.takers.clone());
                let args = TAKES.map(|ty| self.local(ty, out));
                call(f, &args)
            }
            ANY if !self.loops.is_empty() && self.dice.one_in(2) => {
                let f = *self.dice.pick(&self.loops.clone());
                let args = LOOPS.map(|ty| self.local(ty, out));
                call(f, &args)
            }
            ANY => match self.dice.below(6) {
                0 => part(self.local(S, out), 1),
                1 => elem(self.local(PAIR, out), 1),
                2 => elem(self.local(TRIPLE, out), 2),
                3 => call(FOREIGN + 2, &[self.local(INT, out)]),
                _ => self
                    .part_of_known(ANY)
                    .unwrap_or_else(|| call(FOREIGN + 1, &[])),
            },
            V => match self.dice.below(7) {
                0 => call(FOREIGN + 6, &[self.local(INT, out)]),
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
                    None => call(FOREIGN + 6, &[]),
                },
                _ => {
                    known = Some(0);
                    let parts = [INT, ANY, BOOL].map(|ty| self.local(ty, out));
                    made(v(0), &parts)
                }
            },
            S => match self.dice.below(6) {
                0 => call(FOREIGN + 7, &[]),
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
                0 => call(FOREIGN + 8, &[]),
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

    /// A call of a walker with an array that is written out.
    fn walked(&mut self, out: &mut Vec<(u32, RTy, Atom)>) -> Atom {
        let of = *self.dice.pick(&self.walkers.clone());
        let n = self.dice.below(self.longest + 1);
        let elems: Vec<u32> = (0..n).map(|_| self.local(of.elem, out)).collect();
        let array = self.bind(ANY).id.0;
        out.push((array, ANY, prim(PrimOp::MakeArray, &elems)));
        // Something else may read it.
        if self.dice.one_in(8) {
            self.scope.push((array, ANY));
        }
        let mut args = vec![array, self.local(ANY, out)];
        if of.lambda {
            args.push(self.local(FUN, out));
        }
        call(of.f, &args)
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
    pub(super) fn branch(&mut self, depth: usize) -> CoreExpr {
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
                out.push((b.id.0, INT, call(FOREIGN + 9, &[arg])));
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
            if !self.calls.is_empty() && self.dice.one_in(3) {
                let f = *self.dice.pick(&self.calls.clone());
                let args = PARAMS.map(|(_, ty)| self.local(ty, out));
                return tail_call(Callee::Known(FuncIdx(f)), &args);
            }
            if !self.lambdas.is_empty() && self.dice.one_in(3) {
                let f = self.local(FUN, out);
                let arg = self.local(INT, out);
                return tail_call(Callee::Local(local(f)), &[arg]);
            }
            if self.dice.one_in(3) {
                return tail_call(Callee::Known(FuncIdx(FOREIGN + 11)), &[arg]);
            }
            let b = self.bind(ANY);
            out.push((b.id.0, ANY, call(FOREIGN + 10, &[arg])));
            return ret(b.id.0);
        }
        let back = self.dice.below(2).min(open.len() - 1);
        let (to, tys) = &open[open.len() - 1 - back];
        let args: Vec<u32> = tys.iter().map(|ty| self.local(*ty, out)).collect();
        jump(*to, &args)
    }
}

/// What a lambda holds.
pub(super) const LAMBDA_HOLDS: [RTy; 2] = [INT, ANY];

/// What a function takes that takes a lambda.
pub(super) const TAKES: [RTy; 3] = [FUN, INT, ANY];

/// What a function takes that calls itself and lambdas.
pub(super) const LOOPS: [RTy; 4] = [FUN, FUN, INT, ANY];

/// The first function that the program does not have.
const FOREIGN: u32 = 1000;

pub(super) const PARAMS: [(u32, RTy); 5] = [(1, INT), (2, ANY), (3, V), (4, S), (5, TRIPLE)];

impl Maker {
    /// A function that takes what [`LOOPS`] are and calls itself as often as its Int says. Most
    /// pass each lambda on in its place and do nothing else with it but call it.
    pub(super) fn turning(&mut self) -> CoreExpr {
        let (f, g, n, acc) = (1, 2, 3, 4);
        self.scope = vec![(n, INT), (acc, ANY)];
        self.next = 10;
        let mut ids = 100..;
        let mut id = || ids.next().expect("there is one");
        let mut lets = Vec::new();
        let (zero, stop) = (id(), id());
        lets.push((zero, INT, constant(0)));
        lets.push((stop, BOOL, prim(PrimOp::IntLt, &[n, zero])));
        let called = |of: u32, with: u32| Atom::Call {
            callee: Callee::Local(local(of)),
            args: locals(&[with]),
        };
        // What ends it may call one, or call it last, or give it away.
        let end = match self.dice.below(6) {
            0 => tail_call(Callee::Local(local(f)), &[n]),
            1 => {
                let x = id();
                self.scope.push((x, ANY));
                let rest = self.branch(1);
                self.scope.pop();
                all(vec![(x, ANY, called(g, n))], rest)
            }
            2 if self.dice.one_in(3) => {
                let x = id();
                let given = call(FOREIGN + 12, &[f]);
                all(vec![(x, ANY, given)], ret(x))
            }
            _ => self.branch(1),
        };
        let mut turn = Vec::new();
        let (one, less, fewer, x) = (id(), id(), id(), id());
        turn.push((one, INT, constant(1)));
        turn.push((less, INT, prim(PrimOp::IntNeg, &[one])));
        turn.push((fewer, INT, prim(PrimOp::IntAdd, &[n, less])));
        turn.push((x, ANY, called(f, n)));
        let y = match self.dice.one_in(2) {
            true => {
                let y = id();
                turn.push((y, ANY, called(g, fewer)));
                y
            }
            false => x,
        };
        let passed = match self.dice.below(8) {
            0 => [g, f],
            1 => [f, f],
            _ => [f, g],
        };
        let with = [passed[0], passed[1], fewer, y];
        let again = match self.dice.one_in(3) {
            true => {
                let z = id();
                let again = Atom::Call {
                    callee: Callee::Self_,
                    args: locals(&with),
                };
                turn.push((z, ANY, again));
                self.scope
                    .extend([(x, ANY), (y, ANY), (z, ANY), (fewer, INT)]);
                self.branch(1)
            }
            false => tail_call(Callee::Self_, &with),
        };
        all(lets, iff(stop, end, all(turn, again)))
    }

    /// What such a function does. Most go round in one place, and some stop early.
    pub(super) fn walking(&mut self, of: Walker) -> CoreExpr {
        let (array, acc, f) = (1, 2, 3);
        let (h, t, x, z) = (500, 501, 502, 503);
        self.scope = vec![(acc, ANY)];
        self.next = 10;
        let called = |with: u32| Atom::Call {
            callee: Callee::Local(local(f)),
            args: locals(&[with]),
        };
        let miss = match self.dice.below(4) {
            0 if of.lambda => {
                let one = z + 2;
                let last = tail_call(Callee::Local(local(f)), &[one]);
                all(vec![(one, INT, constant(1))], last)
            }
            1 => self.branch(1),
            _ => ret(acc),
        };
        self.scope.push((h, of.elem));
        let gives = match of.lambda {
            true => called(h),
            false => call(FOREIGN + 4, &[acc, h]),
        };
        let mut turn = vec![(x, ANY, gives)];
        self.scope.push((x, ANY));
        let next = match self.dice.one_in(6) {
            true => self.local(ANY, &mut turn),
            false => x,
        };
        let mut with = vec![t, next];
        with.extend(of.lambda.then_some(f));
        let again = || tail_call(Callee::Self_, &with);
        let end = match self.dice.below(8) {
            0 | 1 => {
                let stop = self.local(BOOL, &mut turn);
                iff(stop, self.branch(1), again())
            }
            2 => iff(self.local(BOOL, &mut turn), again(), again()),
            3 => {
                let again = Atom::Call {
                    callee: Callee::Self_,
                    args: locals(&with),
                };
                turn.push((z, ANY, again));
                self.scope.push((z, ANY));
                self.branch(1)
            }
            _ => again(),
        };
        let mut front = Vec::new();
        if self.dice.one_in(4) {
            front.push((z + 1, ANY, call(FOREIGN + 5, &[acc])));
        }
        let probe = CoreExpr::Probe {
            op: ProbeOp::ArrayUncons,
            args: locals(&[array]),
            binds: vec![Some(bind(h, of.elem)), Some(bind(t, ANY))],
            hit: Box::new(all(turn, end)),
            miss: Box::new(miss),
        };
        all(front, probe)
    }

    pub(super) fn new(dice: Dice, left: usize) -> Maker {
        Maker {
            dice,
            next: 5,
            joins: 0,
            left,
            scope: PARAMS.to_vec(),
            calls: Vec::new(),
            lambdas: Vec::new(),
            takers: Vec::new(),
            loops: Vec::new(),
            walkers: Vec::new(),
            longest: 0,
            known: BTreeMap::new(),
            can_be: BTreeMap::new(),
            open: Vec::new(),
        }
    }
}

fn function(seed: u64) -> CoreFn {
    let mut m = Maker::new(Dice(seed << 20), 120);
    let depth = 2 + m.dice.below(4);
    let body = m.branch(depth);
    let params = PARAMS.iter().map(|(id, ty)| bind(*id, *ty)).collect();
    func(params, body, ANY)
}

/// Run the first of `fns` with `args`, and say what it did and how many cells it made.
pub(super) fn run(fns: &[CoreFn], consts: &Consts, args: &[Val]) -> (Run, usize, usize) {
    let mut machine = Machine {
        consts,
        fns,
        run: Run::default(),
        cells: 0,
        frames: 0,
        most: 0,
        this: 0,
        captured: Vec::new(),
    };
    let gave = machine.call(Val::Closure(0, Vec::new()), args.to_vec(), ANY);
    machine.run.gave = Some(gave);
    (machine.run, machine.cells, machine.most)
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
            let (did, cells, _) = run(std::slice::from_ref(core), consts, args);
            (did, cells)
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
            quiet: QUIET,
        };
        let mut after = Vec::new();
        let mut each = |core: &CoreFn, locals: &TiVec<LocalId, RTy>| {
            counted(&pool, locals, core, Body::Function);
            after.push(core.clone());
        };
        let walked_over = walks(
            around,
            &mut all_consts,
            &mut f,
            Body::Function,
            None,
            &mut each,
        );
        done.add(&walked_over.rules);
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

/// `f`, which was made of `core`, does what that does, as it is and after each time it has been walked over.
/// Gives what the walks did.
fn does_the_same(seed: u64, core: &CoreFn, mut f: Lowered) -> Done {
    let (pool, shapes) = (pool(), shapes());
    let mut dice = Dice(seed << 8 | 1);
    let args = || PARAMS.iter().map(|(_, ty)| value(&mut dice, *ty)).collect();
    let given: Vec<Vec<Val>> = std::iter::repeat_with(args).take(6).collect();
    let mut consts = consts();
    let want: Vec<_> = given
        .iter()
        .map(|args| run(std::slice::from_ref(core), &consts, args).0)
        .collect();
    let around = Around {
        pool: &pool,
        shapes: &shapes,
        quiet: QUIET,
    };
    let mut after = vec![f.core.clone()];
    // A copy may have a case in it that cannot be, until it has been walked over.
    let mut each = |core: &CoreFn, locals: &TiVec<LocalId, RTy>| {
        counted(&pool, locals, core, Body::Function);
        after.push(core.clone());
    };
    let done = walks(around, &mut consts, &mut f, Body::Settled, None, &mut each);
    for now in &after {
        for (args, want) in given.iter().zip(&want) {
            let got = run(std::slice::from_ref(now), &consts, args).0;
            assert_eq!(got, *want, "{seed}: {args:?}\n{core}{now}");
        }
    }
    done
}

/// Where each way to a join gets what is behind it for itself, or each Bool that the ways give does, a function
/// does the same, with that as it is and once it has been walked over.
#[test]
fn a_function_does_the_same_with_what_is_behind_a_join_on_each_way() {
    let [mut by_case, mut told, mut by_bool, mut known] = [0; 4];
    for seed in 0..12_000 {
        let core = function(seed);
        let mut f = lowered(core.clone());
        let asks = |bools: bool| {
            let asks = crate::told::asks_again(&core.body, &|_| Ok(bools));
            asks.expect("nothing is asked of a type")
        };
        if !crate::told::copy(&mut f, &mut |_| Ok(true)).expect("it is well made") {
            continue;
        }
        assert!(asks(true), "{core}");
        let done = does_the_same(seed, &core, f);
        match asks(false) {
            true => {
                by_case += 1;
                told += usize::from(done.rules.times(Rule::KnownVariant) > 0);
            }
            false => {
                by_bool += 1;
                known += usize::from(done.rules.times(Rule::KnownBool) > 0);
            }
        }
    }
    let found = [by_case, told, by_bool, known];
    let enough = found.iter().zip([100, 50, 100, 100]);
    assert!(enough.into_iter().all(|(n, least)| *n > least), "{found:?}");
}

/// A function that makes a cell in front of a branch, which one way only updates.
fn parted(seed: u64) -> CoreFn {
    let mut m = Maker::new(Dice(seed << 20 | 3), 60);
    let mut out = Vec::new();
    let conds = [m.local(BOOL, &mut out), m.local(BOOL, &mut out)];
    let cell = match m.dice.one_in(2) {
        true => m.bind(S),
        false => m.bind(V),
    };
    let (of, parts) = match cell.ty {
        S => (s(), vec![INT, ANY]),
        _ => (v(0), vec![INT, ANY, BOOL]),
    };
    let parts: Vec<u32> = parts.into_iter().map(|ty| m.local(ty, &mut out)).collect();
    out.push((cell.id.0, cell.ty, made(of, &parts)));
    if m.dice.one_in(3) {
        m.made(PAIR, &mut out);
    }
    let mut lines = Vec::new();
    let scope = m.scope.clone();
    let set = match m.dice.one_in(2) {
        true => (0, m.local(INT, &mut lines)),
        false => (1, m.local(ANY, &mut lines)),
    };
    let new = m.bind(cell.ty);
    lines.push((new.id.0, cell.ty, update(cell.id.0, of, &[set])));
    m.scope.push((new.id.0, cell.ty));
    let updates = all(lines, m.branch(2));
    // The others may do with it what they like.
    m.scope = scope;
    m.scope.push((cell.id.0, cell.ty));
    if cell.ty == V {
        m.known.insert(cell.id.0, of.variant_idx);
    }
    let mut ways = [updates, m.branch(2)];
    if m.dice.one_in(3) {
        let inner = m.branch(1);
        let [updates, _] = &mut ways;
        let outer = std::mem::replace(updates, CoreExpr::NoArm);
        *updates = iff(conds[1], outer, inner);
    }
    if m.dice.one_in(2) {
        ways.reverse();
    }
    let [then, els] = ways;
    let params = PARAMS.iter().map(|(id, ty)| bind(*id, *ty)).collect();
    func(params, all(out, iff(conds[0], then, els)), ANY)
}

/// So it does where a cell is made in each way on that reads it.
#[test]
fn a_function_does_the_same_with_a_cell_made_on_each_way() {
    let (mut copied, mut merged) = (0, 0);
    for seed in 0..3_000 {
        let core = parted(seed);
        let mut f = lowered(core.clone());
        let may = crate::sink::may_copy(&core.body);
        if !crate::sink::copy(&mut f, &mut |_| Ok(true)).expect("it is well made") {
            continue;
        }
        assert!(may, "{core}");
        copied += 1;
        let done = does_the_same(seed, &core, f);
        merged += usize::from(done.rules.times(Rule::Merged) > 0);
    }
    assert!(copied > 1_000 && merged > 200, "{copied} {merged}");
}
