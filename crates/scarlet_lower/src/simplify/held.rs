//! How many values a function holds at once.

use std::collections::{BTreeMap, BTreeSet};

use scarlet_ir::core_ir::FuncIdx;

use super::Each;
use crate::{Atom, Callee, CoreExpr, CoreFn, LocalId};

/// The most that can be held at any point of `f`, or a few more than that. Laid out as
/// a backend does, a local is held at most from where it is bound to the last place that
/// names it.
pub(super) fn most(f: &CoreFn) -> usize {
    Held::of(f).most
}

/// How many values a function holds.
pub(crate) struct Held {
    pub most: usize,
    /// How many it holds across where it calls each function or makes a closure of it,
    /// the last place of each.
    pub across: BTreeMap<FuncIdx, usize>,
}

impl Held {
    pub(crate) fn of(f: &CoreFn) -> Held {
        let mut places = BTreeMap::new();
        let spans = spans(f, |f, at| {
            places.insert(f, at);
        });
        let (held, most) = spans.held();
        let across = places.into_iter();
        let across = across.map(|(f, at)| (f, held.get(at).copied().unwrap_or(0)));
        let across = across.collect();
        Held { most, across }
    }
}

/// The locals that `f` works out and holds no more where it calls itself and goes on, as far
/// as it is laid out so. A constant is not worked out.
pub(super) fn dead_at_turns(f: &CoreFn) -> BTreeSet<LocalId> {
    let Spans {
        of, turn, consts, ..
    } = spans(f, |_, _| {});
    let Some(turn) = turn else {
        return BTreeSet::new();
    };
    let all = (0..).map(LocalId).zip(&of.0);
    let dead = all.filter_map(|(l, span)| span.is_some_and(|(_, last)| last < turn).then_some(l));
    let consts: BTreeSet<LocalId> = consts.into_iter().collect();
    dead.filter(|l| !consts.contains(l)).collect()
}

/// Where each local of `f` is held. `named` is told of each place that names a function.
fn spans(f: &CoreFn, mut named: impl FnMut(FuncIdx, usize)) -> Spans {
    let mut spans = Spans::default();
    f.params.iter().for_each(|p| spans.bind(p.id));
    let mut work = vec![&f.body];
    while let Some(e) = work.pop() {
        spans.at = spans.at.saturating_add(1);
        match e {
            CoreExpr::Let { bind, rhs, body } => {
                rhs.for_each_operand(|l| spans.read(l));
                spans.bind(bind.id);
                match rhs {
                    Atom::Closure { func_idx: f, .. }
                    | Atom::Call {
                        callee: Callee::Known(f),
                        ..
                    } => named(*f, spans.at),
                    Atom::Call {
                        callee: Callee::Self_,
                        ..
                    } => spans.turn = Some(spans.at),
                    Atom::Const(_) => spans.consts.push(bind.id),
                    Atom::Call {
                        callee: Callee::Local(_),
                        ..
                    }
                    | Atom::Local(_)
                    | Atom::Nil
                    | Atom::Bool(_)
                    | Atom::Load(_)
                    | Atom::Ctor { .. }
                    | Atom::Update { .. }
                    | Atom::PrimOp { .. }
                    | Atom::Intrinsic { .. } => {}
                }
                work.push(body);
            }
            CoreExpr::SetGlobal { value, body, .. } => {
                spans.read(*value);
                work.push(body);
            }
            CoreExpr::Join {
                params, cont, body, ..
            } => {
                // A jump writes them, so they are held from the body on.
                params.iter().for_each(|p| spans.bind(p.id));
                work.extend([&**cont, &**body]);
            }
            CoreExpr::Drop { local, body } => {
                spans.read(*local);
                work.push(body);
            }
            CoreExpr::Open {
                cell, fields, body, ..
            } => {
                spans.read(*cell);
                fields.iter().for_each(|(_, b)| spans.bind(b.id));
                work.push(body);
            }
            CoreExpr::Switch {
                scrut,
                cases,
                default,
            } => {
                spans.read(*scrut);
                work.extend(default.as_deref());
                work.extend(cases.arms().into_iter().rev());
            }
            CoreExpr::If { cond, then, els } => {
                spans.read(*cond);
                work.extend([&**els, &**then]);
            }
            CoreExpr::Probe {
                args,
                binds,
                hit,
                miss,
                ..
            } => {
                args.iter().for_each(|l| spans.read(*l));
                binds.iter().flatten().for_each(|b| spans.bind(b.id));
                work.extend([&**miss, &**hit]);
            }
            CoreExpr::NoArm => {}
            CoreExpr::Ret(value) => spans.read(*value),
            CoreExpr::TailCall { callee, args } => {
                callee.local().into_iter().for_each(|f| spans.read(f));
                args.iter().for_each(|l| spans.read(*l));
                if let Callee::Known(f) = callee {
                    named(*f, spans.at);
                }
            }
            CoreExpr::Jump { args, .. } => args.iter().for_each(|l| spans.read(*l)),
        }
    }
    spans
}

/// Where each local is held.
#[derive(Default)]
struct Spans {
    at: usize,
    /// Where each is bound, and the last place that names it.
    of: Each<Option<(usize, usize)>>,
    /// The last place where the function calls itself and goes on.
    turn: Option<usize>,
    /// Those that are constants.
    consts: Vec<LocalId>,
}

impl Spans {
    fn bind(&mut self, l: LocalId) {
        self.of.set(l, Some((self.at, self.at)));
    }

    fn read(&mut self, l: LocalId) {
        let at = self.at;
        if let Some(Some((_, last))) = self.of.slot(l) {
            *last = at;
        }
    }

    /// How many are held across each place, from in front of it to behind it, and the most
    /// that are held anywhere.
    fn held(&self) -> (Vec<usize>, usize) {
        // How many more are held from each place on than before it, and how many
        // are held no more behind it.
        let places = self.at.saturating_add(1);
        let (mut more, mut fewer) = (vec![0usize; places], vec![0usize; places]);
        // Those that are bound and held no more at one place are both there.
        let mut across = vec![0usize; places];
        for (from, to) in self.of.0.iter().flatten() {
            for (counts, at) in [(&mut more, from), (&mut fewer, to)] {
                if let Some(n) = counts.get_mut(*at) {
                    *n = n.saturating_add(1);
                }
            }
            if from == to
                && let Some(n) = across.get_mut(*from)
            {
                *n = n.saturating_add(1);
            }
        }
        let (mut held, mut most) = (0usize, 0usize);
        for ((more, fewer), across) in more.into_iter().zip(fewer).zip(&mut across) {
            let here = held.saturating_add(more);
            most = most.max(here);
            held = here.saturating_sub(fewer);
            // Not those that end here, and not those that start, but for what does both.
            *across = held.saturating_add(*across).saturating_sub(more);
        }
        (across, most)
    }
}
