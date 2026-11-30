//! How many values a function holds at once.

use super::Each;
use crate::{CoreExpr, CoreFn, LocalId};

/// The most that can be held at any point of `f`, or a few more than that. Laid out as
/// a backend does, a local is held at most from where it is bound to the last place that
/// names it.
pub(super) fn most(f: &CoreFn) -> usize {
    let mut spans = Spans::default();
    f.params.iter().for_each(|p| spans.bind(p.id));
    let mut work = vec![&f.body];
    while let Some(e) = work.pop() {
        spans.at = spans.at.saturating_add(1);
        match e {
            CoreExpr::Let { bind, rhs, body } => {
                rhs.for_each_operand(|l| spans.read(l));
                spans.bind(bind.id);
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
            }
            CoreExpr::Jump { args, .. } => args.iter().for_each(|l| spans.read(*l)),
        }
    }
    spans.most()
}

/// Where each local is held.
#[derive(Default)]
struct Spans {
    at: usize,
    /// Where each is bound, and the last place that names it.
    of: Each<Option<(usize, usize)>>,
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

    fn most(&self) -> usize {
        // How many more are held from each place on than before it, and how many
        // are held no more behind it.
        let places = self.at.saturating_add(1);
        let (mut more, mut fewer) = (vec![0usize; places], vec![0usize; places]);
        for (from, to) in self.of.0.iter().flatten() {
            for (counts, at) in [(&mut more, from), (&mut fewer, to)] {
                if let Some(n) = counts.get_mut(*at) {
                    *n = n.saturating_add(1);
                }
            }
        }
        let (mut held, mut most) = (0usize, 0usize);
        for (more, fewer) in more.into_iter().zip(fewer) {
            held = held.saturating_add(more);
            most = most.max(held);
            held = held.saturating_sub(fewer);
        }
        most
    }
}
