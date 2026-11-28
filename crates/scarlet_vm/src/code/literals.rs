//! Long literals and joins of strings made a piece at a time, for a function that
//! has more values at once than a frame has registers.
//!
//! Core IR works out every element of an array literal and then makes the
//! array, so each element needs a register until the last is ready. A table
//! of 300 numbers would not fit. Here the array is made of its first few
//! elements as soon as those are ready, and the rest are put on its end as
//! they come. That is how Lua builds a long table. The elements after a spread
//! are put on its end a piece at a time too, and those before one are made into
//! an array of their own, which is then joined to it. An interpolation, a chain
//! of `+` on strings and a binary literal are joined a piece at a time in the
//! same way. Joins of strings inside one another can be too much for a frame
//! when none of them is long, because each holds its parts while the next is
//! made. [`Cuts`] says how those are cut.

use std::collections::{BTreeSet, HashMap};

use scarlet_ir::core_ir::{
    Atom, CoreBind, CoreExpr, CoreFn, GlobalSlot, JoinId, LocalId, PrimOp, VariantRef,
};
use scarlet_ir::rty::RTy;

/// How many elements a piece has. It is what one leaf of an array holds.
const PIECE: usize = 32;

/// Which literals are made in pieces. The later ones free more registers and make more
/// cells.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Cuts {
    /// Those of more than [`PIECE`] elements, in pieces of that many.
    Long,
    /// Those, and every string that another string is joined for between two of its parts.
    /// It is joined up to there first, so it holds one value while the other is made.
    Nested,
    /// Those, and every string that is joined of more than two parts, a part at a time. So
    /// no more is held while a part is computed than the string up to there.
    EveryJoin,
}

impl Cuts {
    /// In the order they are tried.
    pub(super) const ALL: [Cuts; 3] = [Cuts::Long, Cuts::Nested, Cuts::EveryJoin];
}

/// `f` with every literal of more than one piece made in pieces, or `None`
/// when it has none.
pub(super) fn in_pieces(f: &CoreFn, cuts: Cuts) -> Option<CoreFn> {
    let mut names = Locals::default();
    f.params.iter().for_each(|p| names.name(p.id));
    names.walk(&f.body);
    let mut cut = Cut {
        cuts,
        names,
        reached: f.body.always_reached(),
        pieces: 0,
    };
    let body = cut.expr(&f.body);
    (cut.pieces > 0).then(|| CoreFn {
        params: f.params.clone(),
        body,
        ret_ty: f.ret_ty,
    })
}

/// A literal of more than one piece.
struct Literal<'a> {
    /// What its elements go on the end of, when it spells that.
    onto: Option<LocalId>,
    elements: &'a [LocalId],
    /// What comes after its elements, when it spells that.
    before: Option<LocalId>,
    /// What makes the first piece, when there is nothing to put it on.
    first: PrimOp,
    /// What puts a piece on the end of those before it.
    next: PrimOp,
}

impl<'a> Literal<'a> {
    fn of(rhs: &'a Atom) -> Option<Literal<'a>> {
        let Atom::PrimOp { op, args } = rhs else {
            return None;
        };
        let array = |onto, elements, before| Literal {
            onto,
            elements,
            before,
            first: PrimOp::MakeArray,
            next: PrimOp::ArrayAppend,
        };
        let literal = if *op == PrimOp::MakeArray {
            array(None, args, None)
        } else if *op == PrimOp::ArrayAppend {
            let (onto, elements) = args.split_first()?;
            array(Some(*onto), elements, None)
        } else if *op == PrimOp::ArrayPrepend {
            let (before, elements) = args.split_last()?;
            array(None, elements, Some(*before))
        } else if *op == PrimOp::StringConcatMany || *op == PrimOp::BinaryConcatMany {
            Literal {
                onto: None,
                elements: args,
                before: None,
                first: *op,
                next: *op,
            }
        } else {
            return None;
        };
        Some(literal)
    }

    /// The elements of each piece.
    fn pieces(&self, cuts: Cuts, places: &Places) -> Vec<&'a [LocalId]> {
        let mut pieces = Vec::new();
        let mut rest = self.elements;
        let mut joins = 0;
        while !rest.is_empty() {
            // There is nothing to join to before the first.
            let least = if pieces.is_empty() { 2 } else { 1 };
            let mut len: usize = 0;
            for l in rest.iter().take(PIECE) {
                let before = joins.max(places.joins_before(*l));
                let ends = match cuts {
                    Cuts::Long => false,
                    Cuts::Nested => before > joins,
                    Cuts::EveryJoin => true,
                };
                if ends && len >= least && self.first == PrimOp::StringConcatMany {
                    break;
                }
                joins = before;
                len = len.saturating_add(1);
            }
            let (piece, more) = rest.split_at_checked(len).unwrap_or((rest, &[]));
            pieces.push(piece);
            rest = more;
        }
        pieces
    }

    /// What makes `piece`, on the end of `so_far`.
    fn piece(&self, so_far: Option<LocalId>, piece: &[LocalId]) -> Atom {
        match so_far {
            None => Atom::prim(self.first, piece.to_vec()),
            Some(l) => {
                let args = std::iter::once(l).chain(piece.iter().copied());
                Atom::prim(self.next, args.collect())
            }
        }
    }
}

/// Every local a function names, and how often.
#[derive(Default)]
struct Locals {
    highest: u32,
    /// How often each is read or dropped.
    times: HashMap<LocalId, u32>,
}

impl Locals {
    fn name(&mut self, l: LocalId) {
        self.highest = self.highest.max(l.0);
    }

    fn read(&mut self, l: LocalId) {
        let n = self.times.entry(l).or_default();
        *n = n.saturating_add(1);
    }

    fn atom(&mut self, atom: &Atom) {
        atom.for_each_operand(|l| self.read(l));
    }

    fn walk(&mut self, e: &CoreExpr) {
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    self.name(bind.id);
                    self.atom(rhs);
                    todo.push(body);
                }
                CoreExpr::SetGlobal { value, body, .. } => {
                    self.read(*value);
                    todo.push(body);
                }
                CoreExpr::Join {
                    params, cont, body, ..
                } => {
                    params.iter().for_each(|p| self.name(p.id));
                    todo.extend([&**cont, &**body]);
                }
                CoreExpr::Drop { local, body } => {
                    self.read(*local);
                    todo.push(body);
                }
                CoreExpr::Open {
                    cell, fields, body, ..
                } => {
                    self.read(*cell);
                    fields.iter().for_each(|(_, b)| self.name(b.id));
                    todo.push(body);
                }
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default,
                } => {
                    self.read(*scrut);
                    todo.extend(cases.arms());
                    todo.extend(default.as_deref());
                }
                CoreExpr::NoArm => {}
                CoreExpr::Probe {
                    args,
                    binds,
                    hit,
                    miss,
                    ..
                } => {
                    args.iter().for_each(|l| self.read(*l));
                    binds.iter().flatten().for_each(|b| self.name(b.id));
                    todo.extend([&**hit, &**miss]);
                }
                CoreExpr::If { cond, then, els } => {
                    self.read(*cond);
                    todo.extend([&**then, &**els]);
                }
                CoreExpr::Ret(value) => self.read(*value),
                CoreExpr::TailCall { callee, args } => {
                    callee.local().into_iter().for_each(|f| self.read(f));
                    args.iter().for_each(|l| self.read(*l));
                }
                CoreExpr::Jump { args, .. } => args.iter().for_each(|l| self.read(*l)),
            }
        }
    }
}

/// One node of a spine.
enum Step {
    Let(CoreBind, Atom),
    SetGlobal(GlobalSlot, LocalId),
    Join(JoinId, Vec<CoreBind>, CoreExpr),
    Drop(LocalId),
    Open(LocalId, VariantRef, Vec<(u16, CoreBind)>),
}

impl Step {
    /// The node, in front of `rest`.
    fn before(self, rest: CoreExpr) -> CoreExpr {
        let rest = Box::new(rest);
        match self {
            Step::Let(bind, rhs) => CoreExpr::Let {
                bind,
                rhs,
                body: rest,
            },
            Step::SetGlobal(slot, value) => CoreExpr::SetGlobal {
                slot,
                value,
                body: rest,
            },
            Step::Join(id, params, body) => CoreExpr::Join {
                id,
                params,
                cont: rest,
                body: Box::new(body),
            },
            Step::Drop(local) => CoreExpr::Drop { local, body: rest },
            Step::Open(cell, variant, fields) => CoreExpr::Open {
                cell,
                variant,
                fields,
                body: rest,
            },
        }
    }

    /// The locals this gives a value.
    fn binds(&self) -> Vec<LocalId> {
        match self {
            Step::Let(bind, _) => vec![bind.id],
            Step::Join(_, params, _) => params.iter().map(|b| b.id).collect(),
            Step::Open(_, _, fields) => fields.iter().map(|(_, b)| b.id).collect(),
            Step::SetGlobal(..) | Step::Drop(_) => Vec::new(),
        }
    }
}

/// Where the values of a straight run are there.
struct Places {
    /// The step that gives each local its value.
    bound: HashMap<LocalId, usize>,
    /// How many joins of strings there are in the steps up to each, and in it. What a
    /// branch makes counts as one.
    joins: Vec<usize>,
}

impl Places {
    fn of(steps: &[Step]) -> Places {
        let mut places = Places {
            bound: HashMap::new(),
            joins: Vec::with_capacity(steps.len()),
        };
        let mut joins: usize = 0;
        for (i, step) in steps.iter().enumerate() {
            let local = step.binds().into_iter().map(|b| (b, i));
            places.bound.extend(local);
            let join = match step {
                Step::Let(_, Atom::PrimOp { op, .. }) => {
                    *op == PrimOp::StringConcat || *op == PrimOp::StringConcatMany
                }
                Step::Let(..) | Step::SetGlobal(..) | Step::Drop(_) | Step::Open(..) => false,
                Step::Join(..) => true,
            };
            joins = joins.saturating_add(usize::from(join));
            places.joins.push(joins);
        }
        places
    }

    /// The first step that comes when `l` has its value.
    fn after(&self, l: LocalId) -> usize {
        let at = self.bound.get(&l);
        at.map_or(0, |at| at.saturating_add(1))
    }

    /// How many joins of strings are done when `l` has its value.
    fn joins_before(&self, l: LocalId) -> usize {
        let at = self.bound.get(&l).and_then(|at| self.joins.get(*at));
        at.copied().unwrap_or(0)
    }
}

struct Cut {
    cuts: Cuts,
    names: Locals,
    /// The joins that every way through their body comes to.
    reached: BTreeSet<JoinId>,
    /// How many pieces were made.
    pieces: usize,
}

impl Cut {
    fn fresh(&mut self, ty: RTy) -> Option<CoreBind> {
        self.names.highest = self.names.highest.checked_add(1)?;
        Some(CoreBind::new(LocalId(self.names.highest), ty))
    }

    /// `e` with its literals in pieces.
    fn expr(&mut self, mut e: &CoreExpr) -> CoreExpr {
        let mut runs = vec![Vec::new()];
        let end = loop {
            // Some ways do not come past this, so nothing that is needed past it
            // goes in front.
            let parts = matches!(e, CoreExpr::Join { id, .. } if !self.reached.contains(id));
            let (step, rest) = match e {
                CoreExpr::Let { bind, rhs, body } => (Step::Let(*bind, rhs.clone()), body),
                CoreExpr::SetGlobal { slot, value, body } => (Step::SetGlobal(*slot, *value), body),
                CoreExpr::Join {
                    id,
                    params,
                    cont,
                    body,
                } => {
                    let body = self.expr(body);
                    (Step::Join(*id, params.clone(), body), cont)
                }
                CoreExpr::Drop { local, body } => (Step::Drop(*local), body),
                CoreExpr::If { cond, then, els } => {
                    break CoreExpr::If {
                        cond: *cond,
                        then: Box::new(self.expr(then)),
                        els: Box::new(self.expr(els)),
                    };
                }
                CoreExpr::Probe {
                    op,
                    args,
                    binds,
                    hit,
                    miss,
                } => {
                    break CoreExpr::Probe {
                        op: *op,
                        args: args.clone(),
                        binds: binds.clone(),
                        hit: Box::new(self.expr(hit)),
                        miss: Box::new(self.expr(miss)),
                    };
                }
                CoreExpr::Open {
                    cell,
                    variant,
                    fields,
                    body,
                } => (Step::Open(*cell, *variant, fields.clone()), body),
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default,
                } => {
                    let cases = cases.map(|arm| self.expr(arm));
                    let default = default.as_ref().map(|arm| Box::new(self.expr(arm)));
                    break CoreExpr::Switch {
                        scrut: *scrut,
                        cases,
                        default,
                    };
                }
                CoreExpr::Ret(_)
                | CoreExpr::TailCall { .. }
                | CoreExpr::Jump { .. }
                | CoreExpr::NoArm => break e.clone(),
            };
            if let Some(run) = runs.last_mut() {
                run.push(step);
            }
            if parts {
                runs.push(Vec::new());
            }
            e = rest;
        };
        let runs = runs.into_iter().rev();
        runs.fold(end, |end, run| {
            let steps = self.run(run);
            steps.into_iter().rev().fold(end, |rest, s| s.before(rest))
        })
    }

    /// A straight run of code with its literals in pieces. Each piece goes as
    /// early as it can, straight after the last of its elements.
    fn run(&mut self, steps: Vec<Step>) -> Vec<Step> {
        let places = Places::of(&steps);
        // The step that drops each local.
        let mut dropped = HashMap::new();
        for (i, step) in steps.iter().enumerate() {
            if let Step::Drop(l) = step {
                dropped.insert(*l, i);
            }
        }
        // What goes after each step, with what goes before the first in front.
        let mut after: Vec<Vec<Step>> = Vec::new();
        after.resize_with(steps.len().saturating_add(1), Vec::new);
        // The drops that were moved, and what each literal became.
        let mut moved = vec![false; steps.len()];
        let mut became: HashMap<usize, Atom> = HashMap::new();
        for (i, step) in steps.iter().enumerate() {
            let Step::Let(bind, rhs) = step else { continue };
            let Some(literal) = Literal::of(rhs) else {
                continue;
            };
            let pieces = literal.pieces(self.cuts, &places);
            if pieces.len() < 2 {
                continue;
            }
            let mut pieces = pieces.into_iter().peekable();
            let mut place = 0;
            let mut so_far = literal.onto;
            // The piece before, which is not needed once it is in this one.
            let mut spent: Option<LocalId> = None;
            while let Some(piece) = pieces.next() {
                let made = literal.piece(so_far, piece);
                let dead = spent.map(Step::Drop);
                // The last piece is the literal, unless something comes after
                // its elements.
                if pieces.peek().is_none() && literal.before.is_none() {
                    became.insert(i, made);
                    if let Some(here) = after.get_mut(i.saturating_add(1)) {
                        here.extend(dead);
                    }
                    continue;
                }
                let Some(part) = self.fresh(bind.ty) else {
                    return steps;
                };
                let needed = literal.onto.iter().chain(piece);
                place = needed.fold(place, |p, l| p.max(places.after(*l)));
                let Some(here) = after.get_mut(place) else {
                    return steps;
                };
                so_far = Some(part.id);
                spent = so_far;
                here.push(Step::Let(part, made));
                here.extend(dead);
                // An element that is only here and then dropped can be given
                // up now, and its register with it.
                for l in piece {
                    if self.names.times.get(l) == Some(&2)
                        && let Some(d) = dropped.get(l).filter(|d| **d > i)
                        && let Some(Step::Drop(l)) = steps.get(*d)
                        && let Some(moved) = moved.get_mut(*d)
                        && !*moved
                    {
                        *moved = true;
                        here.push(Step::Drop(*l));
                    }
                }
                self.pieces = self.pieces.saturating_add(1);
            }
            // The elements are an array of their own by now.
            if let (Some(front), Some(back)) = (so_far, literal.before) {
                became.insert(i, Atom::prim(PrimOp::ArrayConcat, vec![front, back]));
                if let Some(here) = after.get_mut(i.saturating_add(1)) {
                    here.push(Step::Drop(front));
                }
            }
        }
        let mut out = Vec::new();
        let mut after = after.into_iter();
        out.extend(after.next().unwrap_or_default());
        for (i, (step, then)) in steps.into_iter().zip(after).enumerate() {
            if let Some(made) = became.remove(&i)
                && let Step::Let(bind, _) = step
            {
                out.push(Step::Let(bind, made));
            } else if moved.get(i) != Some(&true) {
                out.push(step);
            }
            out.extend(then);
        }
        out
    }
}

#[cfg(test)]
mod tests;
