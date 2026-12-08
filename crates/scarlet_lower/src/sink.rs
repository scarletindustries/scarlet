//! Cells that only one way on from a branch reads.
//!
//! In `result::replace_err(r, Wrong(at))` the `Wrong` is made before it is known whether `r` is an
//! error, and where it is none it is only given up again. Here what makes such a cell is moved into the
//! one way on that reads it, with the constants that it alone reads.
//!
//! What the cell is made of is then held where the cell was. So a cell is moved only when at most one
//! value is held for it that nothing else holds, and no frame gets wider. And where the cell would have
//! been given up what it is made of is, so it is moved only when nobody can tell when that ends
//! ([`crate::quiet`]).

use std::collections::{BTreeMap, BTreeSet};

use super::spine::{End, Frame, peel};
use super::{Atom, CoreExpr, LocalId, PrimOp, nodes};
use crate::lower::Lowered;
use crate::program::{InternalLinkError, LinkError};
use crate::simplify::has_no_effect;
use crate::typed_ir::RTy;

/// The most lines in front of a branch that are looked at. A line that is moved is looked at again at each
/// branch that it comes to, so this is what bounds the pass: it takes time in proportion to the
/// function's length, however deep its branches are.
const MOST: usize = 64;

/// Move each cell of `f` that can be. `quiet` says whether nobody can tell when a value of a type ends.
pub(crate) fn sink(
    f: &mut Lowered,
    quiet: &mut dyn FnMut(RTy) -> Result<bool, LinkError>,
) -> Result<(), LinkError> {
    // Most functions have none.
    if !blocks(&f.core.body).any(|e| spine(e).is_some()) {
        return Ok(());
    }
    let mut reads = Reads::of(&f.core.body);
    let locals = &f.locals;
    let mut ends_quietly = |l: LocalId| {
        let ty = locals.get(l).copied();
        quiet(ty.ok_or(InternalLinkError::UntypedLocal(l))?)
    };
    let (mut work, mut at) = (vec![&mut f.core.body], 0usize);
    while let Some(e) = work.pop() {
        let moves = match spine(e) {
            Some(spine) => reads.moves(at, spine, &mut ends_quietly)?,
            None => BTreeMap::new(),
        };
        if !moves.is_empty() {
            *e = moved(std::mem::replace(e, CoreExpr::NoArm), &moves);
        }
        at = at.saturating_add(1);
        work.extend(after_mut(e).into_iter().rev());
    }
    Ok(())
}

/// The blocks of `e`: `e` itself, and each expression that comes after a block's lines. Each is in
/// front of those behind it, and nothing that [`moved`] does changes which there are.
fn blocks(e: &CoreExpr) -> impl Iterator<Item = &CoreExpr> {
    let mut work = vec![e];
    std::iter::from_fn(move || {
        let e = work.pop()?;
        work.extend(after(e).into_iter().rev());
        Some(e)
    })
}

/// The blocks straight behind the block `e`, in order.
fn after(e: &CoreExpr) -> Vec<&CoreExpr> {
    let mut end = e;
    while let CoreExpr::Let { body, .. } = end {
        end = body;
    }
    match end {
        CoreExpr::Let { body, .. }
        | CoreExpr::LetParts { body, .. }
        | CoreExpr::SetGlobal { body, .. } => vec![body],
        CoreExpr::Join { cont, body, .. } => vec![cont, body],
        CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
        CoreExpr::Switch { .. } | CoreExpr::If { .. } | CoreExpr::Probe { .. } => ways(end),
        CoreExpr::NoArm
        | CoreExpr::Ret(_)
        | CoreExpr::RetParts(_)
        | CoreExpr::TailCall { .. }
        | CoreExpr::Jump { .. } => Vec::new(),
    }
}

/// [`after`], to change.
fn after_mut(e: &mut CoreExpr) -> Vec<&mut CoreExpr> {
    let mut end = e;
    while let CoreExpr::Let { body, .. } = end {
        end = body;
    }
    match end {
        CoreExpr::Let { body, .. }
        | CoreExpr::LetParts { body, .. }
        | CoreExpr::SetGlobal { body, .. } => vec![body],
        CoreExpr::Join { cont, body, .. } => vec![cont, body],
        CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
        CoreExpr::Switch { cases, default, .. } => {
            let mut all = cases.arms_mut();
            all.extend(default.as_deref_mut());
            all
        }
        CoreExpr::If {
            then: a, els: b, ..
        }
        | CoreExpr::Probe {
            hit: a, miss: b, ..
        } => vec![a, b],
        CoreExpr::NoArm
        | CoreExpr::Ret(_)
        | CoreExpr::RetParts(_)
        | CoreExpr::TailCall { .. }
        | CoreExpr::Jump { .. } => Vec::new(),
    }
}

/// The lines of a block that end in a branch, when one of them may move.
struct Spine<'e> {
    /// Those that nothing is behind that has an effect, the last first, and no more than [`MOST`].
    lines: Vec<(LocalId, &'e Atom)>,
    /// What the branch asks of.
    asks: BTreeSet<LocalId>,
    branch: &'e CoreExpr,
}

fn spine(e: &CoreExpr) -> Option<Spine<'_>> {
    let (mut lines, mut cell, mut end) = (Vec::new(), false, e);
    while let CoreExpr::Let { bind, rhs, body } = end {
        if !has_no_effect(rhs) {
            cell = false;
            lines.clear();
        } else {
            cell |= makes_cell(rhs);
            lines.push((bind.id, rhs));
        }
        end = body;
    }
    if !cell || ways(end).len() < 2 {
        return None;
    }
    lines.reverse();
    lines.truncate(MOST);
    let mut asks = BTreeSet::new();
    nodes::reads(end, &mut |l| {
        asks.insert(l);
    });
    // Whether one makes a cell that neither those behind it read nor the branch.
    let mut behind = asks.clone();
    let may = lines.iter().any(|(l, rhs)| {
        let may = makes_cell(rhs) && !behind.contains(l);
        behind.extend(operands(rhs));
        may
    });
    may.then_some(Spine {
        lines,
        asks,
        branch: end,
    })
}

/// Where a function reads its locals.
struct Reads {
    /// The number of each block that reads a local, or that a cell has been moved to which does.
    of: BTreeMap<LocalId, BTreeSet<usize>>,
    /// The number of the first block that is not in this one, for each. They are numbered as [`blocks`]
    /// has them.
    ends: Vec<usize>,
}

impl Reads {
    fn of(e: &CoreExpr) -> Reads {
        let mut of: BTreeMap<LocalId, BTreeSet<usize>> = BTreeMap::new();
        let mut inside = Vec::new();
        let mut ends = Vec::new();
        for (at, block) in blocks(e).enumerate() {
            let mut end = block;
            loop {
                nodes::reads(end, &mut |l| {
                    of.entry(l).or_default().insert(at);
                });
                let CoreExpr::Let { body, .. } = end else {
                    break;
                };
                end = body;
            }
            // How many blocks straight behind each are still to come.
            inside.push((at, after(block).len()));
            ends.push(at);
            while let Some((of, 0)) = inside.last().copied() {
                inside.pop();
                if let Some(end) = ends.get_mut(of) {
                    *end = at.saturating_add(1);
                }
                if let Some((_, left)) = inside.last_mut() {
                    *left = left.saturating_sub(1);
                }
            }
        }
        Reads { of, ends }
    }

    fn end(&self, at: usize) -> usize {
        self.ends.get(at).copied().unwrap_or(at)
    }

    /// The first and the last of `blocks` that reads `l`.
    fn within(&self, l: LocalId, blocks: &std::ops::Range<usize>) -> Option<(usize, usize)> {
        let mut all = self.of.get(&l)?.range(blocks.clone());
        let first = *all.next()?;
        Some((first, all.next_back().copied().unwrap_or(first)))
    }

    /// The locals on `spine`, of block `at`, that go to a way on from its branch, each with which one that
    /// is.
    fn moves(
        &mut self,
        at: usize,
        spine: Spine<'_>,
        ends_quietly: &mut dyn FnMut(LocalId) -> Result<bool, LinkError>,
    ) -> Result<BTreeMap<LocalId, usize>, LinkError> {
        let Spine {
            lines,
            asks,
            branch,
        } = spine;
        let mut starts = Vec::new();
        let mut next = at.saturating_add(1);
        for _ in ways(branch) {
            starts.push(next);
            next = self.end(next);
        }
        let inside = at.saturating_add(1)..next;
        let words = lines.iter().filter(|(_, rhs)| is_word(rhs));
        let words: BTreeSet<LocalId> = words.map(|(l, _)| *l).collect();
        // What is read between a line and the branch, or by that.
        let mut behind = asks.clone();
        // What is read by a cell that is moved.
        let mut wanted = BTreeSet::new();
        let mut moves = BTreeMap::new();
        for (l, rhs) in lines {
            let of = operands(rhs);
            // What nothing else keeps until the branch.
            let held = |l: &&LocalId| {
                let anyway = asks.contains(l) || words.contains(l);
                !anyway && self.within(**l, &inside).is_none()
            };
            // Which way on is the only one to read it.
            let read = self.within(l, &inside).filter(|_| !behind.contains(&l));
            let way = read.and_then(|(first, last)| {
                let of = |block| starts.partition_point(|start| *start <= block);
                (of(first) == of(last)).then(|| of(first).saturating_sub(1))
            });
            let goes = match way {
                None => false,
                Some(_) if is_word(rhs) => wanted.contains(&l),
                Some(_) => {
                    makes_cell(rhs)
                        && of.iter().filter(held).count() <= 1
                        && all(&of, ends_quietly)?
                }
            };
            match way.filter(|_| goes) {
                Some(way) => {
                    moves.insert(l, way);
                    if let Some(start) = starts.get(way) {
                        for l in &of {
                            self.of.entry(*l).or_default().insert(*start);
                        }
                    }
                    wanted.extend(of);
                }
                None => behind.extend(of),
            }
        }
        Ok(moves)
    }
}

fn all(
    of: &BTreeSet<LocalId>,
    holds: &mut dyn FnMut(LocalId) -> Result<bool, LinkError>,
) -> Result<bool, LinkError> {
    for l in of {
        if !holds(*l)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn operands(rhs: &Atom) -> BTreeSet<LocalId> {
    let mut all = BTreeSet::new();
    rhs.for_each_operand(|l| {
        all.insert(l);
    });
    all
}

fn makes_cell(rhs: &Atom) -> bool {
    match rhs {
        Atom::Ctor { fields, .. } => !fields.is_empty(),
        Atom::PrimOp { op, .. } => *op == PrimOp::MakeTuple,
        Atom::Local(_)
        | Atom::Const(_)
        | Atom::Load(_)
        | Atom::Nil
        | Atom::Bool(_)
        | Atom::Update { .. }
        | Atom::Intrinsic { .. }
        | Atom::Closure { .. }
        | Atom::Call { .. } => false,
    }
}

/// Whether it makes a constant.
fn is_word(rhs: &Atom) -> bool {
    match rhs {
        Atom::Ctor { fields, .. } => fields.is_empty(),
        Atom::Const(_) | Atom::Nil | Atom::Bool(_) => true,
        Atom::Local(_)
        | Atom::Load(_)
        | Atom::Update { .. }
        | Atom::PrimOp { .. }
        | Atom::Intrinsic { .. }
        | Atom::Closure { .. }
        | Atom::Call { .. } => false,
    }
}

/// The ways on from the branch that `e` is.
fn ways(e: &CoreExpr) -> Vec<&CoreExpr> {
    match e {
        CoreExpr::If {
            then: a, els: b, ..
        }
        | CoreExpr::Probe {
            hit: a, miss: b, ..
        } => vec![a, b],
        CoreExpr::Switch { cases, default, .. } => {
            let mut ways = cases.arms();
            ways.extend(default.as_deref());
            ways
        }
        CoreExpr::Let { .. }
        | CoreExpr::LetParts { .. }
        | CoreExpr::SetGlobal { .. }
        | CoreExpr::Join { .. }
        | CoreExpr::NoArm
        | CoreExpr::Ret(_)
        | CoreExpr::RetParts(_)
        | CoreExpr::TailCall { .. }
        | CoreExpr::Jump { .. } => Vec::new(),
        CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
    }
}

/// `e` with each of `moves` where it goes.
fn moved(mut e: CoreExpr, moves: &BTreeMap<LocalId, usize>) -> CoreExpr {
    let (mut stay, mut go) = (Vec::new(), Vec::new());
    let mut end = loop {
        e = match peel(e) {
            Ok((frame, rest)) => {
                let way = match &frame {
                    Frame::Let { bind, .. } => moves.get(&bind.id),
                    Frame::LetParts { .. } | Frame::SetGlobal { .. } | Frame::Join { .. } => None,
                };
                match way {
                    Some(way) => go.push((*way, frame)),
                    None => stay.push(frame),
                }
                rest
            }
            Err(end) => break end,
        };
    };
    let mut ways: Vec<&mut CoreExpr> = match &mut end {
        End::If { then, els, .. } => vec![then, els],
        End::Probe { hit, miss, .. } => vec![hit, miss],
        End::Switch { cases, default, .. } => {
            let mut ways = cases.arms_mut();
            ways.extend(default.as_deref_mut());
            ways
        }
        End::Ret(_) | End::RetParts(_) | End::TailCall { .. } | End::Jump { .. } | End::NoArm => {
            Vec::new()
        }
    };
    for (way, frame) in go.into_iter().rev() {
        if let Some(way) = ways.get_mut(way) {
            let rest = std::mem::replace(*way, CoreExpr::NoArm);
            **way = frame.wrap(rest);
        }
    }
    Frame::wrap_all(stay, end.expr())
}

#[cfg(test)]
mod tests;
