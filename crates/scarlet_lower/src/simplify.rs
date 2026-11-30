//! The simplifier, which takes out of one function what it need not do.
//!
//! A walk goes [`forward`] over the body with what is known at each point, and then
//! [`back`] over it with what is read after each point, at most [`WALKS`] times. The
//! walk forward puts a name in place of a copy of it, takes a part out of what a value
//! was made of, works nothing out twice, goes past a branch whose outcome is known and
//! passes the parts of a value to a join in place of the value. The walk back leaves
//! out what nothing reads and puts a join that one jump goes to where that jump is.
//! [`Rule`] lists all of it.
//!
//! A rule may not change what a program does, and that is more than its answers:
//!
//! - Only what has no effect is left out or not done again. No call is.
//! - A cell is never made in place of another: two cells are not one, because a value
//!   that nothing else holds is changed in place. An Int operation may make a cell.
//! - A value is held for longer only in a local, and only up to where something that
//!   holds it was read before. So it dies no later, and what would have been changed in
//!   place still is.
//! - A value that takes its parts' place, or an update that takes another's, is made
//!   where nothing in between can tell.
//! - A local is put in place of another only when their types are the same. What has
//!   another type is copied to a local of its own.
//!
//! It runs between `immediates` and `perceus`.

use scarlet_ir::core_ir::{Rule, Simplified};
use scarlet_ir::tivec::{Idx, TiVec};

use super::{CoreBind, CoreExpr, JoinId, LocalId};
use crate::lower::Lowered;
use crate::program::{Consts, InternalLinkError, LinkError, Table};
use crate::typed_ir::{RTy, ResolvedPool, Shapes};

mod back;
mod forward;
mod held;
mod known;
mod tree;

use tree::{Apart, Block, Boxes};

type R<T> = Result<T, LinkError>;

/// How many times a function is walked at most.
const WALKS: usize = 5;

/// How deep branches and the bodies of joins may come to be nested, where they were not
/// before. Every pass goes that deep on its own stack.
const DEEP: u32 = 64;

/// A function that holds more values at once than this is left as it was. The VM has
/// registers for 250 and a few, and shares them out a little less well than it could.
const FULL: usize = 200;

/// What every function is simplified with.
#[derive(Clone, Copy)]
pub(crate) struct Around<'a> {
    pub pool: &'a ResolvedPool,
    pub shapes: &'a Shapes,
}

/// Whether a function may set globals.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Body {
    Function,
    Toplevel,
}

/// What came of it.
pub(crate) enum Outcome {
    Done(Simplified),
    /// The function may hold more values than the VM has registers. It should be
    /// lowered again and left as it is.
    Full,
}

/// Simplify `f`, and say what was done.
pub(crate) fn simplify(
    around: Around<'_>,
    consts: &mut Consts,
    f: &mut Lowered,
    body: Body,
) -> R<Outcome> {
    let mut simplifier = Simplifier::new(around, consts, f, body)?;
    for _ in 0..WALKS {
        if !simplifier.walk()? {
            break;
        }
    }
    let Simplifier {
        cx: Cx { done, .. },
        body,
        mut boxes,
        ..
    } = simplifier;
    f.core.body = body.expr(&mut boxes);
    let many = f
        .locals
        .next_idx()
        .map_or(true, |next| next.index() >= FULL);
    Ok(if many && held::most(&f.core) > FULL {
        Outcome::Full
    } else {
        Outcome::Done(done)
    })
}

/// A function between two walks.
struct Simplifier<'s> {
    cx: Cx<'s>,
    body: Block,
    found: back::Found,
    boxes: Boxes,
}

impl<'s> Simplifier<'s> {
    fn new(
        around: Around<'s>,
        consts: &'s mut Consts,
        f: &'s mut Lowered,
        body: Body,
    ) -> R<Simplifier<'s>> {
        let core = std::mem::replace(&mut f.core.body, CoreExpr::NoArm);
        let mut cx = Cx {
            around,
            consts,
            body,
            locals: &mut f.locals,
            joins: &mut f.joins,
            done: Simplified::default(),
            fired: false,
            more: false,
        };
        let mut apart = Apart::default();
        let body = Block::of(core, &mut apart)?;
        let Apart { jumps, boxes, .. } = apart;
        let (body, found) = back::walk(&mut cx, body, jumps);
        Ok(Simplifier {
            cx,
            body,
            found,
            boxes,
        })
    }

    /// One walk forward, and one back when there was anything to do. Says whether there
    /// may be more.
    fn walk(&mut self) -> R<bool> {
        (self.cx.fired, self.cx.more) = (false, false);
        let (body, found) = (self.body.take(), std::mem::take(&mut self.found));
        let (body, jumps) = forward::walk(&mut self.cx, body, found)?;
        self.body = body;
        if self.cx.fired {
            (self.body, self.found) = back::walk(&mut self.cx, self.body.take(), jumps);
        }
        Ok(self.cx.more)
    }
}

/// What both walks work with.
struct Cx<'s> {
    around: Around<'s>,
    consts: &'s mut Consts,
    body: Body,
    /// The type of every local.
    locals: &'s mut TiVec<LocalId, RTy>,
    /// How many joins have been made.
    joins: &'s mut u32,
    done: Simplified,
    /// Whether a rule was used in this walk that may have left something to take out.
    fired: bool,
    /// Whether one was used that may have left something for the next.
    more: bool,
}

impl Cx<'_> {
    fn count(&mut self, rule: Rule) {
        self.done.count(rule);
        match rule {
            Rule::Copy => {}
            Rule::KnownPart
            | Rule::Common
            | Rule::Negated
            | Rule::Folded
            | Rule::Moved
            | Rule::Rebuilt
            | Rule::Flipped
            | Rule::Bits => self.fired = true,
            Rule::KnownVariant
            | Rule::KnownBool
            | Rule::Flattened
            | Rule::Threaded
            | Rule::Dead
            | Rule::Merged
            | Rule::OneJump => (self.fired, self.more) = (true, true),
        }
    }

    fn ty(&self, l: LocalId) -> R<RTy> {
        let ty = self.locals.get(l).copied();
        Ok(ty.ok_or(InternalLinkError::UntypedLocal(l))?)
    }

    fn fresh(&mut self, ty: RTy) -> R<CoreBind> {
        let id = self.locals.push(ty);
        let id = id.map_err(|_| LinkError::TooMany(Table::Locals))?;
        Ok(CoreBind::new(id, ty))
    }

    fn fresh_join(&mut self) -> R<JoinId> {
        let id = JoinId(*self.joins);
        let next = self.joins.checked_add(1);
        *self.joins = next.ok_or(LinkError::TooMany(Table::Joins))?;
        Ok(id)
    }
}

/// Something for each of a function's locals or joins, by its number. One that has
/// none has the default.
#[derive(Clone)]
struct Each<T>(Vec<T>);

impl<T: Clone + Default> Each<T> {
    fn new() -> Self {
        Each(Vec::new())
    }

    fn get(&self, i: impl Idx) -> Option<&T> {
        self.0.get(i.index())
    }

    fn slot(&mut self, i: impl Idx) -> Option<&mut T> {
        let i = i.index();
        if i >= self.0.len() {
            self.0.resize(i.saturating_add(1), T::default());
        }
        self.0.get_mut(i)
    }

    /// Put `v` there, and give what was.
    fn set(&mut self, i: impl Idx, v: T) -> T {
        match self.slot(i) {
            Some(slot) => std::mem::replace(slot, v),
            None => v,
        }
    }
}

impl Each<u32> {
    fn n(&self, i: impl Idx) -> u32 {
        self.get(i).copied().unwrap_or(0)
    }

    fn gain(&mut self, i: impl Idx, n: u32) {
        if let Some(slot) = self.slot(i) {
            *slot = slot.saturating_add(n);
        }
    }
}

impl<T: Clone + Default> Default for Each<T> {
    fn default() -> Self {
        Each::new()
    }
}

#[cfg(test)]
mod tests;
