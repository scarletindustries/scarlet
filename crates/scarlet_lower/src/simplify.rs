//! The simplifier, which takes out of one function what it need not do.
//!
//! A walk goes [`forward`] over the body with what is known at each point, and then
//! [`back`] over it with what is read after each point, at most [`WALKS`] times. The
//! walk forward puts a name in place of a copy of it, takes a part out of what a value
//! was made of, works nothing out twice, goes past a branch whose outcome is known and
//! passes the parts of a value to a join in place of the value. The walk back leaves
//! out what nothing reads and puts a join that one jump goes to where that jump is.
//! [`Rule`] lists all of it. What is put in the places of calls is [`copied`].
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
//! - A local is put in place of another only when its type says as much. What has
//!   another type is copied to a local of its own.
//!
//! It runs between `immediates` and `perceus`.

use std::collections::BTreeSet;

use scarlet_ir::core_ir::{Rule, Simplified};
use scarlet_ir::rty::Prim;
use scarlet_ir::tivec::{Idx, TiVec};

use super::{CoreBind, CoreExpr, JoinId, LocalId};
use crate::inline::{Has, Host};
use crate::lower::Lowered;
use crate::program::{Consts, InternalLinkError, LinkError, Table};
use crate::typed_ir::{RTy, ResolvedPool, Shapes};

mod back;
mod copied;
mod forward;
pub(crate) mod held;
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
pub(crate) const FULL: usize = 200;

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
    Done(Done),
    /// The function may hold more values than the VM has registers, or than it should with
    /// what is put in it. It should be lowered again, and have less put in it or be left as
    /// it is.
    Full,
}

/// What was done.
#[derive(Default)]
pub(crate) struct Done {
    pub rules: Simplified,
    pub has: Has,
}

/// Simplify `f`, and say what was done. With a `host`, that puts what it gives in the
/// places of calls.
pub(crate) fn simplify(
    around: Around<'_>,
    consts: &mut Consts,
    f: &mut Lowered,
    body: Body,
    host: Option<Host<'_>>,
) -> R<Outcome> {
    let full = host.as_ref().map_or(FULL, Host::most);
    let mut simplifier = Simplifier::new(around, consts, f, body, host)?;
    for _ in 0..WALKS {
        if !simplifier.walk()? {
            break;
        }
    }
    let Simplifier {
        cx: Cx { done, host, .. },
        body,
        mut boxes,
        ..
    } = simplifier;
    let deep = host.as_ref().and_then(Host::deep);
    let has = host.map(Host::has).unwrap_or_default();
    let as_it_was = has.holds.is_empty() && !has.clones;
    let full = if as_it_was { FULL } else { full };
    f.core.body = body.expr(&mut boxes);
    if let Some(first) = deep {
        give_up_ints(around.pool, f, first)?;
    }
    let many = f
        .locals
        .next_idx()
        .map_or(true, |next| next.index() >= full);
    Ok(if many && held::most(&f.core) > full {
        Outcome::Full
    } else {
        Outcome::Done(Done { rules: done, has })
    })
}

/// Note that an Int is given up where it dies, when that is in front of a call of `f` by
/// itself and it is `first` or a later local, which `f` had none of at first. Each frame of a
/// deep recursion would hold it else.
fn give_up_ints(pool: &ResolvedPool, f: &mut Lowered, first: LocalId) -> R<()> {
    for l in held::dead_at_turns(&f.core) {
        let ty = f.locals.get(l).copied();
        let ty = ty.ok_or(InternalLinkError::UntypedLocal(l))?;
        let prim = pool.prim_of(ty).map_err(InternalLinkError::from)?;
        if l >= first && prim == Some(Prim::Int) {
            f.dropped.insert(l);
        }
    }
    Ok(())
}

/// `f` as the first walk forward would have it, which starts with a walk back.
pub(crate) fn walked_back(
    around: Around<'_>,
    consts: &mut Consts,
    mut f: Lowered,
    body: Body,
) -> R<Lowered> {
    let simplifier = Simplifier::new(around, consts, &mut f, body, None)?;
    let Simplifier {
        body, mut boxes, ..
    } = simplifier;
    f.core.body = body.expr(&mut boxes);
    f.walked_back = true;
    Ok(f)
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
        host: Option<Host<'s>>,
    ) -> R<Simplifier<'s>> {
        let core = std::mem::replace(&mut f.core.body, CoreExpr::NoArm);
        let mut cx = Cx {
            around,
            consts,
            body,
            locals: &mut f.locals,
            joins: &mut f.joins,
            dropped: &mut f.dropped,
            ret: f.core.ret_ty,
            host,
            done: Simplified::default(),
            fired: false,
            more: false,
            left: false,
        };
        let mut apart = Apart::default();
        let body = Block::of(core, &mut apart)?;
        let Apart { jumps, boxes, .. } = apart;
        // Once is enough. A second walk would leave out what only the first one left unread,
        // and the walk forward is to see that.
        cx.left = std::mem::take(&mut f.walked_back);
        let (body, found) = match cx.left {
            true => back::look(&mut cx, body),
            false => back::walk(&mut cx, body, jumps),
        };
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
        let left = std::mem::take(&mut self.cx.left);
        (self.cx.fired, self.cx.more) = (false, false);
        let (body, found) = (self.body.take(), std::mem::take(&mut self.found));
        let (body, jumps) = forward::walk(&mut self.cx, body, found)?;
        self.body = body;
        if self.cx.fired || left {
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
    /// [`Lowered::dropped`].
    dropped: &'s mut BTreeSet<LocalId>,
    /// The type of what the function gives.
    ret: RTy,
    /// What may be put in the places of calls.
    host: Option<Host<'s>>,
    done: Simplified,
    /// Whether a rule was used in this walk that may have left something to take out.
    fired: bool,
    /// Whether one was used that may have left something for the next.
    more: bool,
    /// Whether there may be something to take out whatever this walk does. What the last
    /// left out may have been all that read something else, or all that jumped to a join.
    left: bool,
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
            | Rule::Bits
            | Rule::ByName
            | Rule::Clone => self.fired = true,
            Rule::KnownVariant
            | Rule::KnownBool
            | Rule::Flattened
            | Rule::Threaded
            | Rule::Merged
            | Rule::OneJump
            | Rule::Small
            | Rule::OneCall
            | Rule::Handed
            | Rule::Lambda
            | Rule::OnceLambda => (self.fired, self.more) = (true, true),
            Rule::Dead => (self.fired, self.more, self.left) = (true, true, true),
        }
    }

    fn ty(&self, l: LocalId) -> R<RTy> {
        let ty = self.locals.get(l).copied();
        Ok(ty.ok_or(InternalLinkError::UntypedLocal(l))?)
    }

    /// Note that `l` is given up where it dies, when it is a string.
    fn give_up(&mut self, l: LocalId) -> R<()> {
        let prim = self.around.pool.prim_of(self.ty(l)?);
        if prim.map_err(InternalLinkError::from)? == Some(Prim::String) {
            self.dropped.insert(l);
        }
        Ok(())
    }

    /// Note that `l` is in the place of `of` from here on, and is given up where that was.
    fn in_place_of(&mut self, l: LocalId, of: LocalId) -> R<()> {
        let prim = self.around.pool.prim_of(self.ty(of)?);
        let kept = prim.map_err(InternalLinkError::from)? == Some(Prim::String)
            && !self.dropped.contains(&of);
        if kept { Ok(()) } else { self.give_up(l) }
    }

    /// Whether `l` may be where a local of type `ty` is.
    fn stands_for(&self, l: LocalId, ty: RTy) -> R<bool> {
        let stands = self.around.pool.stands_for(self.ty(l)?, ty);
        Ok(stands.map_err(InternalLinkError::from)?)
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
