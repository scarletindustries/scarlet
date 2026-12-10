//! The pass that states every count. A raw body goes in, and out comes one that says of each
//! operand what becomes of the frame's reference to it, and where every other reference that
//! the frame holds is given up. It is the dropping half of Perceus (Lorenzen and Leijen,
//! ICFP'22, Fig. 5), and finding a value's last use is one walk back.
//!
//! The frame holds one reference to each value that may be a cell, from where it is bound.
//! Where an operand is the last to read its local, it is given. Otherwise it is lent to a
//! place that only looks at it, and copied for one that keeps it ([`Takes`]). What ends with
//! no operand gets a `Drop`: a value that nothing reads, and, where branches part, at the
//! head of each what only the others read (Fig. 5's rule for a match). A jump hands over its
//! arguments and what the continuation owns.
//!
//! What is lent to the frame ([`crate::borrow`]) it holds no reference to. That is looked at and
//! lent on, copied where it is kept, and never given or dropped. A part of it that nothing keeps is
//! lent with it. A call lends what is live behind it, when there is a version of the callee for it.
//!
//! A test that goes on in one of several ways only looks, and each way gives up what ends
//! there. What a probe keeps it takes on a hit, and a miss leaves it.
//!
//! Where a run of field reads is the last use of a constructor, and the case it
//! is in says which constructor that is, the reads and the end of it are one
//! [`CoreExpr::Open`]. A backend then need not count a reference for each field
//! that the cell is about to give up. So are they when its type has no other
//! constructor and nobody can tell when it ends.
//!
//! A read that is the last use of a constructor may stand behind a write that takes another
//! field of it, as it does in `S(..s, v: set(s.v, i, x), n: s.n + 1)`. The constructor would live
//! past the write, which then copies what it still holds. So such a read is moved up to one in
//! front of the write ([`Counter::gather`]), when nobody can tell that the constructor ends there.
//! It may also stand behind an update of the constructor, which could be written in place if it
//! were the last to read it. Such a read is moved to in front of the update.
//!
//! Where an update is the last use of a record, it may be cheaper to take the record apart in front
//! of it and to make a new one behind ([`Counter::made_again`]). It is when several fields are read
//! in front of the update too, and when what it replaces is itself taken apart there: the record
//! holds that no more then, so it is taken apart as what nothing else holds. What is read in front of a
//! branch may be such a part too, so a record may be taken apart in front of one ([`ahead`]).

mod ahead;

use std::collections::{BTreeMap, BTreeSet};

use super::spine::{End, Frame, peel};
use super::{
    Atom, Callee, Cases, CoreBind, CoreExpr, CoreFn, Counted, FuncIdx, JoinId, Lent, LocalId, Pass,
    PrimOp, ProbeOp, Takes, Use, VariantRef, Whole,
};
use crate::borrow::{Lending, Version};
use crate::nodes;
use crate::program::InternalLinkError;
use crate::tail_args::reads;
use crate::typed_ir::{RTy, ResolvedPool, Shape, Shapes};
use scarlet_ir::rty::Repr;
use scarlet_ir::tivec::TiVec;

/// The most reads of one cell that are moved together. Each is a register that is held in the place
/// of the cell's. A function that makes calls may have any number of frames, so there only one is moved
/// up to another read, and its frame is no wider for it. To in front of an update they all are, as
/// they are held over no call then.
const GATHERED: usize = 3;

/// Reads are moved in a function of at most so many locals. A frame has room for the registers
/// that they take there.
pub(crate) const LOCALS: usize = 200;

/// The most fields of a cell that a backend has a short way to take apart.
const SHORT: usize = 8;

/// About how many machine instructions a backend runs for each of these, to choose between a record
/// that is updated in place and one that is taken apart and made again.
mod price {
    /// Reading one field.
    pub(super) const READ: usize = 30;

    /// Taking a constructor of `fields` fields apart and making one.
    pub(super) fn made_again(fields: usize) -> usize {
        fields.saturating_mul(8).saturating_add(56)
    }

    /// Setting `sets` fields in place.
    pub(super) fn update(sets: usize) -> usize {
        match sets {
            0 | 1 => 40,
            2 => 70,
            3 => 100,
            _ => 130,
        }
    }

    /// Taking a cell apart that the record holds too, and giving it up where the record is updated.
    pub(super) const HELD: usize = 120;

    /// Taking a constructor of `fields` fields apart that something else holds too.
    pub(super) fn apart(fields: usize) -> usize {
        fields.saturating_mul(10).saturating_add(28)
    }

    /// Cutting the first elements off an array that the record holds too.
    pub(super) const CUT: usize = 300;

    /// Giving up a value.
    pub(super) const DROP: usize = 13;

    /// How much is to be gained. A price may be wrong by so much.
    pub(super) const LEAST: usize = 10;
}

/// What the types of a program say.
pub(crate) struct Types<'t> {
    /// Which can be cells.
    pub pool: &'t ResolvedPool,
    /// One that nothing is known of.
    pub any: RTy,
    /// Which of their constructors are.
    pub shapes: &'t Shapes,
    /// Whether nobody can tell when a value of one ends.
    pub quiet: &'t mut dyn FnMut(RTy) -> Result<bool, InternalLinkError>,
}

/// State the counts of one lowered function. `locals` is the type of every local
/// `lower` made for it, and `reached` which joins are
/// [always reached](CoreExpr::always_reached).
pub(crate) fn count(
    types: Types<'_>,
    locals: TiVec<LocalId, RTy>,
    reached: &BTreeSet<JoinId>,
    f: CoreFn,
    calls: Calls<'_>,
) -> Result<CoreFn<Counted>, InternalLinkError> {
    let lent = calls.this.map(|this| calls.lending.locals(this));
    let lent = lent.unwrap_or_default();
    let Types {
        pool,
        any,
        shapes,
        quiet,
    } = types;
    let mut cx = Counter {
        pool,
        any,
        shapes,
        quiet,
        gathered: match is_wide(&locals) {
            true => 0,
            false if calls_one(&f.body) => 1,
            false => GATHERED,
        },
        locals,
        part_of: BTreeMap::new(),
        notes_parts: notes_parts(&f.body),
        unread: BTreeSet::new(),
        reached,
        lent,
        calls,
        entered: BTreeMap::new(),
        around: Vec::new(),
        plain: BTreeSet::new(),
        known: BTreeMap::new(),
    };
    let CoreFn {
        params,
        body,
        ret_ty,
        results,
    } = f;
    let (body, live) = cx.expr(body)?;
    // The frame owns its parameters but for those that are lent to it. One of them that nothing
    // reads ends where it starts.
    let dead = params.iter().map(|p| p.id);
    let body = cx.drops(dead.filter(|id| !live.contains(id)), body)?;
    Ok(CoreFn {
        params,
        body,
        ret_ty,
        results,
    })
}

/// Where a call is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Place {
    Line,
    Tail,
}

/// What the calls in a body can be.
pub(crate) struct Calls<'l> {
    pub lending: &'l mut Lending,
    /// The function that the body is of. A toplevel is none.
    pub this: Option<Version>,
}

/// A body whose counts are stated.
type Body = CoreExpr<Counted>;

/// The locals live at a program point, without those in [`Counter::around`].
/// It's a `BTreeSet` so the order drops are inserted in, and so the golden
/// snapshots, never changes between runs.
type Live = BTreeSet<LocalId>;

struct Counter<'p> {
    pool: &'p ResolvedPool,
    shapes: &'p Shapes,
    any: RTy,
    quiet: &'p mut dyn FnMut(RTy) -> Result<bool, InternalLinkError>,
    locals: TiVec<LocalId, RTy>,
    /// The field that each local is which is one, and what it is of, in a function that updates
    /// anything or reads of a tuple.
    part_of: BTreeMap<LocalId, (u16, LocalId)>,
    notes_parts: bool,
    /// The locals that nothing reads and that a cell is taken apart into all the same. A backend
    /// has a shorter way for a cell when it wants all of its fields.
    unread: BTreeSet<LocalId>,
    /// The most reads of one cell that are moved together.
    gathered: usize,
    /// The joins that every way through their body comes to.
    reached: &'p BTreeSet<JoinId>,
    calls: Calls<'p>,
    /// The locals that the frame holds no reference to, because they are lent to it.
    lent: BTreeSet<LocalId>,
    /// What is live where the continuation of each join in scope starts, beside
    /// its parameters and what is in [`Self::around`].
    entered: BTreeMap<JoinId, Live>,
    /// What is live in the continuations of the joins in [`Self::reached`] whose
    /// bodies are being walked, the innermost last. All of it is live on every
    /// way through those bodies, so it is kept here once, and a long chain of
    /// joins does not copy what is live after it into each.
    around: Vec<Live>,
    /// The locals that are a constructor with no fields in the case being walked.
    plain: BTreeSet<LocalId>,
    /// The locals that are this constructor there, which has fields.
    known: BTreeMap<LocalId, VariantRef>,
}

/// What a case says of the value it is for.
#[derive(Clone, Copy)]
enum Says {
    /// It is a constructor with no fields.
    Plain,
    /// It is this one, which has fields.
    Is(VariantRef),
    Nothing,
}

/// A read of a field of a cell when it is known what that is.
#[derive(Clone, Copy)]
struct Read {
    bind: CoreBind,
    cell: LocalId,
    whole: Whole,
    /// Whether a case says that it is this constructor. Otherwise its type does.
    by_case: bool,
    field: u16,
}

impl Read {
    fn frame(self) -> Frame {
        let op = match self.whole {
            Whole::Ctor(_) => PrimOp::Field(self.field),
            Whole::Tuple(_) => PrimOp::TupleField(self.field),
        };
        Frame::Let {
            bind: self.bind,
            rhs: Atom::prim(op, vec![self.cell]),
        }
    }
}

impl Frame {
    /// The field that it reads, what that is of, and what it is then, when that is what it does.
    fn reads(&self) -> Option<(u16, LocalId, LocalId)> {
        match self {
            Frame::Let { bind, rhs } => {
                let (field, of) = read_of(rhs)?;
                Some((field, of, bind.id))
            }
            Frame::LetParts { .. } | Frame::SetGlobal { .. } | Frame::Join { .. } => None,
        }
    }

    /// The field of `cell` that it reads, when that is what it does.
    fn field_of(&self, cell: LocalId) -> Option<u16> {
        let (field, of, _) = self.reads()?;
        (of == cell).then_some(field)
    }

    /// Whether it updates `cell`, and reads it for nothing else.
    fn updates(&self, cell: LocalId) -> bool {
        let Frame::Let {
            rhs: Atom::Update { base, sets, .. },
            ..
        } = self
        else {
            return false;
        };
        *base == cell && sets.iter().all(|(_, l)| *l != cell)
    }

    /// Whether it calls a function and goes on behind that.
    fn calls(&self) -> bool {
        match self {
            Frame::Let { rhs, .. } => matches!(rhs, Atom::Call { .. }),
            Frame::LetParts { .. } => true,
            Frame::Join { body, .. } => calls_one(body),
            Frame::SetGlobal { .. } => false,
        }
    }
}

/// A part of a record that a run of lines reads fields of.
struct Part {
    /// The field of the record that it is.
    field: u16,
    /// One of the reads, and the fields that all of them are of.
    read: Read,
    reads: BTreeSet<u16>,
    /// Where the first of them is.
    first: usize,
}

/// What a line of a spine becomes.
enum Node {
    Frame(Frame),
    /// A [`CoreExpr::Open`].
    Open {
        cell: LocalId,
        whole: Whole,
        fields: Vec<(u16, CoreBind)>,
    },
}

impl Counter<'_> {
    fn ty(&self, id: LocalId) -> Result<RTy, InternalLinkError> {
        let ty = self.locals.get(id).copied();
        ty.ok_or(InternalLinkError::UntypedLocal(id))
    }

    fn repr(&self, id: LocalId) -> Result<Repr, InternalLinkError> {
        Ok(self.pool.repr(self.ty(id)?)?)
    }

    /// Whether the frame holds a reference to what `id` is.
    fn owns(&self, id: LocalId) -> Result<bool, InternalLinkError> {
        let counted = self.repr(id)? == Repr::Counted;
        Ok(counted && !self.plain.contains(&id) && !self.lent.contains(&id))
    }

    fn is_around(&self, id: LocalId) -> bool {
        self.around.iter().any(|live| live.contains(&id))
    }

    /// Whether `id` is live where `live` is, or lent, and so there whatever comes next.
    fn is_live(&self, live: &Live, id: LocalId) -> bool {
        live.contains(&id) || self.is_around(id) || self.lent.contains(&id)
    }

    /// Make `id` live.
    fn read(&self, live: &mut Live, id: LocalId) {
        if !self.is_around(id) {
            live.insert(id);
        }
    }

    /// `e` with its counts, and the locals from outside it that it reads, which are for
    /// what is around it to hold. The spine is walked in a loop, so a long straight-line
    /// body, or a long chain of joins, doesn't recurse on the Rust stack.
    fn expr(&mut self, e: CoreExpr) -> Result<(Body, Live), InternalLinkError> {
        let (mut spine, end) = self.peeled(e)?;
        self.note_parts(&spine);
        let (mut out, mut live) = self.end(end)?;
        while let Some(mut frame) = spine.pop() {
            self.made_again(&mut frame, &mut spine, &live)?;
            let run = match self.part_read_by(&frame)? {
                Some(last) => self.opens(last, &mut spine, &live)?,
                None => vec![Node::Frame(frame)],
            };
            for node in run.into_iter().rev() {
                out = self.node(node, out, &mut live)?;
            }
        }
        Ok((out, live))
    }

    /// `e` as a spine and what that ends in, with the records taken apart that are taken apart
    /// [ahead](Self::ahead) of it.
    fn peeled(&mut self, mut e: CoreExpr) -> Result<(Vec<Frame>, End), InternalLinkError> {
        let mut spine = Vec::new();
        let mut looked = false;
        loop {
            match peel(e) {
                Ok((frame, rest)) => {
                    spine.push(frame);
                    e = rest;
                }
                Err(end) if looked => return Ok((spine, end)),
                Err(end) => {
                    e = self.ahead(&mut spine, end.expr())?;
                    looked = true;
                }
            }
        }
    }

    fn note_parts(&mut self, spine: &[Frame]) {
        if !self.notes_parts {
            return;
        }
        let reads = spine.iter().filter_map(Frame::reads);
        self.part_of
            .extend(reads.map(|(field, of, is)| (is, (field, of))));
    }

    /// When `frame`, which is behind `spine` and has `live` live behind it, updates a record that
    /// ends there, and it is cheaper to take the record apart and to make a new one, have it make the
    /// new one. `spine` has a read of each field that is kept then. Those stand together with the
    /// reads of the record that it had, so they become one [`Node::Open`]. It is done when the
    /// record ends quietly, and over no call.
    fn made_again(
        &mut self,
        frame: &mut Frame,
        spine: &mut Vec<Frame>,
        live: &Live,
    ) -> Result<(), InternalLinkError> {
        let Frame::Let {
            bind,
            rhs:
                Atom::Update {
                    base,
                    variant,
                    sets,
                },
        } = &*frame
        else {
            return Ok(());
        };
        let (bind, record, variant) = (*bind, *base, *variant);
        let ends = frame.updates(record) && !self.is_live(live, record);
        if !ends || is_wide(&self.locals) {
            return Ok(());
        }
        let Some((_, all)) = self.record(record)?.filter(|(only, _)| *only == variant) else {
            return Ok(());
        };
        let set = |field: u16| sets.iter().find(|(i, _)| *i == field).map(|(_, l)| *l);
        // Where the reads go, and the local that each field is which is read there.
        let mut at = spine.len();
        let mut have: BTreeMap<u16, LocalId> = BTreeMap::new();
        let mut reads = 0usize;
        // The parts of the record that fields are read of, and what is named for anything else.
        let mut parts: BTreeMap<LocalId, Part> = BTreeMap::new();
        let mut named: Live = sets.iter().map(|(_, l)| *l).collect();
        for (i, frame) in spine.iter().enumerate().rev() {
            let Frame::Let { bind, rhs } = frame else {
                break;
            };
            if let Some(field) = frame.field_of(record) {
                have.insert(field, bind.id);
                reads = reads.saturating_add(1);
                at = i;
                continue;
            }
            if frame.calls() || self.lets_by(frame, record).is_none() {
                break;
            }
            let part = self.part_read(bind, rhs)?;
            let of = part.and_then(|read| self.part_of.get(&read.cell).copied());
            match (part, of) {
                (Some(read), Some((field, of))) if of == record && set(field).is_some() => {
                    let part = parts.entry(read.cell).or_insert_with(|| Part {
                        field,
                        read,
                        reads: BTreeSet::new(),
                        first: i,
                    });
                    part.reads.insert(read.field);
                    part.first = i;
                }
                _ => rhs.for_each_operand(|l| {
                    named.insert(l);
                }),
            }
        }
        // The fields that are set and hold what is taken apart in front, with their types.
        let mut held: BTreeMap<u16, RTy> = BTreeMap::new();
        for (cell, part) in parts {
            let ends = !named.contains(&cell) && !self.is_live(live, cell);
            let opened = part.read.by_case || self.pays(part.read.whole, part.reads.len());
            if ends && opened {
                held.insert(part.field, self.ty(cell)?);
                at = at.min(part.first);
            }
        }
        let old = price::update(sets.len())
            .saturating_add(reads.saturating_mul(price::READ))
            .saturating_add(held.len().saturating_mul(price::HELD));
        if price::made_again(all).saturating_add(price::LEAST) >= old {
            return Ok(());
        }
        let there = |field: u16| set(field).or_else(|| have.get(&field).copied());
        let each = (0..=u16::MAX).take(all);
        // A backend has no short way to make one that shares a part with what comes behind.
        let given: Vec<(LocalId, Takes)> = each
            .clone()
            .filter_map(|field| Some((there(field)?, Takes::Keeps)))
            .collect();
        let shares = |x: &Use| x.pass == Pass::Copy;
        if self.passes(&given, live)?.iter().any(shares) {
            return Ok(());
        }
        held.retain(|field, _| !have.contains_key(field));
        // The fields that are read for this, and the type of each.
        let more: BTreeMap<u16, RTy> = each
            .clone()
            .filter_map(|field| match there(field) {
                None => Some((field, self.any)),
                Some(_) => Some((field, *held.get(&field)?)),
            })
            .collect();
        if !self.pays(Whole::Ctor(variant), have.len().saturating_add(more.len())) {
            return Ok(());
        }
        let mut kept = Vec::with_capacity(more.len());
        let mut fields = Vec::with_capacity(all);
        for field in each {
            let mut part = there(field);
            if let Some(ty) = more.get(&field) {
                let Ok(id) = self.locals.push(*ty) else {
                    return Ok(());
                };
                if part.is_some() {
                    self.unread.insert(id);
                }
                part = part.or(Some(id));
                kept.push(Frame::Let {
                    bind: CoreBind::new(id, *ty),
                    rhs: Atom::prim(PrimOp::Field(field), vec![record]),
                });
            }
            fields.extend(part);
        }
        let behind = spine.split_off(at);
        let (reads, rest): (Vec<Frame>, Vec<Frame>) = behind
            .into_iter()
            .partition(|frame| frame.field_of(record).is_some());
        spine.extend(reads);
        spine.extend(kept);
        spine.extend(rest);
        let rhs = Atom::Ctor { variant, fields };
        *frame = Frame::Let { bind, rhs };
        Ok(())
    }

    /// The constructor that `l` is and how many fields it has, when its type has no other, a backend has a
    /// short way to take it apart and nobody can tell when it ends.
    fn record(&mut self, l: LocalId) -> Result<Option<(VariantRef, usize)>, InternalLinkError> {
        let ty = self.ty(l)?;
        let Some(variant) = self.shapes.only(self.pool, ty)? else {
            return Ok(None);
        };
        let shape = self.shapes.of(variant.type_id);
        let all = shape.and_then(|shape| shape.fields(variant.variant_idx));
        match all.filter(|all| *all <= SHORT) {
            Some(all) if (self.quiet)(ty)? => Ok(Some((variant, all))),
            Some(_) | None => Ok(None),
        }
    }

    /// `node`, in front of `out`, where `live` is live. Leaves in `live` what is
    /// live in front of it.
    fn node(&mut self, node: Node, out: Body, live: &mut Live) -> Result<Body, InternalLinkError> {
        Ok(match node {
            Node::Frame(Frame::Let { bind, rhs }) => {
                let dead = !live.remove(&bind.id);
                let out = self.drops(dead.then_some(bind.id), out)?;
                let rhs = self.atom(bind.id, rhs, live)?;
                CoreExpr::Let {
                    bind,
                    rhs,
                    body: Box::new(out),
                }
            }
            Node::Frame(Frame::LetParts {
                binds,
                callee,
                args,
            }) => {
                let mut dead = Vec::new();
                for b in &binds {
                    if !live.remove(&b.id) {
                        dead.push(b.id);
                    }
                }
                let out = self.drops(dead, out)?;
                let (callee, args) = self.call(callee, args, live, Place::Line)?;
                CoreExpr::LetParts {
                    binds,
                    callee,
                    args,
                    body: Box::new(out),
                }
            }
            // The slot has a reference of its own.
            Node::Frame(Frame::SetGlobal { slot, value }) => {
                let value = self.kept(value, live)?;
                CoreExpr::SetGlobal {
                    slot,
                    value,
                    body: Box::new(out),
                }
            }
            Node::Frame(Frame::Join { id, params, body }) => {
                let dead = params.iter().map(|p| p.id);
                let cont = self.drops(dead.filter(|p| !live.contains(p)), out)?;
                params.iter().for_each(|p| {
                    live.remove(&p.id);
                });
                let body = self.join_body(id, *body, live)?;
                CoreExpr::Join {
                    id,
                    params,
                    cont: Box::new(cont),
                    body: Box::new(body),
                }
            }
            Node::Open {
                cell,
                whole,
                fields,
            } => return self.open(cell, whole, fields, out, live),
        })
    }

    /// [`Self::node`] of a [`Node::Open`]. A field that nothing reads goes with the cell, but for
    /// those in [`Self::unread`].
    fn open(
        &self,
        cell: LocalId,
        whole: Whole,
        mut fields: Vec<(u16, CoreBind)>,
        out: Body,
        live: &mut Live,
    ) -> Result<Body, InternalLinkError> {
        let mut ended = Vec::new();
        fields.retain(|(_, bind)| {
            let read = live.remove(&bind.id);
            let unread = !read && self.unread.contains(&bind.id);
            ended.extend(unread.then_some(bind.id));
            read || unread
        });
        let out = self.drops(ended, out)?;
        self.read(live, cell);
        if fields.is_empty() {
            return self.drops([cell], out);
        }
        Ok(CoreExpr::Open {
            rc: (),
            cell,
            whole,
            fields,
            body: Box::new(out),
        })
    }

    /// `rhs`, which is what `bind` is, with `live` live behind it. Leaves in `live` what is live in
    /// front.
    fn atom(
        &mut self,
        bind: LocalId,
        rhs: Atom,
        live: &mut Live,
    ) -> Result<Atom<Counted>, InternalLinkError> {
        let mut uses = Vec::new();
        let rhs = match rhs {
            Atom::Call { callee, args } => {
                let (callee, args) = self.call(callee, args, live, Place::Line)?;
                return Ok(Atom::Call { callee, args });
            }
            rhs @ (Atom::Local(_)
            | Atom::Const(_)
            | Atom::Load(_)
            | Atom::Nil
            | Atom::Bool(_)
            | Atom::Ctor { .. }
            | Atom::Update { .. }
            | Atom::PrimOp { .. }
            | Atom::Intrinsic { .. }
            | Atom::Closure { .. }) => rhs,
        };
        rhs.for_each_use(|l, takes| uses.push((l, takes)));
        let mut passes = self.passes(&uses, live)?;
        uses.iter().for_each(|(l, _)| self.read(live, *l));
        if self.lent.contains(&bind) {
            passes.iter_mut().for_each(|x| *x = Use::part(x.local));
        }
        let mut marks = Marks::new(passes);
        let rhs = rhs.map(|l| marks.next(l));
        marks.done()?;
        Ok(rhs)
    }

    /// A call of `callee` with `args`, with `live` live behind it. Leaves in `live` what is live
    /// in front. An argument that is live behind it, or is lent to the frame, is lent to the
    /// callee when that has a version for it.
    fn call(
        &mut self,
        callee: Callee,
        args: Vec<LocalId>,
        live: &mut Live,
        place: Place,
    ) -> Result<(Callee<Counted>, Vec<Use>), InternalLinkError> {
        let this = self.calls.this;
        let to = match callee {
            Callee::Known(f) => Some(f),
            Callee::Self_ => this.map(|this| this.of),
            Callee::Local(_) => None,
        };
        let mut lent = Lent::NONE;
        let mut callee = callee;
        if let Some(to) = to {
            let can = self.can_lend(to, &args, live, place)?;
            let (at, version) = self.calls.lending.lend(to, can);
            lent = version.lent;
            // The running function is called as itself when that is what is called.
            callee = match callee {
                Callee::Self_ if this == Some(version) => Callee::Self_,
                Callee::Self_ | Callee::Known(_) | Callee::Local(_) => Callee::Known(at),
            };
        }
        let held = args.iter().enumerate().filter(|(i, _)| !lent.has(*i));
        let held = held.map(|(_, x)| *x);
        let uses = callee.local().into_iter().chain(held);
        let uses: Vec<(LocalId, Takes)> = uses.map(|l| (l, Takes::Keeps)).collect();
        let mut marks = Marks::new(self.passes(&uses, live)?);
        let callee: Callee<Counted> = callee.map(|l| marks.next(l));
        let args = args.into_iter().enumerate();
        let args = args.map(|(i, l)| match lent.has(i) {
            true => Use::lend(l),
            false => marks.next(l),
        });
        let args: Vec<Use> = args.collect();
        marks.done()?;
        let reads = callee.operand().into_iter().chain(args.iter().copied());
        reads.for_each(|x| self.read(live, x.local));
        Ok((callee, args))
    }

    /// Those of `args` that a call of `to` can lend it, with `live` live behind it.
    fn can_lend(
        &self,
        to: FuncIdx,
        args: &[LocalId],
        live: &Live,
        place: Place,
    ) -> Result<Lent, InternalLinkError> {
        let mut lent = Lent::NONE;
        if self.lent.is_empty() && !self.calls.lending.walks(to) {
            return Ok(lent);
        }
        let lendable = self.calls.lending.lendable(to);
        for (i, x) in args.iter().enumerate() {
            let held = match self.lent.contains(x) {
                // A tail call moves an argument, which it can do once.
                true => match place {
                    Place::Line => true,
                    Place::Tail => !args.iter().take(i).any(|before| before == x),
                },
                false => self.is_live(live, *x) && self.owns(*x)?,
            };
            if lendable.has(i) && held {
                lent = lent.with(i);
            }
        }
        Ok(lent)
    }

    /// What becomes of `l`, which what comes next keeps, with `live` live behind that. Leaves
    /// in `live` what is live in front.
    fn kept(&self, l: LocalId, live: &mut Live) -> Result<Use, InternalLinkError> {
        let passed = self.passes(&[(l, Takes::Keeps)], live)?;
        self.read(live, l);
        let passed = passed.first().copied();
        passed.ok_or(InternalLinkError::Unmarked(l))
    }

    /// What becomes of each of `uses`, with `live` live behind them all. Of those that are
    /// one local only the last is given. What has no cells has no reference to keep, so it is
    /// handed on wherever it is, and lent to what looks at it.
    fn passes(
        &self,
        uses: &[(LocalId, Takes)],
        live: &Live,
    ) -> Result<Vec<Use>, InternalLinkError> {
        let mut later = BTreeSet::new();
        let mut passes = Vec::with_capacity(uses.len());
        for (l, takes) in uses.iter().rev() {
            let last = later.insert(*l) && !self.is_live(live, *l);
            let pass = match (takes, last) {
                (Takes::Keeps, true) => Pass::Give,
                (Takes::Keeps, false) if self.repr(*l)? == Repr::Word => Pass::Give,
                (Takes::Keeps, false) => Pass::Copy,
                (Takes::Looks | Takes::Shares, true) if self.owns(*l)? => Pass::Give,
                (Takes::Looks | Takes::Shares, _) => Pass::Lend,
            };
            passes.push(Use::new(*l, pass));
        }
        passes.reverse();
        Ok(passes)
    }

    /// [`Self::part_read`] of `frame`.
    fn part_read_by(&mut self, frame: &Frame) -> Result<Option<Read>, InternalLinkError> {
        match frame {
            Frame::Let { bind, rhs } => self.part_read(bind, rhs),
            Frame::LetParts { .. } | Frame::SetGlobal { .. } | Frame::Join { .. } => Ok(None),
        }
    }

    /// The read of a field that `rhs` is, when `bind` is it and it is one of a tuple, or of a cell whose constructor is
    /// known. Its type says it only of a cell that ends quietly, because a run of reads ends its cells
    /// in another order than the reads by themselves would.
    fn part_read(
        &mut self,
        bind: &CoreBind,
        rhs: &Atom,
    ) -> Result<Option<Read>, InternalLinkError> {
        let Some((field, cell)) = read_of(rhs) else {
            return Ok(None);
        };
        let case = self.known.get(&cell).copied();
        let whole = match case {
            Some(variant) => Some(Whole::Ctor(variant)),
            None => {
                let ty = self.ty(cell)?;
                let is = match self.pool.tuple_len(ty)? {
                    Some(len) => Some(Whole::Tuple(len)),
                    None => self.shapes.only(self.pool, ty)?.map(Whole::Ctor),
                };
                match is {
                    Some(whole) if (self.quiet)(ty)? => Some(whole),
                    Some(_) | None => None,
                }
            }
        };
        Ok(whole.map(|whole| Read {
            bind: *bind,
            cell,
            whole,
            by_case: case.is_some(),
            field,
        }))
    }

    /// The run of such reads that ends in `last` and that `spine` ends in, with one
    /// [`Node::Open`] for those of each cell that dies in it and [pays](Self::pays). What is live
    /// after it is in `live`. The reads of a cell come together where its first is, which
    /// nothing can tell, because reads are all there is in the run. Those that go further up are
    /// put back there in `spine`.
    fn opens(
        &mut self,
        last: Read,
        spine: &mut Vec<Frame>,
        live: &Live,
    ) -> Result<Vec<Node>, InternalLinkError> {
        let mut run = vec![last];
        while let Some(frame) = spine.last()
            && let Some(read) = self.part_read_by(frame)?
        {
            run.push(read);
            spine.pop();
        }
        let mut read: BTreeMap<LocalId, BTreeSet<u16>> = BTreeMap::new();
        for Read { cell, field, .. } in &run {
            if !self.is_live(live, *cell) {
                read.entry(*cell).or_default().insert(*field);
            }
        }
        let cells: Vec<LocalId> = read.keys().copied().collect();
        for cell in cells {
            self.gather(cell, &mut run, spine, live)?;
        }
        // Each node comes with the nodes that give a field it opens another name. Those go straight
        // behind it, because the field may itself be opened further on, and is gone then.
        let mut nodes: Vec<(Node, Vec<Node>)> = Vec::with_capacity(run.len());
        // Where the node is that opens each cell that dies.
        let mut opened: BTreeMap<LocalId, usize> = BTreeMap::new();
        for line in run.into_iter().rev() {
            let Read {
                bind,
                cell,
                whole,
                field,
                ..
            } = line;
            let dies = read.get(&cell).map(BTreeSet::len);
            if !dies.is_some_and(|read| self.is_opened(&line, read, live)) {
                nodes.push((Node::Frame(line.frame()), Vec::new()));
                continue;
            }
            let at = *opened.entry(cell).or_insert(nodes.len());
            let Some((Node::Open { fields, .. }, names)) = nodes.get_mut(at) else {
                let fields = vec![(field, bind)];
                let open = Node::Open {
                    cell,
                    whole,
                    fields,
                };
                nodes.push((open, Vec::new()));
                continue;
            };
            let place = fields.partition_point(|(f, _)| *f < field);
            match fields.get(place) {
                // A second read of a field is another name for it.
                Some((f, first)) if *f == field => {
                    let rhs = Atom::Local(first.id);
                    names.push(Node::Frame(Frame::Let { bind, rhs }));
                }
                Some(_) | None => fields.insert(place, (field, bind)),
            }
        }
        let each = nodes.into_iter();
        Ok(each
            .flat_map(|(node, names)| std::iter::once(node).chain(names))
            .collect())
    }

    /// When the reads of `cell` in `run` are the last, move them, and those in `spine` behind which
    /// nothing else names it, to in front of an update of it, or else to behind the first of those
    /// that they can be moved to. The cell ends there then, and what they read is held for as long as
    /// the cell was. It is done when the cell ends quietly and there is something to gain, and over a
    /// join only when every way through its body comes to them.
    fn gather(
        &mut self,
        cell: LocalId,
        run: &mut Vec<Read>,
        spine: &mut Vec<Frame>,
        live: &Live,
    ) -> Result<(), InternalLinkError> {
        let last: Vec<Read> = run.iter().copied().filter(|r| r.cell == cell).collect();
        let updated = self.updated(cell, last.len(), spine);
        let reach = match updated {
            Some(at) => Some((at, Vec::new())),
            None => self.reach(cell, last.len(), spine),
        };
        let Some((at, bodies)) = reach else {
            return Ok(());
        };
        let ty = self.ty(cell)?;
        if !(self.quiet)(ty)? {
            return Ok(());
        }
        if updated.is_some()
            || self.opened(cell, &last, spine, at, live)?
            || self.written(cell, spine, at, &bodies)?
        {
            run.retain(|read| read.cell != cell);
            let (moved, rest): (Vec<Frame>, Vec<Frame>) = spine
                .drain(at..)
                .partition(|frame| frame.field_of(cell).is_some());
            spine.extend(moved);
            spine.extend(last.into_iter().rev().map(Read::frame));
            spine.extend(rest);
        }
        Ok(())
    }

    /// Where in `spine` the last `n` reads of `cell` can be moved to, with those that are between:
    /// to behind a read of it, as far up as there are few enough of them. With that what the bodies
    /// read that they go over.
    fn reach(&self, cell: LocalId, n: usize, spine: &[Frame]) -> Option<(usize, Vec<Live>)> {
        let mut bodies = Vec::new();
        let mut found = None;
        let mut moved = n;
        for (i, frame) in spine.iter().enumerate().rev() {
            if moved > self.gathered {
                break;
            }
            if frame.field_of(cell).is_some() {
                found = Some((i.saturating_add(1), bodies.len()));
                moved = moved.saturating_add(1);
                continue;
            }
            match self.lets_by(frame, cell) {
                Some(body) => bodies.extend(body),
                None => break,
            }
        }
        let (at, over) = found?;
        bodies.truncate(over);
        Some((at, bodies))
    }

    /// Where in `spine` the update of `cell` is that its last `n` reads can be moved to in front of,
    /// with those that are between. They are held from there to where they stood in the place of the
    /// cell. That is over no call, so no level of a recursion holds more for it.
    fn updated(&self, cell: LocalId, n: usize, spine: &[Frame]) -> Option<usize> {
        let most = match self.gathered {
            0 => 0,
            _ => GATHERED,
        };
        let mut moved = n;
        for (i, frame) in spine.iter().enumerate().rev() {
            if frame.updates(cell) {
                return (moved <= most).then_some(i);
            }
            if frame.field_of(cell).is_some() {
                moved = moved.saturating_add(1);
                continue;
            }
            if frame.calls() || self.lets_by(frame, cell).is_none() {
                break;
            }
        }
        None
    }

    /// Whether a read of `cell` can be moved to in front of `frame`, with what its body reads when
    /// that is a join.
    fn lets_by(&self, frame: &Frame, cell: LocalId) -> Option<Option<Live>> {
        let mut body = None;
        let names = match frame {
            Frame::Let { bind, rhs } => {
                let mut names = bind.id == cell;
                rhs.for_each_operand(|l| names |= l == cell);
                names
            }
            Frame::LetParts {
                binds,
                callee,
                args,
            } => {
                let bound = binds.iter().any(|b| b.id == cell);
                bound || args.contains(&cell) || callee.local() == Some(cell)
            }
            Frame::Join {
                id,
                params,
                body: of,
            } => {
                let of = body.insert(reads(of));
                let named = of.contains(&cell);
                named || !self.reached.contains(id) || params.iter().any(|p| p.id == cell)
            }
            Frame::SetGlobal { .. } => true,
        };
        (!names).then_some(body)
    }

    /// Whether `cell` is taken apart at `at` in `spine` when the reads `last` of it and those in
    /// `spine` behind that are moved there.
    fn opened(
        &mut self,
        cell: LocalId,
        last: &[Read],
        spine: &[Frame],
        at: usize,
        live: &Live,
    ) -> Result<bool, InternalLinkError> {
        let mut fields: BTreeSet<u16> = last.iter().map(|read| read.field).collect();
        let passed = spine.iter().skip(at);
        fields.extend(passed.filter_map(|frame| frame.field_of(cell)));
        for frame in spine.iter().take(at).rev() {
            let Some(read) = self.part_read_by(frame)? else {
                break;
            };
            if read.cell == cell {
                fields.insert(read.field);
            }
        }
        let opens = |read: &Read| self.is_opened(read, fields.len(), live);
        Ok(last.iter().any(opens))
    }

    /// Whether a line of `spine` from `at` on may write to a part of `cell`, which it can do in
    /// place when `cell` does not hold that any more. What the bodies there read is in `bodies`.
    fn written(
        &self,
        cell: LocalId,
        spine: &[Frame],
        at: usize,
        bodies: &[Live],
    ) -> Result<bool, InternalLinkError> {
        let mut parts = BTreeSet::from([cell]);
        for (i, frame) in spine.iter().enumerate() {
            // A call may write to what it is given, when nothing else holds that.
            if let Frame::LetParts { callee, args, .. } = frame {
                let given = callee.local().iter().chain(args).any(|l| parts.contains(l));
                if i >= at && given {
                    return Ok(true);
                }
            }
            let Frame::Let { bind, rhs } = frame else {
                continue;
            };
            if i >= at && may_write(rhs, &parts) {
                return Ok(true);
            }
            let of = match rhs {
                Atom::Local(of) => Some(*of),
                rhs => read_of(rhs).map(|(_, of)| of),
            };
            if of.is_some_and(|of| parts.contains(&of)) && self.writable(bind.ty)? {
                parts.insert(bind.id);
            }
        }
        Ok(bodies.iter().any(|body| !body.is_disjoint(&parts)))
    }

    /// Whether a value of type `ty` can be written to when nothing else holds it.
    fn writable(&self, ty: RTy) -> Result<bool, InternalLinkError> {
        let int = self.pool.con_id(ty)? == Some(self.pool.prims().int);
        Ok(!int && self.pool.repr(ty)? == Repr::Counted)
    }

    /// Whether the cell that `read` is of is taken apart for so many of its fields, which end it, with
    /// `live` live behind. A tuple that is a part of what is live there is not. That goes on holding it, so
    /// a backend can read the tuple and its parts and count none of them.
    fn is_opened(&self, read: &Read, fields: usize, live: &Live) -> bool {
        let held = || match read.whole {
            Whole::Ctor(_) => false,
            Whole::Tuple(_) => self.is_part_of_live(read.cell, live),
        };
        read.by_case || self.pays(read.whole, fields) && !held()
    }

    /// Whether `l` is a part of anything that is live where `live` is.
    fn is_part_of_live(&self, mut l: LocalId, live: &Live) -> bool {
        while let Some((_, of)) = self.part_of.get(&l) {
            if self.is_live(live, *of) {
                return true;
            }
            l = *of;
        }
        false
    }

    /// Whether a cell that is a `whole`, and that no case has looked at, is taken apart for so many
    /// of its fields. Where something else holds it that is dearer than a few reads. So it is done
    /// for half of them, and for more than [`SHORT`] of a cell that is longer than that. An array
    /// goes on holding the tuples that are in it, so a tuple is for more than half, and a long one
    /// is not.
    fn pays(&self, whole: Whole, read: usize) -> bool {
        match whole {
            Whole::Ctor(VariantRef {
                type_id,
                variant_idx,
            }) => {
                let shape = self.shapes.of(type_id);
                let all = shape.and_then(|shape| shape.fields(variant_idx));
                all.is_some_and(|all| {
                    read.saturating_mul(2) >= all && (all <= SHORT || read > SHORT)
                })
            }
            Whole::Tuple(len) => read.saturating_mul(2) > len && len <= SHORT,
        }
    }

    /// The body of the join `id`, whose continuation has `live` live where it
    /// starts. Leaves in `live` what is live where the body does.
    fn join_body(
        &mut self,
        id: JoinId,
        body: CoreExpr,
        live: &mut Live,
    ) -> Result<Body, InternalLinkError> {
        let entered = std::mem::take(live);
        let (body, in_body) = if self.reached.contains(&id) {
            self.entered.insert(id, Live::new());
            self.around.push(entered);
            let body = self.expr(body)?;
            let around = self.around.pop();
            *live = around.ok_or(InternalLinkError::NotAround(id))?;
            body
        } else {
            self.entered.insert(id, entered);
            self.expr(body)?
        };
        self.entered.remove(&id);
        live.extend(in_body);
        Ok(body)
    }

    /// [`Self::expr`], of what a spine ends in.
    fn end(&mut self, end: End) -> Result<(Body, Live), InternalLinkError> {
        match end {
            End::Ret(value) => {
                let mut live = Live::new();
                self.read(&mut live, value);
                Ok((CoreExpr::Ret(Use::give(value)), live))
            }
            End::RetParts(values) => {
                let mut live = Live::new();
                let values = self.passed(&values, &mut live)?;
                Ok((CoreExpr::RetParts(values), live))
            }
            End::TailCall { callee, args } => {
                let mut live = Live::new();
                let (callee, args) = self.call(callee, args, &mut live, Place::Tail)?;
                Ok((CoreExpr::TailCall { callee, args }, live))
            }
            // The jump hands over exactly what is live where the continuation
            // starts, and its arguments. Everything else ends before it,
            // so nothing is released both before a jump and after it, or on
            // neither side.
            End::Jump { to, args } => {
                let entered = self.entered.get(&to).cloned();
                let mut live = entered.ok_or(InternalLinkError::UnboundJoin(to))?;
                let args = self.passed(&args, &mut live)?;
                Ok((CoreExpr::Jump { to, args }, live))
            }
            End::If { cond, then, els } => self.branch(cond, *then, *els),
            End::Probe {
                op,
                args,
                binds,
                hit,
                miss,
            } => self.probe(op, args, binds, *hit, *miss),
            End::Switch {
                scrut,
                cases,
                default,
            } => self.switch(scrut, cases, default),
            End::NoArm => Ok((CoreExpr::NoArm, Live::new())),
        }
    }

    /// What becomes of each of `args`, which what comes next keeps, with `live` live behind that.
    /// Leaves in `live` what is live in front.
    fn passed(&self, args: &[LocalId], live: &mut Live) -> Result<Vec<Use>, InternalLinkError> {
        let uses = args.iter().map(|l| (*l, Takes::Keeps));
        let uses: Vec<(LocalId, Takes)> = uses.collect();
        let passed = self.passes(&uses, live)?;
        uses.iter().for_each(|(l, _)| self.read(live, *l));
        Ok(passed)
    }

    fn branch(
        &mut self,
        cond: LocalId,
        then: CoreExpr,
        els: CoreExpr,
    ) -> Result<(Body, Live), InternalLinkError> {
        let (then, live_t) = self.expr(then)?;
        let (els, live_e) = self.expr(els)?;
        let mut live = live_t.clone();
        live.extend(&live_e);
        self.read(&mut live, cond);
        // Both branches must release the same set, so the branch that does not
        // need a local drops it at entry.
        let then = Box::new(self.drops(without(&live, &live_t), then)?);
        let els = Box::new(self.drops(without(&live, &live_e), els)?);
        let cond = Use::lend(cond);
        Ok((CoreExpr::If { cond, then, els }, live))
    }

    /// Each way owns all of `args` that are not given on a hit, and one that does not read
    /// them again drops them at its head. What a hit finds and nothing reads is put nowhere, and
    /// a write that nothing reads only asks whether the array has the index, so what it would
    /// have written ends at its last read in front.
    fn probe(
        &mut self,
        mut op: ProbeOp,
        mut args: Vec<LocalId>,
        mut binds: Vec<Option<CoreBind>>,
        hit: CoreExpr,
        miss: CoreExpr,
    ) -> Result<(Body, Live), InternalLinkError> {
        let (hit, mut live_h) = self.expr(hit)?;
        for bind in &mut binds {
            *bind = bind.filter(|b| live_h.remove(&b.id));
        }
        if op == ProbeOp::ArraySet && binds.iter().all(Option::is_none) {
            op = ProbeOp::ArrayGet;
            args.truncate(2);
        }
        let (miss, live_m) = self.expr(miss)?;
        let mut live = live_h.clone();
        live.extend(&live_m);
        args.iter().for_each(|x| self.read(&mut live, *x));
        let uses = args.iter().enumerate().map(|(i, l)| (*l, op.takes(i)));
        let uses: Vec<(LocalId, Takes)> = uses.collect();
        let mut args = self.passes(&uses, &live_h)?;
        let mut held = live_h;
        for (x, (_, takes)) in args.iter_mut().zip(&uses) {
            match takes {
                Takes::Looks | Takes::Shares => x.pass = Pass::Lend,
                Takes::Keeps if x.pass == Pass::Give => {
                    held.insert(x.local);
                }
                Takes::Keeps => {}
            }
        }
        let hit = Box::new(self.drops(without(&live, &held), hit)?);
        let miss = Box::new(self.drops(without(&live, &live_m), miss)?);
        let probe = CoreExpr::Probe {
            op,
            args,
            binds,
            hit,
            miss,
        };
        Ok((probe, live))
    }

    fn switch(
        &mut self,
        scrut: LocalId,
        cases: Cases,
        default: Option<Box<CoreExpr>>,
    ) -> Result<(Body, Live), InternalLinkError> {
        struct Case {
            says: Says,
            body: Body,
            live: Live,
        }
        // The switch reads `scrut`, and then each case owns it. One that does not
        // read it again drops it at its head.
        let says = self.says(&cases);
        let mut says_of = says.iter().copied();
        let mut live_union = Live::new();
        let mut walk = |cx: &mut Self, body: CoreExpr| {
            let says = says_of.next().unwrap_or(Says::Nothing);
            let (body, live) = cx.in_case(scrut, says, |cx| cx.expr(body))?;
            live_union.extend(live.iter().copied());
            Ok::<Case, InternalLinkError>(Case { says, body, live })
        };
        let cases = cases.try_map(|body| walk(self, body))?;
        let default = default.map(|body| walk(self, *body)).transpose()?;
        let scrut_dies = !self.is_live(&live_union, scrut);
        let finish = |cx: &mut Self, case: Case| {
            let Case { says, body, live } = case;
            let drops = without(&live_union, &live).chain(scrut_dies.then_some(scrut));
            cx.in_case(scrut, says, |cx| cx.drops(drops, body))
        };
        let cases = cases.try_map(|case| finish(self, case))?;
        let default = default.map(|case| finish(self, case)).transpose()?;
        let mut live = live_union;
        self.read(&mut live, scrut);
        let switch = CoreExpr::Switch {
            scrut: Use::lend(scrut),
            cases,
            default: default.map(Box::new),
        };
        Ok((switch, live))
    }

    /// What each case says of the value it is for, and last what there being no
    /// case for it says.
    fn says(&self, cases: &Cases) -> Vec<Says> {
        let (Cases::Variant { ty, arms }, Some(shape)) = (cases, self.shape(cases)) else {
            let nothing = |_| Says::Nothing;
            return (0..=cases.arms().len()).map(nothing).collect();
        };
        let mut left = shape.with_fields();
        let mut all = Vec::with_capacity(arms.len().saturating_add(1));
        for (variants, _) in arms {
            let has_fields = |v: &&u16| shape.fields(**v).is_none_or(|n| n > 0);
            let fielded = variants.iter().filter(has_fields).count();
            left = left.saturating_sub(fielded);
            all.push(match variants.as_slice() {
                [v] if fielded == 1 => Says::Is(VariantRef {
                    type_id: *ty,
                    variant_idx: *v,
                }),
                _ if fielded == 0 => Says::Plain,
                _ => Says::Nothing,
            });
        }
        all.push(if left == 0 {
            Says::Plain
        } else {
            Says::Nothing
        });
        all
    }

    /// The shape of the type that `cases` are of, when they are of constructors.
    fn shape(&self, cases: &Cases) -> Option<&Shape> {
        match cases {
            Cases::Variant { ty, .. } => self.shapes.of(*ty),
            Cases::Int(_) | Cases::Float(_) | Cases::Text(_) => None,
        }
    }

    /// Run `f` in a case for a value that is `scrut`, of which the case says `says`.
    fn in_case<T>(&mut self, scrut: LocalId, says: Says, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = (self.plain.contains(&scrut), self.known.get(&scrut).copied());
        match says {
            Says::Plain => self.say(scrut, true, None),
            Says::Is(variant) => self.say(scrut, false, Some(variant)),
            Says::Nothing => {}
        }
        let out = f(self);
        let (plain, known) = outer;
        self.say(scrut, plain, known);
        out
    }

    /// Note whether `l` is a constructor with no fields, and which with fields.
    fn say(&mut self, l: LocalId, plain: bool, known: Option<VariantRef>) {
        match plain {
            true => self.plain.insert(l),
            false => self.plain.remove(&l),
        };
        match known {
            Some(variant) => self.known.insert(l, variant),
            None => self.known.remove(&l),
        };
    }

    /// A `Drop` in front of `body` of those of `dead` that the frame holds a reference to,
    /// in order. What stops the run gives up nothing.
    fn drops(
        &self,
        dead: impl IntoIterator<Item = LocalId>,
        body: Body,
    ) -> Result<Body, InternalLinkError> {
        let mut locals = Vec::new();
        for l in dead {
            if self.owns(l)? {
                locals.push(l);
            }
        }
        if locals.is_empty() || matches!(body, CoreExpr::NoArm) {
            return Ok(body);
        }
        let body = match into_drop(body) {
            Ok((more, body)) => {
                locals.extend(more);
                body
            }
            Err(body) => Box::new(body),
        };
        let rc = ();
        Ok(CoreExpr::Drop { rc, locals, body })
    }
}

/// The field that `rhs` reads and the cell it is of, when that is what it does.
fn read_of(rhs: &Atom) -> Option<(u16, LocalId)> {
    match rhs {
        Atom::PrimOp {
            op: PrimOp::Field(field) | PrimOp::TupleField(field),
            args,
        } => match args.as_slice() {
            [cell] => Some((*field, *cell)),
            _ => None,
        },
        Atom::PrimOp { .. }
        | Atom::Local(_)
        | Atom::Const(_)
        | Atom::Load(_)
        | Atom::Nil
        | Atom::Bool(_)
        | Atom::Ctor { .. }
        | Atom::Update { .. }
        | Atom::Intrinsic { .. }
        | Atom::Closure { .. }
        | Atom::Call { .. } => None,
    }
}

/// Whether a function has more than [`LOCALS`] of them.
pub(crate) fn is_wide(locals: &TiVec<LocalId, RTy>) -> bool {
    locals.into_iter().nth(LOCALS).is_some()
}

/// Whether `e` calls a function and goes on behind that.
pub(crate) fn calls_one(e: &CoreExpr) -> bool {
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        match e {
            CoreExpr::Let {
                rhs: Atom::Call { .. },
                ..
            }
            | CoreExpr::LetParts { .. } => return true,
            CoreExpr::Let { body, .. } | CoreExpr::SetGlobal { body, .. } => work.push(body),
            CoreExpr::Join { cont, body, .. } => work.extend([&**cont, &**body]),
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
            CoreExpr::Switch { cases, default, .. } => {
                work.extend(cases.arms());
                work.extend(default.as_deref());
            }
            CoreExpr::If {
                then: a, els: b, ..
            }
            | CoreExpr::Probe {
                hit: a, miss: b, ..
            } => work.extend([&**a, &**b]),
            CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. }
            | CoreExpr::NoArm => {}
        }
    }
    false
}

/// Whether `e` updates anything or reads of a tuple.
fn notes_parts(e: &CoreExpr) -> bool {
    let mut notes = false;
    nodes::each_ref(e, &mut |e| {
        notes |= matches!(
            e,
            CoreExpr::Let {
                rhs: Atom::Update { .. }
                    | Atom::PrimOp {
                        op: PrimOp::TupleField(_),
                        ..
                    },
                ..
            }
        );
    });
    notes
}

/// Whether `rhs` may write to one of `parts`. What only stores one does not.
fn may_write(rhs: &Atom, parts: &BTreeSet<LocalId>) -> bool {
    let stores = match rhs {
        Atom::PrimOp { op, .. } => matches!(op, PrimOp::MakeTuple | PrimOp::MakeArray),
        Atom::Ctor { .. } | Atom::Closure { .. } | Atom::Local(_) => true,
        Atom::Update { .. }
        | Atom::Intrinsic { .. }
        | Atom::Call { .. }
        | Atom::Const(_)
        | Atom::Load(_)
        | Atom::Nil
        | Atom::Bool(_) => false,
    };
    let mut keeps = false;
    rhs.for_each_use(|l, takes| keeps |= takes == Takes::Keeps && parts.contains(&l));
    keeps && !stores
}

/// What `e` drops and what is behind that, when it is a drop.
fn into_drop(e: Body) -> Result<(Vec<LocalId>, Box<Body>), Body> {
    if let CoreExpr::Drop { locals, body, .. } = e {
        Ok((locals, body))
    } else {
        Err(e)
    }
}

/// What becomes of the operands of one thing, in order.
struct Marks {
    left: std::vec::IntoIter<Use>,
    /// One that there was none for.
    missed: Option<LocalId>,
}

impl Marks {
    fn new(all: Vec<Use>) -> Marks {
        Marks {
            left: all.into_iter(),
            missed: None,
        }
    }

    /// The next, which is of `l`.
    fn next(&mut self, l: LocalId) -> Use {
        let next = self.left.next().filter(|x| x.local == l);
        next.unwrap_or_else(|| {
            self.missed = Some(l);
            Use::lend(l)
        })
    }

    /// Whether there was one for each operand.
    fn done(self) -> Result<(), InternalLinkError> {
        match self.missed {
            Some(l) => Err(InternalLinkError::Unmarked(l)),
            None => Ok(()),
        }
    }
}

/// What is in `a` and not in `b`, in order.
fn without<'l>(a: &'l Live, b: &'l Live) -> impl Iterator<Item = LocalId> {
    a.iter().copied().filter(|x| !b.contains(x))
}

#[cfg(test)]
mod tests;
