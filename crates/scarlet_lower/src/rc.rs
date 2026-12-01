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
//! is in says which constructor that is, the reads and the end of it are
//! one [`CoreExpr::Open`]. A backend then need not count a reference for each
//! field that the cell is about to give up.

use std::collections::{BTreeMap, BTreeSet};

use super::spine::{End, Frame, peel};
use super::{
    Atom, Callee, Cases, CoreBind, CoreExpr, CoreFn, Counted, FuncIdx, JoinId, Lent, LocalId, Pass,
    PrimOp, ProbeOp, Takes, Use, VariantRef,
};
use crate::borrow::{Lending, Version};
use crate::program::InternalLinkError;
use crate::typed_ir::{RTy, ResolvedPool, Shape, Shapes};
use scarlet_ir::rty::Repr;
use scarlet_ir::tivec::TiVec;

/// State the counts of one lowered function. `locals` is the type of every local
/// `lower` made for it, `pool` says which of those types can be cells, `shapes`
/// which of their constructors are, and `reached` which joins are
/// [always reached](CoreExpr::always_reached).
pub(crate) fn count(
    pool: &ResolvedPool,
    shapes: &Shapes,
    locals: &TiVec<LocalId, RTy>,
    reached: &BTreeSet<JoinId>,
    f: CoreFn,
    calls: Calls<'_>,
) -> Result<CoreFn<Counted>, InternalLinkError> {
    let lent = calls.this.map(|this| calls.lending.locals(this));
    let lent = lent.unwrap_or_default();
    let mut cx = Counter {
        pool,
        shapes,
        locals,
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
    locals: &'p TiVec<LocalId, RTy>,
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

/// A read of a field of a cell whose constructor is known.
struct Read {
    bind: CoreBind,
    cell: LocalId,
    variant: VariantRef,
    field: u16,
}

impl Read {
    fn node(self) -> Node {
        Node::Frame(Frame::Let {
            bind: self.bind,
            rhs: Atom::prim(PrimOp::Field(self.field), vec![self.cell]),
        })
    }
}

/// What a line of a spine becomes.
enum Node {
    Frame(Frame),
    /// A [`CoreExpr::Open`].
    Open {
        cell: LocalId,
        variant: VariantRef,
        fields: Vec<(u16, CoreBind)>,
    },
}

impl Counter<'_> {
    fn repr(&self, id: LocalId) -> Result<Repr, InternalLinkError> {
        let ty = self.locals.get(id).copied();
        let ty = ty.ok_or(InternalLinkError::UntypedLocal(id))?;
        Ok(self.pool.repr(ty)?)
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
    fn expr(&mut self, mut e: CoreExpr) -> Result<(Body, Live), InternalLinkError> {
        let mut spine: Vec<Frame> = Vec::new();
        let end = loop {
            match peel(e) {
                Ok((frame, rest)) => {
                    spine.push(frame);
                    e = rest;
                }
                Err(end) => break end,
            }
        };
        let (mut out, mut live) = self.end(end)?;
        while let Some(frame) = spine.pop() {
            let run = match self.part_read(frame) {
                Ok(last) => self.opens(last, &mut spine, &live)?,
                Err(frame) => vec![Node::Frame(frame)],
            };
            for node in run.into_iter().rev() {
                out = self.node(node, out, &mut live)?;
            }
        }
        Ok((out, live))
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
            // A field that nothing reads goes with the cell.
            Node::Open {
                cell,
                variant,
                mut fields,
            } => {
                fields.retain(|(_, bind)| live.remove(&bind.id));
                self.read(live, cell);
                if fields.is_empty() {
                    return self.drops([cell], out);
                }
                CoreExpr::Open {
                    rc: (),
                    cell,
                    variant,
                    fields,
                    body: Box::new(out),
                }
            }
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

    /// The read of a field that `frame` is, when it is one of a cell whose
    /// constructor is known.
    fn part_read(&self, frame: Frame) -> Result<Read, Frame> {
        if let Frame::Let {
            bind,
            rhs:
                Atom::PrimOp {
                    op: PrimOp::Field(field),
                    ref args,
                },
        } = frame
            && let [cell] = args.as_slice()
            && let Some(variant) = self.known.get(cell)
        {
            return Ok(Read {
                bind,
                cell: *cell,
                variant: *variant,
                field,
            });
        }
        Err(frame)
    }

    /// The run of such reads that ends in `last` and that `spine` ends in, with one
    /// [`Node::Open`] for those of each cell that dies in it. What is live after
    /// it is in `live`. The reads of a cell come together where its first is, which
    /// nothing can tell, because reads are all there is in the run.
    fn opens(
        &self,
        last: Read,
        spine: &mut Vec<Frame>,
        live: &Live,
    ) -> Result<Vec<Node>, InternalLinkError> {
        let mut run = vec![last];
        while let Some(frame) = spine.pop() {
            match self.part_read(frame) {
                Ok(read) => run.push(read),
                Err(frame) => {
                    spine.push(frame);
                    break;
                }
            }
        }
        let mut nodes: Vec<Node> = Vec::with_capacity(run.len());
        // Where the node is that opens each cell that dies.
        let mut opened: BTreeMap<LocalId, usize> = BTreeMap::new();
        for read in run.into_iter().rev() {
            let Read {
                bind,
                cell,
                variant,
                field,
            } = read;
            if self.is_live(live, cell) {
                nodes.push(read.node());
                continue;
            }
            let at = *opened.entry(cell).or_insert(nodes.len());
            let Some(Node::Open { fields, .. }) = nodes.get_mut(at) else {
                nodes.push(Node::Open {
                    cell,
                    variant,
                    fields: vec![(field, bind)],
                });
                continue;
            };
            let place = fields.partition_point(|(f, _)| *f < field);
            match fields.get(place) {
                // A second read of a field is another name for it.
                Some((f, first)) if *f == field => {
                    let rhs = Atom::Local(first.id);
                    nodes.push(Node::Frame(Frame::Let { bind, rhs }));
                }
                Some(_) | None => fields.insert(place, (field, bind)),
            }
        }
        Ok(nodes)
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
