//! The walk forward. It knows what each local was made as and what the branches it is
//! in say, and puts in a local's place what is known of it.
//!
//! A join is gone through after its body. Where a jump in the body passes something
//! that is known, and the join starts by taking that apart, the jump goes to a join of
//! its own, which takes the parts ([`Way`]). What the first join did with the value is
//! there only once, and the first join is left for the jumps that pass what is not
//! known.

use std::collections::BTreeMap;
use std::convert::Infallible;

use scarlet_ir::TypeId;
use scarlet_ir::core_ir::Rule;

use super::back::{Found, Uses, first_branch};
use super::known::{At, Key, Kind, Known, Made, Said};
use super::tree::{Block, End, Line};
use super::{Body, Cx, DEEP, Each, R};
use crate::program::InternalLinkError;
use crate::typed_ir::RTy;
use crate::{Atom, Cases, Const, ConstId, CoreBind, JoinId, Load, LocalId, PrimOp, VariantRef};

/// The most joins that the jumps to one are sent to.
const WAYS: usize = 4;

/// The most parts of a value that a jump passes.
pub(super) const PARTS: usize = 16;

/// The most fields that updates which become one may set.
const SETS: usize = 16;

/// The most bits that constants in a binary become one constant of.
const BITS: u64 = 1 << 12;

/// Walk over `body`, and give how many jumps each join has then.
pub(super) fn walk(cx: &mut Cx<'_>, body: Block, found: Found) -> R<(Block, Each<u32>)> {
    let Found {
        uses,
        heights,
        local,
        branched_to,
    } = found;
    let known = Known::new(cx.around);
    let mut walk = Forward {
        cx,
        known,
        uses,
        heights,
        local,
        branched_to,
        open: BTreeMap::new(),
        jumps: Each::new(),
        stretch: 0,
        branch: 0,
        branches: 0,
    };
    let body = walk.block(body, 0)?;
    Ok((body, walk.jumps))
}

struct Forward<'f, 's> {
    cx: &'f mut Cx<'s>,
    known: Known<'s>,
    /// How each local is used, or a bit more than that.
    uses: Uses,
    /// How deep the body of each join nests.
    heights: Each<u32>,
    /// What the body of each join branches on first, when nothing uses it behind it.
    local: Each<Option<LocalId>>,
    /// The joins that a branch goes to.
    branched_to: Each<bool>,
    /// The joins whose bodies are being walked.
    open: BTreeMap<JoinId, Open>,
    /// How many jumps each join has in what is written.
    jumps: Each<u32>,
    /// The stretch of the spine that is being walked. Within one there is nothing but
    /// what reads and computes, so nothing in it can tell when a value is made.
    stretch: u32,
    /// The branch that is being walked, and how many there were.
    branch: u32,
    branches: u32,
}

/// A join that is to be walked.
struct Join {
    id: JoinId,
    params: Vec<CoreBind>,
    body: Box<Block>,
}

/// A join whose body is being walked.
struct Open {
    params: Vec<CoreBind>,
    /// How deep the join is.
    depth: u32,
    /// How many jumps it still has itself.
    left: u32,
    onward: Onward,
}

/// What a join goes on with, and the ways past that.
enum Onward {
    /// It jumps, and no more. Where that is `free`, the jumps to it all go there, and
    /// each writes what this one wrote for all. It is not where a branch goes straight to
    /// this one, which would have to write then, and to jump over its next arm.
    Jump {
        to: JoinId,
        args: Vec<LocalId>,
        free: bool,
    },
    /// It branches on the parameter `on`, and no more. There are so many ways past it.
    Branch {
        on: LocalId,
        branch: Box<Branch>,
        ways: usize,
    },
    /// Anything. There may be a parameter that it only reads parts of, and a way that
    /// takes those.
    Parts(Option<Way>),
}

/// A branch on a parameter.
enum Branch {
    If {
        then: Slot,
        els: Slot,
    },
    Switch {
        cases: Cases<Slot>,
        default: Option<Slot>,
    },
}

/// An arm of a branch that a join goes on with.
struct Slot {
    arm: Block,
    past: Past,
}

/// Whether jumps go past a branch to one of its arms.
enum Past {
    /// None has asked to.
    Unasked,
    /// They cannot.
    Refused,
    To(Way),
}

impl Slot {
    fn new(arm: Block) -> Slot {
        Slot {
            arm,
            past: Past::Unasked,
        }
    }
}

impl Branch {
    /// The arm that is taken for `l`, when that is known.
    fn slot(&mut self, known: &Known<'_>, l: LocalId) -> Option<&mut Slot> {
        match self {
            Branch::If { then, els } => Some(if known.bool(l)? { then } else { els }),
            Branch::Switch { cases, default } => {
                arm_for(cases, default.as_mut(), known.variant(l)?)
            }
        }
    }

    /// The branch on `on` with what `f` makes of each arm.
    fn end<X>(self, on: LocalId, mut f: impl FnMut(Slot) -> Result<Block, X>) -> Result<End, X> {
        Ok(match self {
            Branch::If { then, els } => End::If {
                cond: on,
                then: Box::new(f(then)?),
                els: Box::new(f(els)?),
            },
            Branch::Switch { cases, default } => {
                let cases = cases.try_map(&mut f)?;
                let default = default.map(f).transpose()?.map(Box::new);
                End::Switch {
                    scrut: on,
                    cases,
                    default,
                }
            }
        })
    }
}

/// A part of what a join does, as a join of its own.
struct Way {
    id: JoinId,
    /// The parameter that it takes apart.
    of: LocalId,
    /// Each of the others, and its own in place of it.
    others: Vec<(LocalId, CoreBind)>,
    /// And one for each part that it reads.
    parts: Vec<(At, CoreBind)>,
}

/// What is left to walk of a spine.
struct Ahead {
    lines: std::vec::IntoIter<Line>,
    end: End,
}

impl Ahead {
    fn of(block: Block) -> Ahead {
        Ahead {
            lines: block.lines.into_iter(),
            end: block.end,
        }
    }
}

/// What a spine goes on with.
enum Next {
    Walk(Block),
    Done(End),
}

impl Forward<'_, '_> {
    /// Walk `block`, which is `depth` deep. Recursion goes as deep as bodies nest.
    fn block(&mut self, block: Block, depth: u32) -> R<Block> {
        let mark = self.known.mark();
        self.stretch = self.stretch.saturating_add(1);
        self.branches = self.branches.saturating_add(1);
        let around = std::mem::replace(&mut self.branch, self.branches);
        let mut out = Vec::with_capacity(block.lines.len());
        let mut ahead = Ahead::of(block);
        let end = loop {
            while let Some(line) = ahead.lines.next() {
                match line {
                    Line::Let { bind, mut rhs } => {
                        rhs.rename(|l| self.known.name(l));
                        self.bind(bind, rhs, &mut out)?;
                    }
                    Line::SetGlobal { slot, value } => {
                        let value = self.known.name(value);
                        out.push(Line::SetGlobal { slot, value });
                    }
                    Line::Join { id, params, body } => {
                        let join = Join { id, params, body };
                        self.join(join, &mut ahead, &mut out, depth)?;
                    }
                }
            }
            match self.end(ahead.end, &mut out, depth)? {
                Next::Walk(block) => ahead = Ahead::of(block),
                Next::Done(end) => break end,
            }
        };
        self.known.back_to(&mark);
        self.branch = around;
        self.stretch = self.stretch.saturating_add(1);
        Ok(Block { lines: out, end })
    }

    /// Put `let bind = rhs` in `out`, or know what it is and leave it out.
    fn bind(&mut self, bind: CoreBind, rhs: Atom, out: &mut Vec<Line>) -> R<()> {
        let was_name = matches!(rhs, Atom::Local(_));
        let rhs = match rhs {
            Atom::PrimOp { op, args } => self.prim(bind, op, args, out)?,
            Atom::Ctor { variant, fields } => self.ctor(variant, fields)?,
            Atom::Update {
                base,
                variant,
                sets,
            } => self.update(base, variant, sets),
            Atom::Load(load) => self.load(bind, load)?,
            rhs @ (Atom::Local(_)
            | Atom::Const(_)
            | Atom::Nil
            | Atom::Bool(_)
            | Atom::Intrinsic { .. }
            | Atom::Closure { .. }
            | Atom::Call { .. }) => rhs,
        };
        if let Atom::Local(of) = rhs {
            if self.cx.ty(of)? == bind.ty {
                self.known.call(bind.id, of);
                let more = self.uses.all(bind.id);
                self.uses.gain(of, more);
                if was_name {
                    self.cx.count(Rule::Copy);
                }
                return Ok(());
            }
            self.uses.gain(of, 1);
        }
        if !is_quiet(&rhs) {
            self.stretch = self.stretch.saturating_add(1);
        }
        match &rhs {
            Atom::Const(c) => self.known.make(bind.id, Made::Const(*c)),
            Atom::Bool(b) => self.known.make(bind.id, Made::Bool(*b)),
            Atom::Ctor { variant, fields } => {
                let made = Made::Built(Kind::Ctor(*variant), fields.clone());
                self.known.make(bind.id, made);
            }
            Atom::PrimOp {
                op: PrimOp::MakeTuple,
                args,
            } => {
                let made = Made::Built(Kind::Tuple, args.clone());
                self.known.make(bind.id, made);
            }
            Atom::Update {
                base,
                variant,
                sets,
            } => {
                let made = Made::Update {
                    base: *base,
                    variant: *variant,
                    sets: sets.clone(),
                    stretch: self.stretch,
                };
                self.known.make(bind.id, made);
            }
            Atom::PrimOp { op, args } => {
                if let (PrimOp::Not, [of]) = (*op, args.as_slice()) {
                    self.known.make(bind.id, Made::Not(*of));
                }
                if let (Some(at), [of]) = (At::of(*op), args.as_slice()) {
                    let (of, branch) = (*of, self.branch);
                    self.known.make(bind.id, Made::Part { of, at, branch });
                }
                if let Some(key) = self.known.key(*op, args) {
                    self.known.find(key, bind.id);
                }
            }
            Atom::Load(load) => {
                if let Some(key) = self.load_key(*load) {
                    self.known.find(key, bind.id);
                }
            }
            Atom::Local(_)
            | Atom::Nil
            | Atom::Intrinsic { .. }
            | Atom::Closure { .. }
            | Atom::Call { .. } => {}
        }
        out.push(Line::Let { bind, rhs });
        Ok(())
    }

    /// `op` of `args`, or what it is known to be.
    fn prim(
        &mut self,
        bind: CoreBind,
        op: PrimOp,
        args: Vec<LocalId>,
        out: &mut Vec<Line>,
    ) -> R<Atom> {
        if let (Some(at), [of]) = (At::of(op), args.as_slice())
            && let Some(part) = self.known.part(*of, at)
        {
            self.cx.count(Rule::KnownPart);
            return Ok(Atom::Local(part));
        }
        if let (PrimOp::Not, [of]) = (op, args.as_slice())
            && let Some(b) = self.known.bool(*of)
        {
            self.cx.count(Rule::KnownBool);
            return Ok(Atom::Bool(!b));
        }
        if let Some(key) = self.known.key(op, &args)
            && let Some(same) = self.same(key, bind.ty)?
        {
            if let Some(b) = self.known.bool(same) {
                self.cx.count(Rule::KnownBool);
                return Ok(Atom::Bool(b));
            }
            // A comparison is one instruction with the branch on it, where nothing
            // else reads it.
            if !is_comparison(op) {
                self.cx.count(Rule::Common);
                return Ok(Atom::Local(same));
            }
        }
        if let Some(c) = self.negated(op, &args)? {
            self.cx.count(Rule::Negated);
            return Ok(Atom::Const(c));
        }
        if let Some(folded) = self.folded(op, &args)? {
            self.cx.count(Rule::Folded);
            return Ok(folded);
        }
        if op == PrimOp::MakeTuple
            && let Some(of) = self.rebuilt(&args, At::Elem)?
            && let len = self.cx.around.pool.tuple_len(self.cx.ty(of)?)
            && len.map_err(InternalLinkError::from)? == Some(args.len())
        {
            self.cx.count(Rule::Rebuilt);
            return Ok(Atom::Local(of));
        }
        self.bits(bind.ty, op, args, out)
    }

    /// What has `key`, when its type is `ty`.
    fn same(&self, key: Key, ty: RTy) -> R<Option<LocalId>> {
        let Some(same) = self.known.common(key) else {
            return Ok(None);
        };
        Ok((self.cx.ty(same)? == ty).then_some(same))
    }

    fn load(&mut self, bind: CoreBind, load: Load) -> R<Atom> {
        if let Some(key) = self.load_key(load)
            && let Some(same) = self.same(key, bind.ty)?
        {
            self.cx.count(Rule::Common);
            return Ok(Atom::Local(same));
        }
        Ok(Atom::Load(load))
    }

    /// The key of `load`. A toplevel sets globals, so it reads each again.
    fn load_key(&self, load: Load) -> Option<Key> {
        match (load, self.cx.body) {
            (Load::Capture(i), _) => Some(Key::Capture(i)),
            (Load::Global(slot), Body::Function) => Some(Key::Global(slot)),
            (Load::Global(_), Body::Toplevel) | (Load::SelfClosure, _) => None,
        }
    }

    /// The constant that `op` of `args` is, when it negates one.
    fn negated(&mut self, op: PrimOp, args: &[LocalId]) -> R<Option<ConstId>> {
        if !matches!(op, PrimOp::IntNeg | PrimOp::FloatNeg | PrimOp::Neg) {
            return Ok(None);
        }
        let [of] = args else {
            return Ok(None);
        };
        let negated = match self.constant(*of) {
            Some(Const::Int(n)) => n.checked_neg().map(Const::Int),
            Some(Const::Float(x)) => Some(Const::Float(-x)),
            Some(Const::String(_) | Const::Binary { .. }) | None => None,
        };
        negated.map(|c| self.cx.consts.add(c)).transpose()
    }

    fn constant(&self, l: LocalId) -> Option<&Const> {
        self.cx.consts.get(self.known.constant(l)?)
    }

    /// The Int that `l` is.
    fn int(&self, l: LocalId) -> Option<i64> {
        match self.constant(l)? {
            Const::Int(n) => Some(*n),
            Const::Float(_) | Const::String(_) | Const::Binary { .. } => None,
        }
    }

    /// The text that `l` is.
    fn text(&self, l: LocalId) -> Option<&str> {
        match self.constant(l)? {
            Const::String(s) => Some(s),
            Const::Int(_) | Const::Float(_) | Const::Binary { .. } => None,
        }
    }

    /// What `op` of `args` is, when it is of two Ints that are constants. A binary
    /// pattern is full of these.
    fn folded(&mut self, op: PrimOp, args: &[LocalId]) -> R<Option<Atom>> {
        let [a, b] = args else {
            return Ok(None);
        };
        let (Some(a), Some(b)) = (self.int(*a), self.int(*b)) else {
            return Ok(None);
        };
        Ok(match folded(op, a, b) {
            Some(Folded::Int(n)) => Some(Atom::Const(self.cx.consts.add(Const::Int(n))?)),
            Some(Folded::Bool(b)) => Some(Atom::Bool(b)),
            None => None,
        })
    }

    /// A constructor, or the value that it is the same as.
    fn ctor(&mut self, variant: VariantRef, fields: Vec<LocalId>) -> R<Atom> {
        if let Some(of) = self.rebuilt(&fields, At::Field)? {
            let shape = self.cx.around.shapes.of(variant.type_id);
            let all = shape.and_then(|shape| shape.fields(variant.variant_idx));
            if all == Some(fields.len()) && self.known.can_only_be(of, self.cx.ty(of)?, variant)? {
                self.cx.count(Rule::Rebuilt);
                return Ok(Atom::Local(of));
            }
        }
        Ok(Atom::Ctor { variant, fields })
    }

    /// The value that `parts` are the first parts of, all in order. They have to be read
    /// in this branch: a way that does not make the value again is better off when the
    /// first is taken apart.
    fn rebuilt(&self, parts: &[LocalId], at: impl Fn(u16) -> At) -> R<Option<LocalId>> {
        let mut all = None;
        for (i, part) in (0..=u16::MAX).zip(parts) {
            let Some(Made::Part {
                of,
                at: read,
                branch,
            }) = self.known.made(*part)
            else {
                return Ok(None);
            };
            let here = *branch == self.branch && *read == at(i);
            if !here || all.is_some_and(|all| all != *of) {
                return Ok(None);
            }
            all = Some(*of);
        }
        Ok(all)
    }

    /// An update, or what takes its place and that of what it updates, when nothing
    /// else reads that.
    fn update(&mut self, base: LocalId, variant: VariantRef, sets: Vec<(u16, LocalId)>) -> Atom {
        let made = self.known.made(base).filter(|_| self.uses.all(base) == 1);
        let merged = match made {
            Some(Made::Built(Kind::Ctor(v), fields)) if *v == variant => {
                let mut fields = fields.clone();
                let set = sets.iter().try_for_each(|(i, value)| {
                    *fields.get_mut(usize::from(*i))? = *value;
                    Some(())
                });
                set.map(|()| Atom::Ctor { variant, fields })
            }
            // What the first sets is given up where the second is. So there may be
            // nothing between them that can tell.
            Some(Made::Update {
                base,
                variant: v,
                sets: first,
                stretch,
            }) if *v == variant && *stretch == self.stretch => {
                let first = first
                    .iter()
                    .filter(|(i, _)| sets.iter().all(|(j, _)| i != j));
                let mut all: Vec<(u16, LocalId)> = first.chain(&sets).copied().collect();
                all.sort_unstable_by_key(|(i, _)| *i);
                (all.len() <= SETS).then_some(Atom::Update {
                    base: *base,
                    variant,
                    sets: all,
                })
            }
            Some(
                Made::Built(..)
                | Made::Update { .. }
                | Made::Bool(_)
                | Made::Not(_)
                | Made::Const(_)
                | Made::Part { .. },
            )
            | None => None,
        };
        if let Some(merged) = merged {
            self.cx.count(Rule::Merged);
            merged.for_each_operand(|l| self.uses.gain(l, 1));
            return merged;
        }
        Atom::Update {
            base,
            variant,
            sets,
        }
    }

    /// `op` of `args`, or the constant that it is when it makes a binary of constants.
    fn bits(&mut self, ty: RTy, op: PrimOp, args: Vec<LocalId>, out: &mut Vec<Line>) -> R<Atom> {
        if op == PrimOp::BinaryConcatMany {
            return self.concat(ty, args, out);
        }
        let made = if let (PrimOp::BinaryFromInt, [n, width]) = (op, args.as_slice()) {
            let both = self.int(*n).zip(self.int(*width));
            both.and_then(|(n, width)| int_bits(n, width))
        } else if let (PrimOp::BinaryFromString, [s]) = (op, args.as_slice()) {
            self.text(*s).and_then(text_bits)
        } else {
            None
        };
        match made {
            Some(made) => {
                self.cx.count(Rule::Bits);
                Ok(Atom::Const(self.cx.consts.add(made)?))
            }
            None => Ok(Atom::PrimOp { op, args }),
        }
    }

    /// The binaries `args` as one, with each two constants in a row put together.
    fn concat(&mut self, ty: RTy, args: Vec<LocalId>, out: &mut Vec<Line>) -> R<Atom> {
        let mut parts: Vec<LocalId> = Vec::with_capacity(args.len());
        // What the last of them is, when it is constant.
        let mut last: Option<Const> = None;
        let mut joined = false;
        for arg in args {
            let c = self.constant(arg).cloned();
            let both = last.as_ref().zip(c.as_ref());
            match both.and_then(|(a, b)| joined_bits(a, b)) {
                Some(both) => {
                    joined = true;
                    last = Some(both);
                }
                None => {
                    if joined {
                        self.put_joined(ty, last.take(), &mut parts, out)?;
                        joined = false;
                    }
                    parts.push(arg);
                    last = c;
                }
            }
        }
        if joined {
            self.put_joined(ty, last, &mut parts, out)?;
        }
        if let [one] = parts.as_slice()
            && let Some(c) = self.known.constant(*one)
        {
            return Ok(Atom::Const(c));
        }
        Ok(Atom::prim(PrimOp::BinaryConcatMany, parts))
    }

    /// Put `joined` in place of the last of `parts`, which it starts with.
    fn put_joined(
        &mut self,
        ty: RTy,
        joined: Option<Const>,
        parts: &mut Vec<LocalId>,
        out: &mut Vec<Line>,
    ) -> R<()> {
        let Some(joined) = joined else {
            return Ok(());
        };
        self.cx.count(Rule::Bits);
        let c = self.cx.consts.add(joined)?;
        let bind = self.cx.fresh(ty)?;
        self.bind(bind, Atom::Const(c), out)?;
        parts.pop();
        parts.push(bind.id);
        Ok(())
    }

    /// Walk a join. What it goes on with is `ahead`.
    fn join(&mut self, join: Join, ahead: &mut Ahead, out: &mut Vec<Line>, depth: u32) -> R<()> {
        // Where that is the body of another join, and only that branches on what this one
        // gives, this one belongs in there.
        if let Some(Line::Join { id, body, .. }) = ahead.lines.as_slice().first()
            && self.belongs(&join, *id, body, depth)
            && let Some(Line::Join {
                id: around,
                params,
                mut body,
            }) = ahead.lines.next()
        {
            self.cx.count(Rule::Moved);
            let Join {
                id,
                params: own,
                body: starts,
            } = join;
            let inner = Line::Join {
                id,
                params: own,
                body: starts,
            };
            body.lines.insert(0, inner);
            let join = Join {
                id: around,
                params,
                body,
            };
            return self.join_here(join, ahead, out, depth);
        }
        self.join_here(join, ahead, out, depth)
    }

    /// Whether `join` goes in the body of the join `around`, which `starts` is.
    fn belongs(&self, join: &Join, around: JoinId, starts: &Block, depth: u32) -> bool {
        let nested = depth.saturating_add(self.heights.n(join.id));
        let [p] = join.params.as_slice() else {
            return false;
        };
        let alone = self.local.get(around).copied().flatten();
        nested < DEEP && alone == Some(p.id) && first_branch(starts) == alone
    }

    /// Walk a join that stays where it is.
    fn join_here(
        &mut self,
        join: Join,
        ahead: &mut Ahead,
        out: &mut Vec<Line>,
        depth: u32,
    ) -> R<()> {
        let Join {
            id,
            params,
            mut body,
        } = join;
        let open = Open {
            onward: self.onward(id, &params, ahead),
            params,
            depth,
            left: 0,
        };
        self.open.insert(id, open);
        *body = self.block(body.take(), depth.saturating_add(1))?;
        let open = self.open.remove(&id);
        let Open {
            params,
            left,
            onward,
            ..
        } = open.ok_or(InternalLinkError::UnboundJoin(id))?;
        // What a way does is its alone. What is left of the join goes to the ways.
        let mut inner = body;
        let last = match onward {
            Onward::Jump { .. } | Onward::Parts(None) => {
                let body = inner;
                out.push(Line::Join { id, params, body });
                return Ok(());
            }
            Onward::Parts(Some(way)) => {
                if left > 0 {
                    let mut to = self.jump_with_parts(&way)?;
                    self.jumps.gain(way.id, 1);
                    let body = inner;
                    to.lines.insert(0, Line::Join { id, params, body });
                    inner = Box::new(to);
                }
                way
            }
            Onward::Branch { on, branch, .. } => {
                let mut ways = Vec::new();
                let end = branch.end(on, |slot| self.jump_to_arm(slot, left > 0, &mut ways))?;
                let Some((last, arm)) = ways.pop() else {
                    ahead.end = end;
                    let body = inner;
                    out.push(Line::Join { id, params, body });
                    return Ok(());
                };
                if left > 0 {
                    let body = inner;
                    let mut lines = vec![Line::Join { id, params, body }];
                    let end = match self.end(end, &mut lines, depth)? {
                        Next::Done(end) => end,
                        Next::Walk(block) => {
                            let block = self.block(block, depth)?;
                            lines.extend(block.lines);
                            block.end
                        }
                    };
                    inner = Box::new(Block { lines, end });
                }
                for (way, arm) in ways {
                    self.enter(&way);
                    let mut arm = self.block(arm, depth)?;
                    arm.lines.insert(0, way.line(inner));
                    inner = Box::new(arm);
                }
                *ahead = Ahead::of(arm);
                last
            }
        };
        self.enter(&last);
        self.stretch = self.stretch.saturating_add(1);
        out.push(last.line(inner));
        Ok(())
    }

    /// What the join `id` with `params` goes on with. A branch on one of them is taken out of
    /// `ahead`.
    fn onward(&self, id: JoinId, params: &[CoreBind], ahead: &mut Ahead) -> Onward {
        if !ahead.lines.as_slice().is_empty() {
            return Onward::Parts(None);
        }
        if let End::Jump { to, args } = &ahead.end {
            let branched_to = self.branched_to.get(id) == Some(&true);
            return Onward::Jump {
                to: *to,
                args: args.clone(),
                free: !branched_to || args.is_empty(),
            };
        }
        let end = std::mem::replace(&mut ahead.end, End::NoArm);
        let (on, branch) = match branch_on_one_of(params, end) {
            Ok(branch) => branch,
            Err(end) => {
                ahead.end = end;
                return Onward::Parts(None);
            }
        };
        Onward::Branch {
            on,
            branch: Box::new(branch),
            ways: 0,
        }
    }

    /// What is left of an arm that a join went on with. One that there is a way to goes
    /// in `ways`, and with `jumps` a jump to it is left.
    fn jump_to_arm(&mut self, slot: Slot, jumps: bool, ways: &mut Vec<(Way, Block)>) -> R<Block> {
        Ok(match slot.past {
            Past::Unasked | Past::Refused => slot.arm,
            Past::To(way) => {
                let jump = match jumps {
                    true => self.jump_with_parts(&way)?,
                    false => Block::nothing(),
                };
                ways.push((way, slot.arm));
                jump
            }
        })
    }

    /// Know what `way` knows of the parameters of the join that it is a way out of.
    fn enter(&mut self, way: &Way) {
        for (param, own) in &way.others {
            self.known.call(*param, own.id);
        }
        let parts = way.parts.iter().map(|(at, bind)| (*at, bind.id));
        self.known.say(way.of, Said::Parts(parts.collect()));
    }

    /// A jump to `way`, which reads each part of the parameter that it takes apart.
    fn jump_with_parts(&mut self, way: &Way) -> R<Block> {
        let mut args: Vec<LocalId> = way.others.iter().map(|(param, _)| *param).collect();
        let mut lines = Vec::with_capacity(way.parts.len());
        for (at, part) in &way.parts {
            let bind = self.cx.fresh(part.ty)?;
            args.push(bind.id);
            let rhs = Atom::prim(at.op(), vec![way.of]);
            lines.push(Line::Let { bind, rhs });
        }
        let end = End::Jump { to: way.id, args };
        Ok(Block { lines, end })
    }

    /// A jump to `to`, or past what it does with what is known.
    fn jump(&mut self, to: JoinId, args: Vec<LocalId>, out: &mut Vec<Line>) -> R<End> {
        match self.past(to, &args, out)? {
            Some(past) => Ok(past),
            None => Ok(self.jump_there(to, args)),
        }
    }

    fn jump_there(&mut self, to: JoinId, args: Vec<LocalId>) -> End {
        if let Some(open) = self.open.get_mut(&to) {
            open.left = open.left.saturating_add(1);
        }
        self.jumps.gain(to, 1);
        End::Jump { to, args }
    }

    /// Where a jump to `to` with `args` goes, when that is past what the join does.
    fn past(&mut self, to: JoinId, args: &[LocalId], out: &mut Vec<Line>) -> R<Option<End>> {
        let Some(mut open) = self.open.remove(&to) else {
            return Ok(None);
        };
        let past = self.past_open(to, &mut open, args, out);
        self.open.insert(to, open);
        past
    }

    fn past_open(
        &mut self,
        id: JoinId,
        open: &mut Open,
        args: &[LocalId],
        out: &mut Vec<Line>,
    ) -> R<Option<End>> {
        let params = &open.params;
        if params.len() != args.len() {
            return Err(InternalLinkError::JumpArgs(id).into());
        }
        let nested = open.depth.saturating_add(self.heights.n(id));
        let deep = nested.saturating_add(u32::try_from(WAYS).unwrap_or(u32::MAX)) > DEEP;
        match &mut open.onward {
            Onward::Jump {
                to,
                args: further,
                free,
            } => {
                let passed = self.through(params, args, further);
                let past = match self.past(*to, &passed, out)? {
                    None if *free => Some(self.jump_there(*to, passed.clone())),
                    past => past,
                };
                if past.is_some() {
                    self.cx.count(Rule::Threaded);
                    passed.iter().for_each(|l| self.uses.gain(*l, 1));
                }
                Ok(past)
            }
            Onward::Branch { on, branch, ways } => {
                let (whole, others) = split(id, params, args, *on)?;
                let Some(slot) = branch.slot(&self.known, whole) else {
                    return Ok(None);
                };
                if let Past::Unasked = slot.past {
                    let parts = match deep || *ways >= WAYS {
                        true => None,
                        // The branch is all that reads it.
                        false if self.uses.all(*on) == 1 => Some(Vec::new()),
                        false => parts_of(*on, &slot.arm),
                    };
                    slot.past = match parts {
                        Some(parts) => {
                            *ways = ways.saturating_add(1);
                            Past::To(self.way(params, *on, parts)?)
                        }
                        None => Past::Refused,
                    };
                }
                let Past::To(way) = &slot.past else {
                    return Ok(None);
                };
                self.cx.count(Rule::Threaded);
                self.go(way, whole, others, out).map(Some)
            }
            Onward::Parts(way) => {
                let way = match way {
                    Some(way) => way,
                    None => {
                        let mut all = params.iter().zip(args);
                        let known = all.find(|(p, arg)| {
                            self.uses.only_parts(p.id) && self.known.is_built(**arg)
                        });
                        let Some((of, _)) = known else {
                            return Ok(None);
                        };
                        let parts = self.uses.parts(of.id);
                        if deep || parts.len() > PARTS {
                            return Ok(None);
                        }
                        way.insert(self.way(params, of.id, parts)?)
                    }
                };
                let (whole, others) = split(id, params, args, way.of)?;
                if !self.known.is_built(whole) {
                    return Ok(None);
                }
                self.cx.count(Rule::Flattened);
                self.go(way, whole, others, out).map(Some)
            }
        }
    }

    /// What a jump with `args` to a join with `params` passes on, when that only jumps
    /// and passes `further`.
    fn through(&self, params: &[CoreBind], args: &[LocalId], further: &[LocalId]) -> Vec<LocalId> {
        let passed = |l: &LocalId| {
            let of = params.iter().zip(args).find(|(p, _)| p.id == *l);
            of.map_or_else(|| self.known.name(*l), |(_, arg)| *arg)
        };
        further.iter().map(passed).collect()
    }

    /// A way past what a join with `params` does first, for `parts` of its parameter
    /// `of`.
    fn way(&mut self, params: &[CoreBind], of: LocalId, parts: Vec<(At, RTy)>) -> R<Way> {
        let others = params.iter().filter(|p| p.id != of);
        let others = others
            .map(|p| Ok((p.id, self.cx.fresh(p.ty)?)))
            .collect::<R<_>>()?;
        let parts = parts
            .into_iter()
            .map(|(at, ty)| Ok((at, self.cx.fresh(ty)?)))
            .collect::<R<_>>()?;
        Ok(Way {
            id: self.cx.fresh_join()?,
            of,
            others,
            parts,
        })
    }

    /// A jump to `way`, with the parts of `whole` and the `others`.
    fn go(
        &mut self,
        way: &Way,
        whole: LocalId,
        others: Vec<LocalId>,
        out: &mut Vec<Line>,
    ) -> R<End> {
        let mut args = others;
        for (at, part) in &way.parts {
            args.push(self.read(whole, *at, part.ty, out)?);
        }
        self.jumps.gain(way.id, 1);
        Ok(End::Jump { to: way.id, args })
    }

    /// The part `at` of `whole`, as a local of type `ty`.
    fn read(&mut self, whole: LocalId, at: At, ty: RTy, out: &mut Vec<Line>) -> R<LocalId> {
        let rhs = match self.known.part(whole, at) {
            Some(part) if self.cx.ty(part)? == ty => {
                self.uses.gain(part, 1);
                return Ok(part);
            }
            Some(part) => Atom::Local(part),
            None => Atom::prim(at.op(), vec![whole]),
        };
        let bind = self.cx.fresh(ty)?;
        self.uses.gain(whole, 1);
        out.push(Line::Let { bind, rhs });
        Ok(bind.id)
    }

    /// Walk what a spine ends in.
    fn end(&mut self, end: End, out: &mut Vec<Line>, depth: u32) -> R<Next> {
        let inner = depth.saturating_add(1);
        Ok(Next::Done(match end {
            End::Ret(value) => End::Ret(self.known.name(value)),
            End::TailCall { callee, mut args } => {
                self.rename(&mut args);
                let callee = callee.renamed(|l| self.known.name(l));
                End::TailCall { callee, args }
            }
            End::Jump { to, mut args } => {
                self.rename(&mut args);
                self.jump(to, args, out)?
            }
            End::If { cond, then, els } => return self.branch_on(cond, then, els, inner),
            End::Probe {
                op,
                mut args,
                binds,
                mut hit,
                mut miss,
            } => {
                self.rename(&mut args);
                *hit = self.block(hit.take(), inner)?;
                *miss = self.block(miss.take(), inner)?;
                End::Probe {
                    op,
                    args,
                    binds,
                    hit,
                    miss,
                }
            }
            End::Switch {
                scrut,
                cases,
                default,
            } => return self.switch(self.known.name(scrut), cases, default, inner),
            End::NoArm => End::NoArm,
        }))
    }

    /// Walk an `If` on `cond`, or on what that is the other Bool of.
    fn branch_on(
        &mut self,
        cond: LocalId,
        mut then: Box<Block>,
        mut els: Box<Block>,
        inner: u32,
    ) -> R<Next> {
        let mut cond = self.known.name(cond);
        while let Some(Made::Not(of)) = self.known.made(cond)
            && self.known.bool(cond).is_none()
        {
            cond = *of;
            self.cx.count(Rule::Flipped);
            self.uses.gain(cond, 1);
            std::mem::swap(&mut then, &mut els);
        }
        if let Some(b) = self.known.bool(cond) {
            self.cx.count(Rule::KnownBool);
            return Ok(Next::Walk(if b { *then } else { *els }));
        }
        *then = self.told(cond, Some(Said::Bool(true)), then.take(), inner)?;
        *els = self.told(cond, Some(Said::Bool(false)), els.take(), inner)?;
        Ok(Next::Done(End::If { cond, then, els }))
    }

    fn rename(&self, args: &mut [LocalId]) {
        for arg in args {
            *arg = self.known.name(*arg);
        }
    }

    /// Walk a branch that says `said` of `l`.
    fn told(&mut self, l: LocalId, said: Option<Said>, e: Block, depth: u32) -> R<Block> {
        let mark = self.known.mark();
        if let Some(said) = said {
            self.known.say(l, said);
        }
        let e = self.block(e, depth)?;
        self.known.back_to(&mark);
        Ok(e)
    }

    fn switch(
        &mut self,
        scrut: LocalId,
        mut cases: Cases<Block>,
        mut default: Option<Box<Block>>,
        inner: u32,
    ) -> R<Next> {
        if let Some(v) = self.known.variant(scrut)
            && let Some(arm) = arm_for(&mut cases, default.as_deref_mut(), v)
        {
            self.cx.count(Rule::KnownVariant);
            return Ok(Next::Walk(arm.take()));
        }
        let says = self.says(scrut, &cases, default.is_some());
        let mut arms = cases.arms_mut();
        arms.extend(default.as_deref_mut());
        // Only one of them may be left.
        let mut live = says.iter().enumerate().filter(|(_, case)| case.possible());
        if let (Some((i, _)), None) = (live.next(), live.next())
            && says.len() > 1
            && let Some(arm) = arms.get_mut(i)
        {
            self.cx.count(Rule::KnownVariant);
            return Ok(Next::Walk(arm.take()));
        }
        for (arm, case) in arms.into_iter().zip(says) {
            if case.possible() {
                *arm = self.told(scrut, case.said(), arm.take(), inner)?;
            } else if !matches!(arm.end, End::NoArm) {
                self.cx.count(Rule::KnownVariant);
                *arm = Block::nothing();
            }
        }
        Ok(Next::Done(End::Switch {
            scrut,
            cases,
            default,
        }))
    }

    /// What each case says of its value, which is `scrut`, and last what there being no
    /// case for it says, when something is done then.
    fn says(&self, scrut: LocalId, cases: &Cases<Block>, default: bool) -> Vec<Case> {
        let Cases::Variant { ty, arms } = cases else {
            let all = cases.arms().len().saturating_add(usize::from(default));
            return vec![Case::Anything; all];
        };
        let possible = self.known.among(scrut);
        let can = |v: &u16| possible.is_none_or(|all| all.contains(v));
        let mut says = Vec::with_capacity(arms.len().saturating_add(1));
        for (keys, _) in arms {
            let of = keys.iter().copied().filter(can);
            says.push(Case::Among(*ty, of.collect()));
        }
        if default {
            let shape = self.cx.around.shapes.of(*ty);
            let variants = shape.map_or(0, |shape| shape.variants());
            // The search would be long among many.
            says.push(if variants > FEW {
                Case::Anything
            } else {
                let named = |v: &u16| arms.iter().any(|(keys, _)| keys.contains(v));
                let left = (0..=u16::MAX).take(variants);
                let left = left.filter(|v| !named(v) && can(v));
                Case::Among(*ty, left.collect())
            });
        }
        says
    }
}

/// What a case says of its value.
#[derive(Clone)]
enum Case {
    Anything,
    /// It is one of these constructors.
    Among(TypeId, Vec<u16>),
}

impl Case {
    fn possible(&self) -> bool {
        match self {
            Case::Anything => true,
            Case::Among(_, all) => !all.is_empty(),
        }
    }

    fn said(&self) -> Option<Said> {
        match self {
            Case::Anything => None,
            Case::Among(ty, all) => Some(match all.as_slice() {
                [only] => Said::Variant(VariantRef {
                    type_id: *ty,
                    variant_idx: *only,
                }),
                _ => Said::Among(all.clone()),
            }),
        }
    }
}

/// How many constructors a type may have for a search among them, or a switch cases.
const FEW: usize = 64;

impl Way {
    fn params(&self) -> Vec<CoreBind> {
        let others = self.others.iter().map(|(_, bind)| *bind);
        let parts = self.parts.iter().map(|(_, bind)| *bind);
        others.chain(parts).collect()
    }

    /// Its join, around `body`.
    fn line(&self, body: Box<Block>) -> Line {
        Line::Join {
            id: self.id,
            params: self.params(),
            body,
        }
    }
}

/// Whether nothing that runs can tell when `atom` is worked out.
fn is_quiet(atom: &Atom) -> bool {
    match atom {
        Atom::Local(_) | Atom::Const(_) | Atom::Load(_) | Atom::Nil | Atom::Bool(_) => true,
        Atom::Ctor { fields, .. } => fields.is_empty(),
        Atom::PrimOp { op, .. } => {
            is_comparison(*op)
                || matches!(
                    op,
                    PrimOp::IntAdd
                        | PrimOp::IntSub
                        | PrimOp::IntMul
                        | PrimOp::IntDiv
                        | PrimOp::IntRem
                        | PrimOp::IntNeg
                        | PrimOp::FloatAdd
                        | PrimOp::FloatSub
                        | PrimOp::FloatMul
                        | PrimOp::FloatDiv
                        | PrimOp::FloatRem
                        | PrimOp::FloatNeg
                        | PrimOp::Not
                        | PrimOp::TupleField(_)
                        | PrimOp::Field(_)
                        | PrimOp::ArrayLen
                )
        }
        Atom::Update { .. } | Atom::Intrinsic { .. } | Atom::Closure { .. } | Atom::Call { .. } => {
            false
        }
    }
}

fn is_comparison(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::IntEq
            | PrimOp::IntNe
            | PrimOp::IntLt
            | PrimOp::IntLe
            | PrimOp::IntGt
            | PrimOp::IntGe
            | PrimOp::FloatLt
            | PrimOp::FloatLe
            | PrimOp::FloatGt
            | PrimOp::FloatGe
    )
}

/// What an operation on two constants gives.
enum Folded {
    Int(i64),
    Bool(bool),
}

/// `a op b`, when that is an Int of 64 bits or a Bool.
fn folded(op: PrimOp, a: i64, b: i64) -> Option<Folded> {
    let holds = |holds| Some(Folded::Bool(holds));
    if op == PrimOp::IntAdd {
        a.checked_add(b).map(Folded::Int)
    } else if op == PrimOp::IntSub {
        a.checked_sub(b).map(Folded::Int)
    } else if op == PrimOp::IntEq {
        holds(a == b)
    } else if op == PrimOp::IntNe {
        holds(a != b)
    } else if op == PrimOp::IntLt {
        holds(a < b)
    } else if op == PrimOp::IntLe {
        holds(a <= b)
    } else if op == PrimOp::IntGt {
        holds(a > b)
    } else if op == PrimOp::IntGe {
        holds(a >= b)
    } else {
        None
    }
}

/// The arm that a switch takes for `v`, when it has one.
fn arm_for<'e, E>(
    cases: &'e mut Cases<E>,
    default: Option<&'e mut E>,
    v: VariantRef,
) -> Option<&'e mut E> {
    let Cases::Variant { arms, .. } = cases else {
        return None;
    };
    let of = arms
        .iter_mut()
        .find(|(keys, _)| keys.contains(&v.variant_idx));
    of.map(|(_, arm)| arm).or(default)
}

/// The branch that `end` is and the one of `params` that it is on, or `end` when it is no
/// such branch, or one of many cases.
fn branch_on_one_of(params: &[CoreBind], end: End) -> Result<(LocalId, Branch), End> {
    let one = |on: &LocalId| params.iter().any(|p| p.id == *on);
    if let End::If { cond, then, els } = end {
        if one(&cond) {
            let (then, els) = (Slot::new(*then), Slot::new(*els));
            return Ok((cond, Branch::If { then, els }));
        }
        return Err(End::If { cond, then, els });
    }
    if let End::Switch {
        scrut,
        cases,
        default,
    } = end
    {
        if one(&scrut) && matches!(&cases, Cases::Variant { arms, .. } if arms.len() <= FEW) {
            let Ok(cases) = cases.try_map(|arm| Ok::<_, Infallible>(Slot::new(arm)));
            let default = default.map(|arm| Slot::new(*arm));
            return Ok((scrut, Branch::Switch { cases, default }));
        }
        return Err(End::Switch {
            scrut,
            cases,
            default,
        });
    }
    Err(end)
}

/// What a jump to `id` with `args` passes for its parameter `of`, and what for the others.
fn split(
    id: JoinId,
    params: &[CoreBind],
    args: &[LocalId],
    of: LocalId,
) -> R<(LocalId, Vec<LocalId>)> {
    let mut whole = None;
    let mut others = Vec::with_capacity(args.len());
    for (p, arg) in params.iter().zip(args) {
        match p.id == of {
            true => whole = Some(*arg),
            false => others.push(*arg),
        }
    }
    Ok((whole.ok_or(InternalLinkError::JumpArgs(id))?, others))
}

/// What `block` reads of the parts of `p`, when it does nothing else with it and they
/// are not too many.
fn parts_of(p: LocalId, block: &Block) -> Option<Vec<(At, RTy)>> {
    let mut parts: Vec<(At, RTy)> = Vec::new();
    let mut work = vec![block];
    while let Some(block) = work.pop() {
        for line in &block.lines {
            match line {
                Line::Let { bind, rhs } => {
                    if let Atom::PrimOp { op, args } = rhs
                        && let (Some(at), [of]) = (At::of(*op), args.as_slice())
                    {
                        if *of == p && parts.iter().all(|(had, _)| *had != at) {
                            parts.push((at, bind.ty));
                        }
                    } else {
                        let mut whole = false;
                        rhs.for_each_operand(|l| whole |= l == p);
                        if whole {
                            return None;
                        }
                    }
                }
                Line::SetGlobal { value, .. } if *value == p => return None,
                Line::SetGlobal { .. } => {}
                Line::Join { body, .. } => work.push(body),
            }
            if parts.len() > PARTS {
                return None;
            }
        }
        let whole = match &block.end {
            End::Switch {
                scrut,
                cases,
                default,
            } => {
                work.extend(cases.arms());
                work.extend(default.as_deref());
                *scrut == p
            }
            End::If { cond, then, els } => {
                work.extend([&**then, &**els]);
                *cond == p
            }
            End::Probe {
                args, hit, miss, ..
            } => {
                work.extend([&**hit, &**miss]);
                args.contains(&p)
            }
            End::NoArm => false,
            End::Ret(value) => *value == p,
            End::TailCall { callee, args } => callee.local() == Some(p) || args.contains(&p),
            End::Jump { args, .. } => args.contains(&p),
        };
        if whole {
            return None;
        }
    }
    Some(parts)
}

/// The low `width` bits of `n`, as a binary has them.
pub(super) fn int_bits(n: i64, width: i64) -> Option<Const> {
    let bit_len = u64::try_from(width).ok().filter(|w| *w <= 64)?;
    let shift = u32::try_from(64u64.checked_sub(bit_len)?).ok()?;
    // Up against the top, where a binary starts.
    let top = n.checked_shl(shift).unwrap_or(0);
    let len = usize::try_from(bit_len.div_ceil(8)).ok()?;
    let bytes = top.to_be_bytes().into_iter().take(len).collect();
    Some(Const::Binary { bytes, bit_len })
}

fn text_bits(s: &str) -> Option<Const> {
    let bit_len = u64::try_from(s.len()).ok()?.checked_mul(8)?;
    let bytes = s.as_bytes().to_vec();
    (bit_len <= BITS).then_some(Const::Binary { bytes, bit_len })
}

/// The bits of `a` and then those of `b`, when both are binaries and it is short.
pub(super) fn joined_bits(a: &Const, b: &Const) -> Option<Const> {
    let bits = |c| match c {
        &Const::Binary { ref bytes, bit_len } => Some((bytes, bit_len)),
        Const::Int(_) | Const::Float(_) | Const::String(_) => None,
    };
    let ((a, a_len), (b, b_len)) = (bits(a)?, bits(b)?);
    let bit_len = a_len.checked_add(b_len).filter(|n| *n <= BITS)?;
    let shift = u32::try_from(a_len % 8).ok()?;
    let len = usize::try_from(bit_len.div_ceil(8)).ok()?;
    let mut bytes = a.clone();
    if shift == 0 {
        bytes.extend(b);
    } else {
        for byte in b {
            let last = bytes.last_mut()?;
            *last |= byte.checked_shr(shift)?;
            bytes.push(byte.checked_shl(8u32.checked_sub(shift)?)?);
        }
    }
    bytes.truncate(len);
    Some(Const::Binary { bytes, bit_len })
}
