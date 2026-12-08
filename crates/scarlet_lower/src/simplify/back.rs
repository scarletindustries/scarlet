//! The walk back. It knows what is read behind each point, so it leaves out what
//! nothing reads, a parameter that nothing reads, and a join that nothing jumps to. It
//! puts a join that one jump goes to where the jump is, and says what the next walk
//! forward asks of how each local is used.

use std::collections::BTreeMap;

use scarlet_ir::core_ir::Rule;

use super::known::At;
use super::tree::{Block, End, Line};
use super::{Cx, DEEP, Each};
use crate::typed_ir::RTy;
use crate::{Atom, CoreBind, JoinId, LocalId, PrimOp};

/// What a walk back found.
#[derive(Default)]
pub(super) struct Found {
    pub(super) uses: Uses,
    /// How deep the body of each join nests.
    pub(super) heights: Each<u32>,
    /// What the body of each join branches on first, when nothing uses it behind the
    /// join.
    pub(super) local: Each<Option<LocalId>>,
    /// The joins that a branch goes to: an arm of it is only the jump. The arm that a
    /// backend runs on into is none of these, as a jump is run there.
    pub(super) branched_to: Each<bool>,
}

/// How each local is used.
#[derive(Default)]
pub(super) struct Uses {
    all: Each<u32>,
    /// How often a part of it is read.
    parts: Each<u32>,
    /// One past where the first of those parts is in `reads`, or 0.
    first: Each<u32>,
    reads: Vec<Read>,
}

/// A part that something reads, and where the next of the same value is.
struct Read {
    at: At,
    ty: RTy,
    next: u32,
}

/// More parts of a value than a jump passes, so that many are all that is noted.
const PARTS: usize = super::forward::PARTS + 1;

impl Uses {
    pub(super) fn all(&self, l: LocalId) -> u32 {
        self.all.n(l)
    }

    /// Note `n` more uses of `l`, whatever they are.
    pub(super) fn gain(&mut self, l: LocalId, n: u32) {
        self.all.gain(l, n);
    }

    /// Note that one use of `l` is there no more.
    pub(super) fn lose(&mut self, l: LocalId) {
        if let Some(n) = self.all.slot(l) {
            *n = n.saturating_sub(1);
        }
    }

    /// Note what `let bind = rhs` reads.
    pub(super) fn reads(&mut self, bind: &CoreBind, rhs: &Atom) {
        if let Atom::PrimOp { op, args } = rhs
            && let (Some(at), [of]) = (At::of(*op), args.as_slice())
        {
            self.part(*of, at, bind.ty);
        } else {
            rhs.for_each_operand(|l| self.gain(l, 1));
        }
    }

    /// Whether parts of `l` are all that is read of it.
    pub(super) fn only_parts(&self, l: LocalId) -> bool {
        self.all.n(l) > 0 && self.all.n(l) == self.parts.n(l)
    }

    /// The parts of `l` that something reads, or too many of them.
    pub(super) fn parts(&self, l: LocalId) -> Vec<(At, RTy)> {
        let mut out = Vec::new();
        let mut next = self.first.n(l);
        while let Some(read) = self.read_at(next) {
            out.push((read.at, read.ty));
            next = read.next;
        }
        out
    }

    fn read_at(&self, place: u32) -> Option<&Read> {
        let at = usize::try_from(place.checked_sub(1)?).ok()?;
        self.reads.get(at)
    }

    fn part(&mut self, l: LocalId, at: At, ty: RTy) {
        self.all.gain(l, 1);
        self.parts.gain(l, 1);
        let first = self.first.n(l);
        let (mut next, mut had) = (first, 0usize);
        while let Some(read) = self.read_at(next) {
            had = had.saturating_add(1);
            if read.at == at || had >= PARTS {
                return;
            }
            next = read.next;
        }
        let next = first;
        self.reads.push(Read { at, ty, next });
        let place = u32::try_from(self.reads.len()).unwrap_or(0);
        self.first.set(l, place);
    }
}

/// Walk over `body`, in which each join has so many `jumps` or fewer.
pub(super) fn walk(cx: &mut Cx<'_>, body: Block, jumps: Each<u32>) -> (Block, Found) {
    go(cx, body, jumps, true)
}

/// Find the same of `body`, and leave it as it is.
pub(super) fn look(cx: &mut Cx<'_>, body: Block) -> (Block, Found) {
    go(cx, body, Each::new(), false)
}

fn go(cx: &mut Cx<'_>, body: Block, jumps: Each<u32>, changes: bool) -> (Block, Found) {
    let mut walk = Back {
        cx,
        changes,
        found: Found::default(),
        jumps,
        kept: Each::new(),
        read: BTreeMap::new(),
        once: BTreeMap::new(),
    };
    let body = walk.block(body, 0).block();
    (body, walk.found)
}

struct Back<'b, 's> {
    cx: &'b mut Cx<'s>,
    /// Whether it may leave anything out.
    changes: bool,
    found: Found,
    /// How many jumps each join had at most. One that is not known has none.
    jumps: Each<u32>,
    /// How many are in what is written.
    kept: Each<u32>,
    /// Whether each parameter of a join is read, for the joins whose bodies are being
    /// walked and that have one that is not.
    read: BTreeMap<JoinId, Vec<bool>>,
    /// Those that one jump goes to.
    once: BTreeMap<JoinId, Cont>,
}

/// What has been walked of a spine. Its lines are in the order they were met, the last
/// first, so one can be put in front of all the others.
struct Walked {
    lines: Vec<Line>,
    end: End,
    /// How deep it nests.
    height: u32,
}

impl Walked {
    fn end(end: End, height: u32) -> Walked {
        Walked {
            lines: Vec::new(),
            end,
            height,
        }
    }

    fn block(mut self) -> Block {
        self.lines.reverse();
        Block {
            lines: self.lines,
            end: self.end,
        }
    }
}

/// What a join goes on with.
struct Cont {
    params: Vec<CoreBind>,
    walked: Walked,
}

impl Back<'_, '_> {
    /// Walk `block`, which is `depth` deep. Recursion goes as deep as bodies nest.
    fn block(&mut self, block: Block, depth: u32) -> Walked {
        let mut out = self.end(block.end, depth);
        out.lines.reserve(block.lines.len());
        for line in block.lines.into_iter().rev() {
            match line {
                Line::Let { bind, rhs } => {
                    let read = self.found.uses.all(bind.id) > 0;
                    if self.changes && !read && has_no_effect(&rhs) {
                        self.cx.count(Rule::Dead);
                        continue;
                    }
                    self.found.uses.reads(&bind, &rhs);
                    out.lines.push(Line::Let { bind, rhs });
                }
                Line::SetGlobal { slot, value } => {
                    self.found.uses.gain(value, 1);
                    out.lines.push(Line::SetGlobal { slot, value });
                }
                Line::Join { id, params, body } => {
                    let walked = out;
                    out = self.join(id, Cont { params, walked }, *body, depth);
                }
            }
        }
        out
    }

    /// A join whose body is `body` and what comes behind it, or what takes its place.
    fn join(&mut self, id: JoinId, of: Cont, body: Block, depth: u32) -> Walked {
        let Cont { mut params, walked } = of;
        let uses = &self.found.uses;
        if self.changes && params.iter().any(|p| uses.all(p.id) == 0) {
            let read: Vec<bool> = params.iter().map(|p| uses.all(p.id) > 0).collect();
            params.retain(|p| uses.all(p.id) > 0);
            self.read.insert(id, read);
            self.cx.count(Rule::Dead);
        }
        // So far the uses are those behind it.
        if let Some(on) = first_branch(&body) {
            let alone = (self.found.uses.all(on) == 0).then_some(on);
            self.found.local.set(id, alone);
        }
        let mut own = Some(Cont { params, walked });
        let once = self.jumps.n(id) == 1;
        if once && let Some(own) = own.take() {
            self.once.insert(id, own);
        }
        let inner = if once { depth } else { depth.saturating_add(1) };
        let body = self.block(body, inner);
        self.read.remove(&id);
        let own = own.or_else(|| self.once.remove(&id));
        let Some(Cont { params, mut walked }) = own else {
            return body;
        };
        if self.found.branched_to.get(id) == Some(&true) {
            self.branches_to(&walked);
        }
        if self.changes && self.kept.n(id) == 0 {
            self.cx.count(Rule::Dead);
            return body;
        }
        self.found.heights.set(id, body.height);
        walked.height = walked.height.max(body.height.saturating_add(1));
        let body = Box::new(body.block());
        walked.lines.push(Line::Join { id, params, body });
        walked
    }

    fn jump(&mut self, to: JoinId, args: Vec<LocalId>, depth: u32) -> Walked {
        let read = self.read.get(&to).map(Vec::as_slice).unwrap_or_default();
        let mut read = read.iter();
        let mut args = args;
        args.retain(|_| read.next() != Some(&false));
        for l in &args {
            self.found.uses.gain(*l, 1);
        }
        let fits = |cont: &Cont| depth.saturating_add(cont.walked.height) <= DEEP;
        if self.once.get(&to).is_some_and(fits)
            && let Some(Cont { params, mut walked }) = self.once.remove(&to)
        {
            self.cx.count(Rule::OneJump);
            let named = params.into_iter().zip(args).map(|(bind, l)| Line::Let {
                bind,
                rhs: Atom::Local(l),
            });
            walked.lines.extend(named);
            return walked;
        }
        self.kept.gain(to, 1);
        Walked::end(End::Jump { to, args }, 0)
    }

    /// Walk an arm that a branch runs on into.
    fn next_arm(&mut self, arm: Block, depth: u32, height: &mut u32) -> Block {
        let walked = self.block(arm, depth);
        *height = walked.height.saturating_add(1).max(*height);
        walked.block()
    }

    /// Walk an arm that a branch goes to.
    fn arm(&mut self, arm: Block, depth: u32, height: &mut u32) -> Block {
        let walked = self.block(arm, depth);
        self.branches_to(&walked);
        *height = walked.height.saturating_add(1).max(*height);
        walked.block()
    }

    /// Note that a branch goes to `walked`, and so where that jumps, when it does no more.
    /// A name is nothing once the next walk has been over it.
    fn branches_to(&mut self, walked: &Walked) {
        let name = |l: &Line| {
            matches!(
                l,
                Line::Let {
                    rhs: Atom::Local(_),
                    ..
                }
            )
        };
        if let End::Jump { to, .. } = &walked.end
            && walked.lines.iter().all(name)
        {
            self.found.branched_to.set(*to, true);
        }
    }

    fn end(&mut self, end: End, depth: u32) -> Walked {
        let inner = depth.saturating_add(1);
        let mut height = 0;
        let end = match end {
            End::Ret(value) => {
                self.found.uses.gain(value, 1);
                End::Ret(value)
            }
            End::TailCall { callee, args } => {
                let reads = callee.local().into_iter().chain(args.iter().copied());
                reads.for_each(|l| self.found.uses.gain(l, 1));
                End::TailCall { callee, args }
            }
            End::Jump { to, args } => return self.jump(to, args, depth),
            End::If {
                cond,
                mut then,
                mut els,
            } => {
                *then = self.next_arm(then.take(), inner, &mut height);
                *els = self.arm(els.take(), inner, &mut height);
                self.found.uses.gain(cond, 1);
                End::If { cond, then, els }
            }
            End::Probe {
                op,
                args,
                binds,
                mut hit,
                mut miss,
            } => {
                *hit = self.next_arm(hit.take(), inner, &mut height);
                *miss = self.arm(miss.take(), inner, &mut height);
                args.iter().for_each(|l| self.found.uses.gain(*l, 1));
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
                mut cases,
                mut default,
            } => {
                let mut arms = cases.arms_mut();
                arms.extend(default.as_deref_mut());
                if let [only] = arms.as_mut_slice() {
                    // A backend asks nothing where there is one way on. Where that reads
                    // nothing of `scrut` there is no more to it.
                    let behind = self.found.uses.all(scrut);
                    let walked = self.block(only.take(), depth);
                    if self.found.uses.all(scrut) == behind {
                        self.cx.count(Rule::KnownVariant);
                        return walked;
                    }
                    height = walked.height.saturating_add(1);
                    **only = walked.block();
                } else {
                    for arm in arms {
                        *arm = self.arm(arm.take(), inner, &mut height);
                    }
                }
                self.found.uses.gain(scrut, 1);
                End::Switch {
                    scrut,
                    cases,
                    default,
                }
            }
            End::NoArm => End::NoArm,
        };
        Walked::end(end, height)
    }
}

/// The local that `block` branches on before it does anything else.
pub(super) fn first_branch(mut block: &Block) -> Option<LocalId> {
    while let Some(first) = block.lines.first() {
        let Line::Join { body, .. } = first else {
            return None;
        };
        block = body;
    }
    if let End::If { cond: on, .. } | End::Switch { scrut: on, .. } = &block.end {
        return Some(*on);
    }
    None
}

/// Whether a program can tell that `atom` is worked out by nothing but the room it
/// takes. An Int operation may stop the run when a big Int finds none, and is kept.
pub(crate) fn has_no_effect(atom: &Atom) -> bool {
    match atom {
        Atom::Local(_)
        | Atom::Const(_)
        | Atom::Load(_)
        | Atom::Nil
        | Atom::Bool(_)
        | Atom::Ctor { .. }
        | Atom::Update { .. }
        | Atom::Closure { .. } => true,
        Atom::PrimOp { op, .. } => matches!(
            op,
            PrimOp::IntEq
                | PrimOp::IntNe
                | PrimOp::IntLt
                | PrimOp::IntLe
                | PrimOp::IntGt
                | PrimOp::IntGe
                | PrimOp::FloatAdd
                | PrimOp::FloatSub
                | PrimOp::FloatMul
                | PrimOp::FloatDiv
                | PrimOp::FloatRem
                | PrimOp::FloatNeg
                | PrimOp::FloatLt
                | PrimOp::FloatLe
                | PrimOp::FloatGt
                | PrimOp::FloatGe
                | PrimOp::Eq
                | PrimOp::Ne
                | PrimOp::Not
                | PrimOp::MakeTuple
                | PrimOp::TupleField(_)
                | PrimOp::Field(_)
                | PrimOp::MakeArray
                | PrimOp::ArrayLen
                | PrimOp::BinaryBitSize
        ),
        Atom::Intrinsic { .. } | Atom::Call { .. } => false,
    }
}
