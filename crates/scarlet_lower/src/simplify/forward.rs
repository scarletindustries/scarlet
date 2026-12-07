//! The walk forward. It knows what each local was made as and what the branches it is
//! in say, and puts in a local's place what is known of it.
//!
//! A join is gone through after its body. Where a jump in the body passes something
//! that is known, and the join starts by taking that apart, the jump goes to a join of
//! its own, which takes the parts ([`Way`]). What the first join did with the value is
//! there only once, and the first join is left for the jumps that pass what is not
//! known.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::convert::Infallible;
use std::sync::Arc;

use scarlet_ir::TypeId;
use scarlet_ir::core_ir::Rule;

use super::back::{Found, Uses, first_branch};
use super::copied::{Call, copy};
use super::known::{At, Key, Kind, Known, Made, Said};
use super::tree::{Block, End, Line};
use super::{Body, Cx, DEEP, Each, R};
use crate::callgraph::Last;
use crate::inline::{Host, Put};
use crate::program::InternalLinkError;
use crate::specialise::{DEPTH, DEPTH_SEEN, Key as CloneKey, LAMBDAS, Shape};
use crate::typed_ir::RTy;
use crate::unroll::LISTED;
use crate::{
    Atom, Callee, Cases, Const, ConstId, CoreBind, FloatKey, FuncIdx, JoinId, Level, Load, LocalId,
    PrimOp, ProbeOp, VariantRef,
};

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
        taken: HashMap::new(),
        made_in: Each::new(),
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
    /// The value that each part was last read of, when it was known or had been read, by
    /// which part it is, and the branch that was in.
    taken: HashMap<(LocalId, At), Taken>,
    /// The branch that each value is made in.
    made_in: Each<u32>,
    /// The branch that is being walked, and how many there were.
    branch: u32,
    branches: u32,
}

/// The value that a part is of.
#[derive(Clone, Copy)]
struct Taken {
    of: LocalId,
    /// The branch it was read in.
    branch: u32,
    /// Whether the value is there for something else too.
    there: bool,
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
    /// What is in the last comes first. A body that was put in the place of a call is in
    /// front of what was behind the call.
    lines: Vec<std::vec::IntoIter<Line>>,
    end: End,
}

impl Ahead {
    fn of(block: Block) -> Ahead {
        Ahead {
            lines: vec![block.lines.into_iter()],
            end: block.end,
        }
    }

    fn put(&mut self, lines: Vec<Line>) {
        self.lines.push(lines.into_iter());
    }

    fn next(&mut self) -> Option<Line> {
        while let Some(lines) = self.lines.last_mut() {
            if let Some(line) = lines.next() {
                return Some(line);
            }
            self.lines.pop();
        }
        None
    }

    fn first(&self) -> Option<&Line> {
        self.rest().next()
    }

    fn rest(&self) -> impl Iterator<Item = &Line> {
        self.lines.iter().rev().flat_map(|lines| lines.as_slice())
    }
}

/// What a spine goes on with.
enum Next {
    Walk(Block),
    Done(End),
}

impl<'s> Forward<'_, 's> {
    /// Walk `block`, which is `depth` deep. Recursion goes as deep as bodies nest.
    fn block(&mut self, block: Block, depth: u32) -> R<Block> {
        let mark = self.known.mark();
        self.stretch = self.stretch.saturating_add(1);
        self.branches = self.branches.saturating_add(1);
        let around = std::mem::replace(&mut self.branch, self.branches);
        let mut out = Vec::with_capacity(block.lines.len());
        let mut ahead = Ahead::of(block);
        let end = loop {
            while let Some(line) = ahead.next() {
                match line {
                    Line::Let { bind, mut rhs } => {
                        rhs.rename(|l| self.known.name(l));
                        match self.called(bind, &rhs, depth)? {
                            Some(lines) => ahead.put(lines),
                            None => self.bind(bind, rhs, &mut out)?,
                        }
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
            | Atom::Closure { .. }) => rhs,
            Atom::Call { callee, args } => {
                let callee = self.by_name(callee);
                let (callee, args) = self.of_clone(callee, args)?;
                Atom::Call { callee, args }
            }
        };
        if let Atom::Local(of) = rhs {
            if self.cx.stands_for(of, bind.ty)? {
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
                self.made_in.set(bind.id, self.branch);
            }
            Atom::PrimOp {
                op: PrimOp::MakeTuple,
                args,
            } => {
                let made = Made::Built(Kind::Tuple, args.clone());
                self.known.make(bind.id, made);
                self.made_in.set(bind.id, self.branch);
            }
            Atom::PrimOp {
                op: PrimOp::MakeArray,
                args,
            } if args.len() <= LISTED => self.known.make(bind.id, Made::Listed(args.clone())),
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
                self.made_in.set(bind.id, self.branch);
            }
            Atom::PrimOp { op, args } => {
                if let (PrimOp::Not, [of]) = (*op, args.as_slice()) {
                    self.known.make(bind.id, Made::Not(*of));
                }
                if let (Some(at), [of]) = (At::of(*op), args.as_slice()) {
                    let (of, branch) = (*of, self.branch);
                    self.known.make(bind.id, Made::Part { of, at, branch });
                }
                if let Some(key) = self.known.key(*op, args, self.stretch) {
                    self.known.find(key, bind.id);
                }
            }
            Atom::Load(load) => {
                if let Some(key) = self.load_key(*load) {
                    self.known.find(key, bind.id);
                }
            }
            Atom::Closure { func_idx, captures } => {
                let made = Made::Closure {
                    func: *func_idx,
                    captures: captures.clone(),
                };
                self.known.make(bind.id, made);
            }
            Atom::Local(_) | Atom::Nil | Atom::Intrinsic { .. } | Atom::Call { .. } => {}
        }
        out.push(Line::Let { bind, rhs });
        Ok(())
    }

    /// The lines to walk in place of `let bind = rhs`, when that is a call of what may be
    /// put there.
    fn called(&mut self, bind: CoreBind, rhs: &Atom, depth: u32) -> R<Option<Vec<Line>>> {
        let Atom::Call { callee, args } = rhs else {
            return Ok(None);
        };
        // It may go in the body of a join.
        let room = DEEP.saturating_sub(depth.saturating_add(1));
        let put = match self.turn(*callee, args, bind.ty, room)? {
            Some(turn) => Some(turn),
            None => self.put_for(*callee, args, false, room),
        };
        let Some(put) = put.filter(|put| self.gives_way(put, *callee, args, room)) else {
            return Ok(None);
        };
        let to = self.cx.fresh_join()?;
        let (mut block, mut ways) = self.put(&put, *callee, args, bind.ty, Some((to, bind.id)))?;
        // A loop that starts with the array has one way on from there.
        if put.rule == Rule::Unrolled && block.lines.is_empty() {
            block = self.first_turn(block.end);
            ways = jumps(&block, to);
        }
        if let End::Jump { to: join, args } = &block.end
            && *join == to
            && ways == 1
        {
            // It is one spine.
            let [value] = args.as_slice() else {
                return Err(InternalLinkError::JumpArgs(to).into());
            };
            let rhs = Atom::Local(*value);
            block.lines.push(Line::Let { bind, rhs });
            return Ok(Some(block.lines));
        }
        Ok(Some(vec![Line::Join {
            id: to,
            params: vec![bind],
            body: Box::new(block),
        }]))
    }

    /// The turn of a loop to put in the place of a call of `callee` with `args`, nested no deeper
    /// than `room`. One of `args` is an array that is written out here and that nothing else reads.
    ///
    /// The elements are held by themselves then, and what the loop or its lambda never reads of what
    /// it is given ends before the next of that is worked out. So nobody may be able to tell when any
    /// of it ends. `ty` is the type of what the loop gives. A value that it is given may have that
    /// type too, and its own say less.
    fn turn(&mut self, callee: Callee, args: &[LocalId], ty: RTy, room: u32) -> R<Option<Put<'s>>> {
        let (Callee::Known(f), Some(host)) = (callee, &self.cx.host) else {
            return Ok(None);
        };
        let Some(walk) = host.walk(f) else {
            return Ok(None);
        };
        let array = args.get(walk.at).filter(|l| self.uses.all(**l) == 1);
        let Some((array, elems)) = array.and_then(|l| Some((*l, self.known.listed(*l)?))) else {
            return Ok(None);
        };
        let called = host.turns(f).map_or(&[][..], |turns| &turns.params);
        let called = args.iter().zip(called).filter_map(|(l, calls)| {
            let (lambda, _) = self.known.closure(*l)?;
            Some((*l, lambda, calls.as_ref()?.times))
        });
        let called: Vec<(LocalId, FuncIdx, u32)> = called.collect();
        if !called.iter().all(|(l, ..)| self.may_go_on(host, *l, DEPTH)) {
            return Ok(None);
        }
        let lambdas: Vec<_> = called.iter().map(|(_, f, times)| (*f, *times)).collect();
        let Some(turn) = host.turn(f, (array, elems.len()), &lambdas, room) else {
            return Ok(None);
        };
        let mut held = elems.to_vec();
        for (i, l) in args.iter().enumerate() {
            let by_result = walk.like_result.contains(&i) && self.cx.is_quiet(ty)?;
            if i != walk.at && !by_result {
                held.push(*l);
            }
        }
        if !self.end_quietly(held)? {
            return Ok(None);
        }
        Ok(self.goes_ahead().then_some(turn))
    }

    /// Whether the lambda `l`, which is made here, can be put where something goes on behind it, by
    /// what it calls last ([`Self::gives_way`]). A clone of the loop has it in it all the same.
    fn may_go_on(&self, host: &Host<'_>, l: LocalId, depth: usize) -> bool {
        let Some((f, captures)) = self.known.closure(l) else {
            return false;
        };
        let Some(depth) = depth.checked_sub(1) else {
            return false;
        };
        captures.is_empty()
            || host.last(f).iter().all(|last| match last {
                Last::Capture(i) => {
                    let at = usize::try_from(i.0).ok();
                    let of = at.and_then(|at| captures.get(at));
                    of.is_some_and(|l| self.may_go_on(host, *l, depth))
                }
                Last::Param(..) | Last::Other => false,
            })
    }

    /// Whether nobody can tell when each of `held` ends. A lambda that is made here ends as what it
    /// captured does.
    fn end_quietly(&mut self, held: Vec<LocalId>) -> R<bool> {
        let mut seen = BTreeSet::new();
        let mut work = held;
        while let Some(l) = work.pop() {
            if !seen.insert(l) {
                continue;
            }
            match self.known.closure(l) {
                Some((_, captures)) => work.extend(captures),
                None if self.cx.ends_quietly(l)? => {}
                None => return Ok(false),
            }
        }
        Ok(true)
    }

    /// `end`, or the one way on from it when it is a probe of an array that is written out here.
    fn first_turn(&mut self, end: End) -> Block {
        let lines = Vec::new();
        let End::Probe {
            op,
            args,
            binds,
            hit,
            miss,
        } = end
        else {
            return Block { lines, end };
        };
        if let Some(elems) = self.written_out(op, &args) {
            return self.uncons(&elems, binds, *hit, *miss);
        }
        let end = End::Probe {
            op,
            args,
            binds,
            hit,
            miss,
        };
        Block { lines, end }
    }

    /// The elements of the array that a probe takes the first off, when it is one of a loop that is
    /// unrolled here.
    fn written_out(&self, op: ProbeOp, args: &[LocalId]) -> Option<Vec<LocalId>> {
        let array = args.first().filter(|_| op == ProbeOp::ArrayUncons)?;
        let elems = self.known.listed(*array)?;
        let host = self.cx.host.as_ref()?;
        host.is_unrolling(*array).then(|| elems.to_vec())
    }

    /// What is done where the first of `elems` is taken off their array, which is not there any
    /// more then. Where there is none, that is a `miss`.
    fn uncons(
        &mut self,
        elems: &[LocalId],
        binds: Vec<Option<CoreBind>>,
        mut hit: Block,
        miss: Block,
    ) -> Block {
        self.cx.count(Rule::KnownArray);
        elems.iter().for_each(|l| self.uses.lose(*l));
        let Some((first, rest)) = elems.split_first() else {
            return miss;
        };
        let mut binds = binds.into_iter();
        let first = binds.next().flatten().map(|bind| Line::Let {
            bind,
            rhs: Atom::Local(*first),
        });
        let rest = binds.next().flatten().map(|bind| {
            rest.iter().for_each(|l| self.uses.gain(*l, 1));
            if let Some(host) = &mut self.cx.host {
                host.goes_round(bind.id);
            }
            Line::Let {
                bind,
                rhs: Atom::prim(PrimOp::MakeArray, rest.to_vec()),
            }
        });
        hit.lines.splice(0..0, first.into_iter().chain(rest));
        hit
    }

    /// What to put in the place of a call of `callee` with `args`, nested no deeper than
    /// `room`.
    fn put_for(&self, callee: Callee, args: &[LocalId], last: bool, room: u32) -> Option<Put<'s>> {
        let host = self.cx.host.as_ref()?;
        match callee {
            Callee::Known(f) => {
                let handed = args.iter().any(|l| self.known.closure(*l).is_some());
                host.call(f, handed, last, room)
            }
            Callee::Local(l) => {
                let (f, _) = self.known.closure(l)?;
                host.lambda(f, self.uses.all(l) == 1, room)
            }
            Callee::Self_ => None,
        }
    }

    /// Whether `put` may go on behind what it calls last. A frame that calls a value last
    /// gives way to the one of what it calls, and one that goes on is there until that is
    /// over, with all that it holds. What is not known may come back here, again and again.
    /// So each has to be known here, and be put there too or be called by name.
    fn gives_way(&self, put: &Put<'s>, callee: Callee, args: &[LocalId], room: u32) -> bool {
        let Some(host) = &self.cx.host else {
            return false;
        };
        let captures = callee.local().and_then(|l| self.known.closure(l));
        let captures = captures.map_or(&[][..], |(_, all)| all);
        put.last.iter().all(|last| {
            let (l, reads) = match last {
                Last::Param(i, reads) => (args.get(*i), *reads),
                Last::Capture(i) => {
                    let at = usize::try_from(i.0).ok();
                    (at.and_then(|at| captures.get(at)), 0)
                }
                Last::Other => (None, 0),
            };
            let known = l.and_then(|l| Some((l, self.known.closure(*l)?)));
            known.is_some_and(|(l, (f, holds))| {
                let once = reads == 1 && self.uses.all(*l) == 1;
                holds.is_empty() || host.lambda_in(put, f, once, room)
            })
        })
    }

    /// The body that `put` is of, with `args` in place of its parameters, and how many ways
    /// through it give a value of type `ty`. It goes on with `to`, unless it is called last, and
    /// with that is what the call binds.
    fn put(
        &mut self,
        put: &Put<'s>,
        callee: Callee,
        args: &[LocalId],
        ty: RTy,
        to: Option<(JoinId, LocalId)>,
    ) -> R<(Block, u32)> {
        self.cx.count(put.rule);
        let closure = callee.local();
        let captures = closure.and_then(|l| self.known.closure(l));
        let captures = captures.map(|(_, all)| all.to_vec()).unwrap_or_default();
        closure.iter().chain(args).for_each(|l| self.uses.lose(*l));
        let within = to.and_then(|(_, bind)| self.cx.within.get(&bind));
        let within = within.cloned().unwrap_or_default();
        let counts = put.counts().map(|f| self.level(put, f, args));
        let counts = counts.transpose()?;
        let call = Call {
            args,
            captures: &captures,
            ty,
            within: &within,
            counts,
            itself: put.itself(),
        };
        if let Some(host) = &mut self.cx.host {
            host.put(put);
        }
        let (block, copied) = copy(
            self.cx,
            &mut self.uses,
            put.body,
            call,
            to.map(|(to, _)| to),
        )?;
        for (join, height) in copied.heights {
            self.heights.set(join, height);
        }
        for join in copied.branched_to {
            self.branched_to.set(join, true);
        }
        Ok((block, copied.ways))
    }

    /// The function `f`, which `put` is of, as a trace names it.
    fn level(&mut self, put: &Put<'s>, f: FuncIdx, args: &[LocalId]) -> R<Level<Arc<CloneKey>>> {
        if put.rule != Rule::Unrolled {
            return Ok(Level::Func(f));
        }
        let handed = self.handed(f, args)?;
        let host = self.cx.host.as_ref();
        Ok(host.map_or(Level::Func(f), |host| host.called(f, &handed)))
    }

    /// `callee`, by its name where it is the closure of a function that captures nothing.
    fn by_name(&mut self, callee: Callee) -> Callee {
        let Callee::Local(l) = callee else {
            return callee;
        };
        let (Some((f, [])), Some(host)) = (self.known.closure(l), &mut self.cx.host) else {
            return callee;
        };
        host.named(f);
        self.cx.count(Rule::ByName);
        self.uses.lose(l);
        Callee::Known(f)
    }

    /// A call of `callee` with `args`, or one of a clone of it that has the lambdas in it that
    /// are in `args` and are made here.
    fn of_clone(&mut self, callee: Callee, args: Vec<LocalId>) -> R<(Callee, Vec<LocalId>)> {
        let Callee::Known(f) = callee else {
            return Ok((callee, args));
        };
        let handed = self.handed(f, &args)?;
        let pool = self.cx.around.pool;
        let Some(host) = self.cx.host.as_mut().filter(|_| !handed.is_empty()) else {
            return Ok((callee, args));
        };
        let Some(clone) = host.clone_of(pool, f, &handed)? else {
            return Ok((callee, args));
        };
        let held = |l: LocalId, i: &usize| self.known.closure(l)?.1.get(*i).copied();
        let takes = clone.takes.iter().map(|(i, path)| {
            let mut path = path.iter();
            path.try_fold(*args.get(*i)?, held)
        });
        let Some(takes) = takes.collect::<Option<Vec<LocalId>>>() else {
            return Ok((callee, args));
        };
        args.iter().for_each(|l| self.uses.lose(*l));
        takes.iter().for_each(|l| self.uses.gain(*l, 1));
        self.cx.count(Rule::Clone);
        Ok((Callee::Known(clone.func), takes))
    }

    /// The lambdas in `args` that are made here and that a clone of `f` may have in it, with the
    /// places they are in.
    fn handed(&mut self, f: FuncIdx, args: &[LocalId]) -> R<Vec<(usize, Shape)>> {
        let turns = self.cx.host.as_ref().and_then(|host| host.turns(f));
        let called = turns.map_or(&[][..], |turns| &turns.params);
        let params = args.iter().enumerate().zip(called);
        let mut left = LAMBDAS;
        let mut handed = Vec::new();
        for ((i, l), _) in params.filter(|(_, calls)| calls.is_some()) {
            let Some(mut shape) = self.shape(*l, DEPTH, &mut left) else {
                continue;
            };
            if shape.depth() > DEPTH_SEEN && !self.goes_deep(*l)? {
                shape = shape.cut(DEPTH_SEEN);
            }
            handed.push((i, shape));
        }
        Ok(handed)
    }

    fn goes_ahead(&mut self) -> bool {
        self.cx.host.as_mut().is_some_and(Host::goes_ahead)
    }

    /// Whether a clone is for all the lambdas that are deep in the lambda `l`.
    fn goes_deep(&mut self, l: LocalId) -> R<bool> {
        let may = self.cx.host.as_ref().is_some_and(Host::may_go_deep);
        Ok(may && self.runs_quietly(l)? && self.goes_ahead())
    }

    /// Whether nobody can tell when anything ends that the lambda `l` captured or is called with, or
    /// that one of those that it captured is.
    fn runs_quietly(&mut self, l: LocalId) -> R<bool> {
        let pool = self.cx.around.pool;
        let mut seen = BTreeSet::new();
        let mut work = vec![l];
        while let Some(l) = work.pop() {
            let Some((_, captures)) = self.known.closure(l).filter(|_| seen.insert(l)) else {
                continue;
            };
            work.extend(captures);
            let ty = self.cx.ty(l)?;
            let params = pool.fun_params(ty).map_err(InternalLinkError::from)?;
            let ret = pool.fun_ret(ty).map_err(InternalLinkError::from)?;
            for ty in params.iter().copied().chain(ret) {
                if !self.cx.is_quiet(ty)? {
                    return Ok(false);
                }
            }
        }
        self.end_quietly(vec![l])
    }

    /// What is known of `l`, when it is a lambda that a clone may have in it. There may be so many
    /// `left` in all.
    fn shape(&self, l: LocalId, depth: usize, left: &mut usize) -> Option<Shape> {
        let depth = depth.checked_sub(1)?;
        let (func, captures) = self.known.closure(l)?;
        if !self.cx.host.as_ref()?.in_clone(func) {
            return None;
        }
        *left = left.checked_sub(1)?;
        let captures = captures
            .iter()
            .map(|l| self.shape(*l, depth, left))
            .collect();
        Some(Shape { func, captures })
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
            if !self.known.is_apart(*of) {
                // What is made in front of the branch, and is only read in parts, may be
                // made for nothing but this.
                let here = self.made_in.get(*of) == Some(&self.branch);
                let there = here || !self.uses.only_parts(*of);
                self.taken(part, at, *of, there);
            }
            return Ok(Atom::Local(part));
        }
        if let (PrimOp::Not, [of]) = (op, args.as_slice())
            && let Some(b) = self.known.bool(*of)
        {
            self.cx.count(Rule::KnownBool);
            return Ok(Atom::Bool(!b));
        }
        if let Some(key) = self.known.key(op, &args, self.stretch)
            && let Some(same) = self.same(key, bind.ty)?
        {
            if let Some(b) = self.known.bool(same) {
                self.cx.count(Rule::KnownBool);
                return Ok(Atom::Bool(b));
            }
            // A comparison is one instruction with the branch on it, where nothing
            // else reads it.
            if !is_comparison(op) {
                self.cx.count(match key {
                    Key::Int(..) => Rule::Sum,
                    Key::Capture(_) | Key::Global(_) | Key::One(..) | Key::Two(..) => Rule::Common,
                });
                if let (Some(at), [of]) = (At::of(op), args.as_slice()) {
                    self.taken(same, at, *of, true);
                }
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
            && let Some(of) = self.rebuilt(&args, At::Elem)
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
        Ok(self.cx.stands_for(same, ty)?.then_some(same))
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
            (Load::Global(slot), Body::Function | Body::Settled) => Some(Key::Global(slot)),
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
        if let Some(of) = self.rebuilt(&fields, At::Field) {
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
    /// in this branch, or to be known where they were: a way that does not make the value
    /// again is better off when the first is taken apart.
    fn rebuilt(&self, parts: &[LocalId], at: impl Fn(u16) -> At) -> Option<LocalId> {
        let (first, _) = parts.split_first()?;
        let of = self.read_of(*first, at(0)).into_iter().flatten();
        let mut of = of.map(|taken| taken.of);
        of.find(|of| {
            let mut there = false;
            let mut all = (0..=u16::MAX).zip(parts);
            let all = all.all(|(i, part)| {
                let read = self.read_of(*part, at(i)).into_iter().flatten();
                let mut read = read.filter(|taken| taken.of == *of).peekable();
                let found = read.peek().is_some();
                there |= read.any(|taken| taken.there);
                found
            });
            all && there
        })
    }

    /// The values that `part` was read of in this branch as their part `at`: the one it was
    /// read of here, and the one that has it by what is known.
    fn read_of(&self, part: LocalId, at: At) -> [Option<Taken>; 2] {
        let read = match self.known.made(part) {
            Some(Made::Part {
                of,
                at: read,
                branch,
            }) => (*read == at).then_some(Taken {
                of: *of,
                branch: *branch,
                there: true,
            }),
            Some(
                Made::Bool(_)
                | Made::Not(_)
                | Made::Const(_)
                | Made::Built(..)
                | Made::Listed(_)
                | Made::Update { .. }
                | Made::Closure { .. },
            )
            | None => None,
        };
        let known = self.taken.get(&(part, at)).copied();
        [read, known].map(|of| of.filter(|taken| taken.branch == self.branch))
    }

    /// Note that `part` took the place of a read of the part `at` of `of`, which is `there`
    /// whether or not it is taken for what is made of its parts.
    fn taken(&mut self, part: LocalId, at: At, of: LocalId, there: bool) {
        let branch = self.branch;
        self.taken.insert((part, at), Taken { of, branch, there });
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
                | Made::Listed(_)
                | Made::Update { .. }
                | Made::Bool(_)
                | Made::Not(_)
                | Made::Const(_)
                | Made::Closure { .. }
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

    /// Put the constants that are between `join` and a branch on what it gives in front of it,
    /// so that the branch is what it goes on with. A default that a function is called with
    /// is one, when the function has been put here.
    fn constants_in_front(
        &mut self,
        join: &Join,
        ahead: &mut Ahead,
        out: &mut Vec<Line>,
        depth: u32,
    ) -> R<()> {
        let between = ahead.rest().take_while(|line| is_constant(line)).count();
        let branches = match ahead.rest().nth(between) {
            Some(Line::Join { id, body, .. }) => self.belongs(join, *id, body, depth),
            Some(Line::Let { .. } | Line::SetGlobal { .. }) => false,
            None => match &ahead.end {
                End::If { cond: on, .. } | End::Switch { scrut: on, .. } => {
                    join.params.iter().any(|p| p.id == *on)
                }
                End::Ret(_)
                | End::TailCall { .. }
                | End::Jump { .. }
                | End::Probe { .. }
                | End::NoArm => false,
            },
        };
        if between == 0 || !branches {
            return Ok(());
        }
        for _ in 0..between {
            if let Some(Line::Let { bind, rhs }) = ahead.next() {
                self.bind(bind, rhs, out)?;
            }
        }
        self.cx.count(Rule::Moved);
        Ok(())
    }

    /// Walk a join. What it goes on with is `ahead`.
    fn join(&mut self, join: Join, ahead: &mut Ahead, out: &mut Vec<Line>, depth: u32) -> R<()> {
        self.constants_in_front(&join, ahead, out, depth)?;
        // Where that is the body of another join, and only that branches on what this one
        // gives, this one belongs in there.
        if let Some(Line::Join { id, body, .. }) = ahead.first()
            && self.belongs(&join, *id, body, depth)
            && let Some(Line::Join {
                id: around,
                params,
                mut body,
            }) = ahead.next()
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
                    self.enter(&way)?;
                    let mut arm = self.block(arm, depth)?;
                    arm.lines.insert(0, way.line(inner));
                    inner = Box::new(arm);
                }
                *ahead = Ahead::of(arm);
                last
            }
        };
        self.enter(&last)?;
        self.stretch = self.stretch.saturating_add(1);
        out.push(last.line(inner));
        Ok(())
    }

    /// What the join `id` with `params` goes on with. A branch on one of them is taken out of
    /// `ahead`.
    fn onward(&self, id: JoinId, params: &[CoreBind], ahead: &mut Ahead) -> Onward {
        if ahead.first().is_some() {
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
    fn enter(&mut self, way: &Way) -> R<()> {
        for (param, own) in &way.others {
            self.known.call(*param, own.id);
        }
        let parts = way.parts.iter().map(|(at, bind)| (*at, bind.id));
        self.known.say(way.of, Said::Parts(parts.collect()));
        Ok(())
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
            Some(part) if self.cx.stands_for(part, ty)? => {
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
                let room = DEEP.saturating_sub(depth);
                if let Some(put) = self.put_for(callee, &args, true, room) {
                    let ty = self.cx.ret;
                    let (block, _) = self.put(&put, callee, &args, ty, None)?;
                    return Ok(Next::Walk(block));
                }
                let callee = self.by_name(callee);
                let (callee, args) = self.of_clone(callee, args)?;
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
                if let Some(elems) = self.written_out(op, &args) {
                    let block = self.uncons(&elems, binds, *hit, *miss);
                    return Ok(Next::Walk(block));
                }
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
        if let Some(c) = self.known.constant(scrut)
            && let Some(value) = self.cx.consts.get(c)
            && let Some(arm) = arm_for_constant(&mut cases, default.as_deref_mut(), c, value)
        {
            self.cx.count(Rule::KnownVariant);
            return Ok(Next::Walk(arm.take()));
        }
        if let Some(i) = self.int_arm(scrut, &cases, default.is_some())
            && self.parts_quietly(&cases, default.as_deref(), i)?
        {
            let mut arms = cases.arms_mut();
            arms.extend(default.as_deref_mut());
            if let Some(arm) = arms.get_mut(i) {
                self.cx.count(Rule::KnownVariant);
                return Ok(Next::Walk(arm.take()));
            }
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

    /// Which arm of a switch on the Int `scrut` is taken, the default being the last, when that is
    /// known.
    fn int_arm(&self, scrut: LocalId, cases: &Cases<Block>, default: bool) -> Option<usize> {
        let Cases::Int(arms) = cases else {
            return None;
        };
        let last = default.then_some(arms.len());
        if let Some(n) = self.known.int(scrut) {
            return arms.iter().position(|(keys, _)| keys.contains(&n)).or(last);
        }
        let none_of = self.known.none_of(scrut);
        let mut keys = arms.iter().flat_map(|(keys, _)| keys);
        last.filter(|_| !none_of.is_empty() && keys.all(|key| none_of.contains(key)))
    }

    /// Whether nobody can tell when anything ends that the arms read but for the one at `taken`.
    fn parts_quietly(
        &mut self,
        cases: &Cases<Block>,
        default: Option<&Block>,
        taken: usize,
    ) -> R<bool> {
        let arms = cases.arms().into_iter().chain(default).enumerate();
        let mut read = BTreeSet::new();
        for (_, arm) in arms.filter(|(i, _)| *i != taken) {
            reads_of(arm, &mut read);
        }
        for l in read {
            if !self.cx.ends_quietly(self.known.name(l))? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// [`Self::says`], of Ints.
    fn says_int(&self, scrut: LocalId, arms: &[(Vec<i64>, Block)], default: bool) -> Vec<Case> {
        let says = arms.iter().map(|(keys, _)| match keys.as_slice() {
            [n] => Case::Int(*n),
            _ => Case::Anything,
        });
        let mut says: Vec<Case> = says.collect();
        if default {
            let named = arms.iter().flat_map(|(keys, _)| keys);
            let mut all = self.known.none_of(scrut).to_vec();
            all.extend(named);
            says.push(match all.len() > FEW {
                true => Case::Anything,
                false => Case::NoneOf(all),
            });
        }
        says
    }

    /// What each case says of its value, which is `scrut`, and last what there being no
    /// case for it says, when something is done then.
    fn says(&self, scrut: LocalId, cases: &Cases<Block>, default: bool) -> Vec<Case> {
        let (ty, arms) = match cases {
            Cases::Variant { ty, arms } => (ty, arms),
            Cases::Int(arms) if self.cx.body == Body::Settled => {
                return self.says_int(scrut, arms, default);
            }
            Cases::Int(_) | Cases::Float(_) | Cases::Text(_) => {
                let all = cases.arms().len().saturating_add(usize::from(default));
                return vec![Case::Anything; all];
            }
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
    /// It is this Int.
    Int(i64),
    /// It is an Int, and none of these.
    NoneOf(Vec<i64>),
}

impl Case {
    fn possible(&self) -> bool {
        match self {
            Case::Anything | Case::Int(_) | Case::NoneOf(_) => true,
            Case::Among(_, all) => !all.is_empty(),
        }
    }

    fn said(&self) -> Option<Said> {
        match self {
            Case::Anything => None,
            Case::Int(n) => Some(Said::Int(*n)),
            Case::NoneOf(all) => Some(Said::NoneOf(all.clone())),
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

/// Put every local that `block` reads in `read`.
fn reads_of(block: &Block, read: &mut BTreeSet<LocalId>) {
    let mut work = vec![block];
    while let Some(block) = work.pop() {
        for line in &block.lines {
            match line {
                Line::Let { rhs, .. } => rhs.for_each_operand(|l| {
                    read.insert(l);
                }),
                Line::SetGlobal { value, .. } => {
                    read.insert(*value);
                }
                Line::Join { body, .. } => work.push(body),
            }
        }
        match &block.end {
            End::Ret(l) => {
                read.insert(*l);
            }
            End::TailCall { callee, args } => {
                read.extend(callee.local());
                read.extend(args);
            }
            End::Jump { args, .. } => read.extend(args),
            End::If { cond, then, els } => {
                read.insert(*cond);
                work.extend([&**then, &**els]);
            }
            End::Probe {
                args, hit, miss, ..
            } => {
                read.extend(args);
                work.extend([&**hit, &**miss]);
            }
            End::Switch {
                scrut,
                cases,
                default,
            } => {
                read.insert(*scrut);
                work.extend(cases.arms());
                work.extend(default.as_deref());
            }
            End::NoArm => {}
        }
    }
}

/// How many jumps to `to` there are in `block`.
fn jumps(block: &Block, to: JoinId) -> u32 {
    let mut jumps = 0u32;
    let mut work = vec![block];
    while let Some(block) = work.pop() {
        for line in &block.lines {
            match line {
                Line::Join { body, .. } => work.push(body),
                Line::Let { .. } | Line::SetGlobal { .. } => {}
            }
        }
        match &block.end {
            End::Jump { to: join, .. } => jumps = jumps.saturating_add(u32::from(*join == to)),
            End::If {
                then: a, els: b, ..
            }
            | End::Probe {
                hit: a, miss: b, ..
            } => work.extend([&**a, &**b]),
            End::Switch { cases, default, .. } => {
                work.extend(cases.arms());
                work.extend(default.as_deref());
            }
            End::Ret(_) | End::TailCall { .. } | End::NoArm => {}
        }
    }
    jumps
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

fn is_constant(line: &Line) -> bool {
    matches!(
        line,
        Line::Let {
            rhs: Atom::Const(_) | Atom::Nil | Atom::Bool(_),
            ..
        }
    )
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

/// The arm that a switch takes for the constant `c`, which is `value`, when it has one.
fn arm_for_constant<'e, E>(
    cases: &'e mut Cases<E>,
    default: Option<&'e mut E>,
    c: ConstId,
    value: &Const,
) -> Option<&'e mut E> {
    fn find<K, E>(arms: &mut [(Vec<K>, E)], is: impl Fn(&K) -> bool) -> Option<&mut E> {
        let of = arms.iter_mut().find(|(keys, _)| keys.iter().any(&is));
        of.map(|(_, arm)| arm)
    }
    let found = match (cases, value) {
        (Cases::Int(arms), Const::Int(n)) => find(arms, |k| k == n),
        (Cases::Float(arms), Const::Float(x)) => find(arms, |k| *k == FloatKey::new(*x)),
        (Cases::Text(arms), Const::String(_)) => find(arms, |k| *k == c),
        (
            Cases::Variant { .. } | Cases::Int(_) | Cases::Float(_) | Cases::Text(_),
            Const::Int(_) | Const::Float(_) | Const::String(_) | Const::Binary { .. },
        ) => return None,
    };
    found.or(default)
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
