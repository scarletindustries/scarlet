//! Which functions of a program call or make which, and how often.

use std::collections::{BTreeMap, BTreeSet};

use scarlet_ir::core_ir::{CaptureIdx, FuncIdx, Load, LocalId, ProbeOp};
use scarlet_ir::rty::RTy;
use scarlet_ir::tivec::Idx;

use crate::{Atom, Callee, CoreExpr, CoreFn};

/// Of a body that is compiled: what it calls and makes, and how large it is.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Outline {
    /// What it names, in a call or in a closure.
    pub names: BTreeMap<FuncIdx, Naming>,
    /// Whether it calls itself or reads the closure that it runs as.
    pub itself: bool,
    /// Whether it does so and goes on.
    pub itself_deep: bool,
    pub size: Size,
    /// The values that it calls last.
    pub last: Vec<Last>,
    /// Whether the VM does not run it yet, and stops when it is called.
    pub stops: bool,
    /// Whether it calls one of its parameters.
    pub calls_param: bool,
    /// Whether it takes the first element off one.
    pub walks_param: bool,
    /// The type of each capture that it reads.
    pub captures: Vec<(CaptureIdx, RTy)>,
    /// What it hands to the functions that it calls.
    pub hands: Vec<Hands>,
}

/// A function is handed a parameter of the function that calls it, or a closure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Hands {
    pub to: FuncIdx,
    /// Which of its parameters that is for.
    pub at: usize,
    /// The function of the closure, when that is what it is.
    pub closure: Option<FuncIdx>,
    /// The parameters that it is or holds.
    pub params: Vec<usize>,
}

/// A value that a function calls last.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Last {
    /// The parameter with this number, which it reads so often in all.
    Param(usize, u32),
    Capture(CaptureIdx),
    /// Any other.
    Other,
}

/// How a function names another.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Naming {
    pub times: u32,
    /// How often the branches around the last place that it does halve what comes there. A
    /// branch between two does once, and one between eight does three times.
    pub halves: u32,
    /// Whether it makes a closure of it.
    pub made: bool,
}

impl Naming {
    fn note(&mut self, halves: u32) {
        self.times = self.times.saturating_add(1);
        self.halves = halves;
    }
}

/// How large a body is.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Size {
    /// How many lines do something, and how many ends there are. What gives a value that
    /// is there, like a constant, does nothing.
    pub nodes: u32,
    /// How deep branches and the bodies of joins nest.
    pub height: u32,
}

/// The size of a swap but for its two ends. It is that of the two reads and the two writes that it is, so
/// a function with one is put in others as often as one that has those.
const SWAP: Size = Size {
    nodes: 8,
    height: 4,
};

impl Size {
    /// The same with so many nodes more.
    pub(crate) fn with(self, nodes: u32) -> Size {
        let nodes = self.nodes.saturating_add(nodes);
        Size { nodes, ..self }
    }
}

impl Outline {
    pub(crate) fn of(f: &CoreFn) -> Outline {
        let mut out = Outline::default();
        let mut called = Vec::new();
        let param = |l: LocalId| f.params.iter().position(|p| p.id == l);
        let is_param = |l: LocalId| param(l).is_some();
        let mut closures = BTreeMap::new();
        let mut work = vec![(&f.body, 0u32, 0u32)];
        while let Some((e, depth, halves)) = work.pop() {
            out.size.height = out.size.height.max(depth);
            let inner = depth.saturating_add(1);
            let mut node = 1;
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    node = u32::from(out.line(rhs, halves));
                    match rhs {
                        Atom::Load(Load::Capture(i)) => out.captures.push((*i, bind.ty)),
                        Atom::Call { callee, args } => {
                            out.calls_param |= callee.local().is_some_and(is_param);
                            out.hand(*callee, args, &closures, param);
                        }
                        Atom::Closure { func_idx, captures } => {
                            let params = captures.iter().filter_map(|l| param(*l)).collect();
                            closures.insert(bind.id, (*func_idx, params));
                        }
                        Atom::Load(Load::Global(_) | Load::SelfClosure)
                        | Atom::Local(_)
                        | Atom::Const(_)
                        | Atom::Nil
                        | Atom::Bool(_)
                        | Atom::Ctor { .. }
                        | Atom::Update { .. }
                        | Atom::PrimOp { .. }
                        | Atom::Intrinsic { .. } => {}
                    }
                    work.push((body, depth, halves));
                }
                CoreExpr::LetParts {
                    callee, args, body, ..
                } => {
                    out.callee(*callee, halves);
                    out.calls_param |= callee.local().is_some_and(is_param);
                    out.hand(*callee, args, &closures, param);
                    work.push((body, depth, halves));
                }
                CoreExpr::SetGlobal { body, .. } => work.push((body, depth, halves)),
                CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
                CoreExpr::Join { cont, body, .. } => {
                    node = 0;
                    work.push((cont, depth, halves));
                    work.push((body, inner, halves));
                }
                CoreExpr::Switch { cases, default, .. } => {
                    let mut all = cases.arms();
                    all.extend(default.as_deref());
                    let halves = halves.saturating_add(all.len().next_power_of_two().ilog2());
                    work.extend(all.into_iter().map(|arm| (arm, inner, halves)));
                }
                CoreExpr::If {
                    then: a, els: b, ..
                }
                | CoreExpr::Probe {
                    hit: a, miss: b, ..
                } => {
                    if let CoreExpr::Probe { op, args, .. } = e {
                        if *op == ProbeOp::ArraySwap {
                            node = SWAP.nodes;
                            let deepest = depth.saturating_add(SWAP.height);
                            out.size.height = out.size.height.max(deepest);
                        }
                        let walks = *op == ProbeOp::ArrayUncons;
                        out.walks_param |= walks && args.iter().any(|l| is_param(*l));
                    }
                    let halves = halves.saturating_add(1);
                    work.extend([(&**a, inner, halves), (&**b, inner, halves)]);
                }
                CoreExpr::TailCall { callee, args } => {
                    out.hand(*callee, args, &closures, param);
                    out.callee(*callee, halves);
                    out.calls_param |= callee.local().is_some_and(is_param);
                    called.extend(callee.local());
                }
                CoreExpr::Ret(_) | CoreExpr::RetParts(_) | CoreExpr::Jump { .. } => {}
                CoreExpr::NoArm => node = 0,
            }
            out.size.nodes = out.size.nodes.saturating_add(node);
        }
        if !called.is_empty() {
            let reads = Reads::of(f);
            let last = called.iter().map(|l| match reads.captures.get(l) {
                Some(i) => Last::Capture(*i),
                None => match f.params.iter().position(|p| p.id == *l) {
                    Some(i) => Last::Param(i, reads.times.get(l).copied().unwrap_or(0)),
                    None => Last::Other,
                },
            });
            out.last = last.collect();
        }
        out
    }

    /// Note what a line names, and say whether it does something.
    fn line(&mut self, rhs: &Atom, halves: u32) -> bool {
        match rhs {
            Atom::Local(_) | Atom::Const(_) | Atom::Nil | Atom::Bool(_) => false,
            Atom::Load(Load::Global(_)) => false,
            Atom::Load(Load::SelfClosure) => {
                self.callee(Callee::Self_, halves);
                self.itself_deep = true;
                true
            }
            Atom::Closure { func_idx, .. } => {
                self.callee(Callee::Known(*func_idx), halves);
                self.names.entry(*func_idx).or_default().made = true;
                true
            }
            Atom::Call { callee, .. } => {
                self.callee(*callee, halves);
                self.itself_deep |= *callee == Callee::Self_;
                true
            }
            Atom::Intrinsic { intrinsic, .. } => {
                self.stops |= !intrinsic.runs();
                true
            }
            Atom::Load(Load::Capture(_))
            | Atom::Ctor { .. }
            | Atom::Update { .. }
            | Atom::PrimOp { .. } => true,
        }
    }

    /// Note which of `args` `callee` is handed. `param` says which parameter a local is.
    fn hand(
        &mut self,
        callee: Callee,
        args: &[LocalId],
        closures: &BTreeMap<LocalId, (FuncIdx, Vec<usize>)>,
        param: impl Fn(LocalId) -> Option<usize>,
    ) {
        let Callee::Known(to) = callee else {
            return;
        };
        for (at, l) in args.iter().enumerate() {
            let (closure, params) = match (closures.get(l), param(*l)) {
                (Some((f, params)), _) => (Some(*f), params.clone()),
                (None, Some(param)) => (None, vec![param]),
                (None, None) => continue,
            };
            self.hands.push(Hands {
                to,
                at,
                closure,
                params,
            });
        }
    }

    fn callee(&mut self, callee: Callee, halves: u32) {
        match callee {
            Callee::Known(f) => self.names.entry(f).or_default().note(halves),
            Callee::Self_ => self.itself = true,
            Callee::Local(_) => {}
        }
    }
}

/// How often a function reads each local, and the captures that it loads.
#[derive(Default)]
struct Reads {
    times: BTreeMap<LocalId, u32>,
    captures: BTreeMap<LocalId, CaptureIdx>,
}

impl Reads {
    fn of(f: &CoreFn) -> Reads {
        let mut out = Reads::default();
        let mut work = vec![&f.body];
        while let Some(e) = work.pop() {
            let mut read = |l: LocalId| {
                let n = out.times.entry(l).or_default();
                *n = n.saturating_add(1);
            };
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    rhs.for_each_operand(read);
                    if let Atom::Load(Load::Capture(i)) = rhs {
                        out.captures.insert(bind.id, *i);
                    }
                    work.push(body);
                }
                CoreExpr::LetParts {
                    callee, args, body, ..
                } => {
                    callee.local().iter().chain(args).for_each(|l| read(*l));
                    work.push(body);
                }
                CoreExpr::SetGlobal { value, body, .. } => {
                    read(*value);
                    work.push(body);
                }
                CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
                CoreExpr::Join { cont, body, .. } => work.extend([&**cont, &**body]),
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default,
                } => {
                    read(*scrut);
                    work.extend(cases.arms());
                    work.extend(default.as_deref());
                }
                CoreExpr::If { cond, then, els } => {
                    read(*cond);
                    work.extend([&**then, &**els]);
                }
                CoreExpr::Probe {
                    args, hit, miss, ..
                } => {
                    args.iter().for_each(|l| read(*l));
                    work.extend([&**hit, &**miss]);
                }
                CoreExpr::Ret(value) => read(*value),
                CoreExpr::RetParts(values) => values.iter().for_each(|l| read(*l)),
                CoreExpr::TailCall { callee, args } => {
                    callee.local().iter().chain(args).for_each(|l| read(*l));
                }
                CoreExpr::Jump { args, .. } => args.iter().for_each(|l| read(*l)),
                CoreExpr::NoArm => {}
            }
        }
        out
    }
}

/// What is known of a function from where the program starts.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Place {
    /// The cycle that it is in, as one of the functions of it, when calling it may come to call it
    /// again by what names what. What is done with a closure is not followed, so a lambda that calls the
    /// function that it is made in is in one too.
    pub cycle: Option<FuncIdx>,
    /// Whether it is and no other function is in one with it.
    pub alone: bool,
    /// The ring that it is in, when others are in a cycle with it and all of them only call each
    /// other.
    pub ring: Option<Ring>,
    /// The one function that names it, when that is all that names it and it does once.
    pub only_in: Option<FuncIdx>,
}

impl Place {
    pub(crate) fn in_cycle(self) -> bool {
        self.cycle.is_some()
    }
}

/// The most functions of a ring that may be put in each other.
const RING: usize = 16;

/// Functions that call each other.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Ring {
    /// The one that is called from outside.
    pub of: FuncIdx,
    /// Whether this one stays a call. The others are in no cycle without those that do.
    pub stays: bool,
}

/// The functions of a program by what names what.
pub(crate) struct CallGraph {
    places: Vec<Place>,
    /// Those that are reached, each behind all that it names, but for those that are in a
    /// cycle with it.
    pub order: Vec<FuncIdx>,
}

impl CallGraph {
    /// `fns` are the program's functions in order, and `starts` the bodies that run by
    /// themselves. `main` is called too.
    pub(crate) fn new(fns: &[Outline], starts: &[Outline], main: Option<FuncIdx>) -> CallGraph {
        let mut walk = Walk {
            fns,
            nodes: vec![Node::default(); fns.len()],
            next: 0,
            stack: Vec::new(),
            order: Vec::with_capacity(fns.len()),
            cycles: vec![None; fns.len()],
            alone: vec![false; fns.len()],
            rings: vec![None; fns.len()],
        };
        let from_starts = starts.iter().flat_map(|s| s.names.keys().copied());
        for root in from_starts.chain(main) {
            walk.from(root);
        }
        let Walk {
            order,
            cycles,
            alone,
            rings,
            ..
        } = walk;
        let mut named: Vec<Named> = vec![Named::Not; fns.len()];
        let mut name = |f: FuncIdx, by: Option<FuncIdx>, n: u32| {
            if let Some(slot) = named.get_mut(f.index()) {
                *slot = match (*slot, by, n) {
                    (Named::Not, Some(by), 1) => Named::Once(by),
                    (Named::Not | Named::Once(_) | Named::More, _, _) => Named::More,
                };
            }
        };
        for f in &order {
            let outline = fns.get(f.index());
            for (to, n) in outline.iter().flat_map(|o| &o.names) {
                name(*to, Some(*f), n.times);
            }
        }
        let starts = starts.iter().flat_map(|s| s.names.keys().copied());
        starts.chain(main).for_each(|f| name(f, None, 1));
        let places = cycles.into_iter().zip(alone).zip(rings).zip(named);
        let places = places.map(|(((cycle, alone), ring), named)| Place {
            cycle,
            alone,
            ring,
            only_in: match named {
                Named::Once(by) => Some(by),
                Named::Not | Named::More => None,
            },
        });
        CallGraph {
            places: places.collect(),
            order,
        }
    }

    pub(crate) fn place(&self, f: FuncIdx) -> Place {
        let place = self.places.get(f.index());
        place.copied().unwrap_or_default()
    }
}

#[derive(Clone, Copy)]
enum Named {
    Not,
    Once(FuncIdx),
    More,
}

/// Where a function is in the walk.
#[derive(Clone, Default)]
struct Node {
    /// When it was found, and the first that it leads back to.
    found: Option<(u32, u32)>,
    on_stack: bool,
}

/// Tarjan's walk for the cycles of a graph, with the functions that are being looked at in
/// a list. What names what may be as long as a program.
struct Walk<'g> {
    fns: &'g [Outline],
    nodes: Vec<Node>,
    next: u32,
    stack: Vec<FuncIdx>,
    order: Vec<FuncIdx>,
    cycles: Vec<Option<FuncIdx>>,
    alone: Vec<bool>,
    rings: Vec<Option<Ring>>,
}

impl<'g> Walk<'g> {
    fn from(&mut self, root: FuncIdx) {
        let mut open = Vec::new();
        self.enter(root, &mut open);
        while let Some((f, left)) = open.last_mut() {
            let f = *f;
            match left.next() {
                Some(to) => match self.node(to).map(|n| (n.found, n.on_stack)) {
                    Some((None, _)) => self.enter(to, &mut open),
                    Some((Some((at, _)), true)) => self.leads(f, at),
                    Some((Some(_), false)) | None => {}
                },
                None => {
                    open.pop();
                    let low = self.leave(f);
                    if let (Some((around, _)), Some(low)) = (open.last(), low) {
                        let around = *around;
                        self.leads(around, low);
                    }
                }
            }
        }
    }

    fn node(&self, f: FuncIdx) -> Option<&Node> {
        self.nodes.get(f.index())
    }

    fn enter(&mut self, f: FuncIdx, open: &mut Vec<(FuncIdx, Names<'g>)>) {
        let at = self.next;
        let i = f.index();
        let (Some(node), Some(outline)) = (self.nodes.get_mut(i), self.fns.get(i)) else {
            return;
        };
        if node.found.is_some() {
            return;
        }
        *node = Node {
            found: Some((at, at)),
            on_stack: true,
        };
        self.next = at.saturating_add(1);
        self.stack.push(f);
        open.push((f, outline.names.keys().copied()));
    }

    fn leads(&mut self, f: FuncIdx, to: u32) {
        let node = self.nodes.get_mut(f.index());
        if let Some(Node {
            found: Some((_, low)),
            ..
        }) = node
        {
            *low = to.min(*low);
        }
    }

    /// Come out of `f`. Gives the first that it leads back to.
    fn leave(&mut self, f: FuncIdx) -> Option<u32> {
        let (at, low) = self.node(f)?.found?;
        if low < at {
            return Some(low);
        }
        let itself = |of: FuncIdx| {
            let outline = self.fns.get(of.index());
            outline.is_some_and(|o| o.itself || o.names.contains_key(&of))
        };
        let from = self.stack.iter().rposition(|of| *of == f)?;
        let found = self.stack.split_off(from);
        let cycle = found.len() > 1 || itself(f);
        for of in &found {
            if let Some(node) = self.nodes.get_mut(of.index()) {
                node.on_stack = false;
            }
            if let Some(slot) = self.cycles.get_mut(of.index()) {
                *slot = cycle.then_some(f);
            }
            if let Some(slot) = self.alone.get_mut(of.index()) {
                *slot = cycle && found.len() == 1;
            }
        }
        match found.len() {
            1 => self.order.extend(found),
            _ => self.ring(&found),
        }
        Some(low)
    }

    /// Put the functions of the ring `found`, which is called at its first, in order: those that may
    /// be put in others, each behind what it calls, and then those that stay calls.
    fn ring(&mut self, found: &[FuncIdx]) {
        let Some(of) = found.first().copied() else {
            return;
        };
        let fns = self.fns;
        let inner = |of: FuncIdx| {
            let outline = fns.get(of.index());
            let names = outline.into_iter().flat_map(|o| &o.names);
            names.filter(|(to, _)| found.contains(to))
        };
        let itself = |of: &FuncIdx| {
            let outline = fns.get(of.index());
            outline.is_some_and(|o| o.itself || o.names.contains_key(of))
        };
        // What is done with a closure is not followed.
        let many = found.len() > RING;
        if many
            || found
                .iter()
                .any(|of| inner(*of).any(|(_, naming)| naming.made))
        {
            self.order.extend(found.iter().rev());
            return;
        }
        let mut stays: BTreeSet<FuncIdx> = found.iter().filter(|of| itself(of)).copied().collect();
        let mut done: Vec<FuncIdx> = Vec::new();
        for first in found {
            // Those that are being gone over, each in front of one that it calls.
            let mut open = vec![*first];
            while let Some(of) = open.last().copied() {
                let left = |to: &FuncIdx| !done.contains(to) && !stays.contains(to);
                if !left(&of) {
                    open.pop();
                    continue;
                }
                match inner(of).map(|(to, _)| *to).find(left) {
                    Some(to) if open.contains(&to) => {
                        stays.insert(to);
                    }
                    Some(to) => open.push(to),
                    None => {
                        done.push(of);
                        open.pop();
                    }
                }
            }
        }
        for at in found {
            if let Some(slot) = self.rings.get_mut(at.index()) {
                let stays = stays.contains(at);
                *slot = Some(Ring { of, stays });
            }
        }
        self.order.extend(done);
        let stays = found.iter().filter(|of| stays.contains(of));
        self.order.extend(stays);
    }
}

type Names<'g> = std::iter::Copied<std::collections::btree_map::Keys<'g, FuncIdx, Naming>>;

#[cfg(test)]
mod tests;
