//! What may be put in the place of a call. The simplifier asks as it meets the calls of a
//! function, and walks what it is given like the rest.
//!
//! A function is copied when it is small, or when a lambda that is made in the caller is
//! passed to it and it is not large. A lambda that is made in the caller is copied when it
//! is not large. These are already simplified, and none of them is in a cycle, so there is
//! always less left to copy.
//!
//! What names a function once, in all that can run, is given the function itself, however
//! large that is: a function that it calls, or a lambda that it makes and calls once. The
//! function is as it was lowered, so a chain of these is walked once, where it ends up. A
//! lambda may be in a cycle here, as nothing is left then that makes it. Where a function is
//! taken so, its own body stays for what reaches it through a closure from elsewhere. It is
//! called all the same where the other would hold much more for it, or where it is in a
//! branch and the other is small, and would be too large for it to be copied.
//!
//! A toplevel runs once, so nothing is put in one.
//!
//! A function that calls itself is put nowhere as a whole. One that goes on behind that may be
//! split ([`crate::split`]). Its rests have its head in the places of their calls of it, and the
//! head calls it no more. A small rest is put in itself once, from a copy that was made before,
//! and the calls in that stay. Functions that call each other are put in each other, but for
//! some that stay calls ([`Ring`]), without which the others are in no cycle. So this ends. None
//! of it is done with a function that holds something whose end can be seen ([`crate::quiet`]),
//! because that would end earlier or in another order.
//!
//! Where a loop is handed an array that is written out in the caller, one turn of it is put there,
//! and the next where that goes round ([`crate::unroll`]). Each has an element less, and there is
//! room for all of them when the first is put there, so this ends too.
//!
//! Where a function that calls itself is handed a lambda that is made in the caller, the caller
//! may call a clone of it that has the lambda in it ([`crate::specialise`]), and a toplevel may
//! too. The clones are functions of their own, behind all others. What a function asks for is
//! made and simplified straight behind it. Where a clone would still make its lambda on every
//! turn it is thrown away, with all that the function asked for, and the function is gone over
//! again without it. Where a function goes on behind a call of itself, what a clone passes to
//! itself has to be worth it ([`specialise::pays`]).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use scarlet_ir::core_ir::{Callee, CaptureIdx, FuncIdx, Level, LocalId, Rule};
use scarlet_ir::rty::{RTy, ResolvedPool};
use scarlet_ir::tivec::Idx;
use scarlet_types::name::ModuleKey;

use crate::callgraph::{CallGraph, Last, Outline, Place, Ring, Size};
use crate::lower::Lowered;
use crate::nodes;
use crate::program::LinkError;
use crate::simplify::held::Held;
use crate::simplify::{Done, FULL};
use crate::specialise::{self, DEPTH, DEPTH_SEEN, Key, Lambda, Origin, Shape, Turns};
use crate::split::{self, Split};
use crate::unroll::{self, LISTED, LISTED_DEEP, UNROLLED, Walk};
use crate::{Atom, CoreExpr};

/// The most nodes of a function that is copied wherever it is called.
const SMALL: u32 = 16;

/// The most nodes of a lambda that is copied, and of a function that is copied because it
/// is handed one.
const LAMBDA: u32 = 60;

/// The most nodes of a function that is put in another of its ring.
const RING: u32 = 40;

/// How many nodes a rest may grow by when it is put in itself.
const AGAIN: u32 = 120;

/// What a function may come to have by what is put in it.
const MOST: u32 = 3000;

/// The most functions that one has in it and is copied all the same. A long chain of small
/// functions would else name all of those behind it in each.
const HOLDS: usize = 64;

/// How many values more than by itself a function may hold for a body that is put in the
/// place of its one call. That is where each run of the function comes to the call, and half
/// of it where half of them may. A frame takes as much of the stack as the most that is held
/// anywhere in its function.
const MORE: usize = 16;

/// A function with what is put in it holds no more than twice what it held, or than this.
const FEW: usize = 16;

/// The most nodes that a clone for a lambda starts with, with the lambda in it.
const CLONE: u32 = 300;

/// All the clones of a program together start with no more nodes than the program has, or
/// than this, and no more are put in functions by loops.
const MORE_NODES: u32 = 2000;

/// How often a clone may be handed a lambda again.
const GENERATIONS: u32 = 2;

/// How often a function is simplified and may ask for any clones, where some of those are not
/// as they should be. After that it may ask as often for the ones that were, which may not be
/// without one that was not, and then for none.
const TRIES: u32 = 3;

/// Whether code of `callee` may be a part of code of `caller`. A module can then be
/// replaced while a program runs without the modules that use it, unless it is one of the
/// standard library's.
pub(crate) fn same_unit(caller: &ModuleKey, callee: &ModuleKey) -> bool {
    caller == callee || callee.is_stdlib()
}

/// Every function of a program, as it may be put somewhere.
pub(crate) struct Parts {
    /// The program's functions, and behind those the clones.
    parts: Vec<Part>,
    graph: CallGraph,
    /// The function that the program starts at.
    main: Option<FuncIdx>,
    clones: HashMap<Key, Made>,
    /// How many nodes the clones started with.
    cloned: u32,
    /// How many nodes loops have put in functions.
    unrolled: u32,
    /// The most that each of those may be.
    may_add: u32,
}

/// What came of a clone that was asked for.
#[derive(Clone, Copy)]
enum Made {
    As(FuncIdx),
    /// It was as it should be, and was thrown away with one that was not.
    Fit,
    /// It is not to be made.
    Refused,
}

/// Which clones that there are not yet may be asked for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Asks {
    Any,
    /// Those that have been made before.
    Fit,
    None,
}

impl Asks {
    /// When a function is simplified for the `tries`th time.
    fn when(tries: u32) -> Asks {
        match tries.saturating_sub(1).checked_div(TRIES) {
            Some(0) => Asks::Any,
            Some(1) => Asks::Fit,
            Some(_) | None => Asks::None,
        }
    }
}

/// A clone for some lambdas.
#[derive(Clone)]
pub(crate) struct Cloned {
    pub key: Key,
    /// Where what it takes came from.
    takes: Vec<Origin>,
    /// The lambdas that it made where it started.
    makes: Vec<LocalId>,
    generation: u32,
    /// Whether it goes on behind a call of itself.
    deep: bool,
}

/// A function that calls itself, and lambdas that it is handed.
#[derive(Clone)]
struct Turning {
    turns: Turns,
    /// There is none of a clone: another clone is made of the function that it is one of.
    body: Option<Arc<Simple>>,
}

/// A loop that takes one element off a parameter for each turn.
#[derive(Clone)]
struct Walking {
    walk: Walk,
    body: Arc<Simple>,
}

/// A function as it is when it has been simplified, with what was put in it.
struct Simple {
    body: Lowered,
    holds: BTreeSet<FuncIdx>,
}

#[derive(Clone)]
struct Part {
    module: ModuleKey,
    body: Stage,
    /// How large that is.
    size: Size,
    /// How many sums it has fewer for working each out once.
    sums: u32,
    /// How many values it held at once as it was lowered.
    most: usize,
    /// Where the one call or closure of it is, when there is one.
    at: At,
    /// Whether it calls itself or reads the closure that it runs as.
    itself: bool,
    /// Whether a call of it stops the run. What is in front of the call in the caller is
    /// done before that, so it is put nowhere.
    stops: bool,
    /// The values that it calls last.
    last: Vec<Last>,
    /// The functions that are only named in this one.
    only_here: Vec<FuncIdx>,
    /// The type of each capture that it reads.
    captures: Vec<(CaptureIdx, RTy)>,
    /// Whether this function may call itself and a parameter.
    may_turn: bool,
    /// Whether it is a lambda that a function which may is handed, and that may be in a
    /// clone of that.
    handed: bool,
    turning: Option<Turning>,
    /// Whether it may be called again before it is done.
    deep: bool,
    /// Whether it is a lambda, or is handed one.
    has_lambdas: bool,
    /// Whether it may call itself and take the first element off a parameter.
    may_walk: bool,
    walking: Option<Walking>,
    /// Whether nobody can tell when what it holds ends. That is only known of a function in a
    /// ring, and of a rest.
    quiet: bool,
    kind: Kind,
}

#[derive(Clone)]
enum Kind {
    /// A function of the program.
    Own,
    /// One that was split ([`crate::split`]). This is its head.
    Head,
    /// What this function goes on as behind its head.
    Rest(FuncIdx),
    Clone(Cloned),
}

/// Where a function that only one other names is named in that.
#[derive(Clone, Copy, Default)]
struct At {
    /// How many values are held across there.
    across: usize,
    /// How often the branches around it halve what comes there.
    halves: u32,
}

#[derive(Clone)]
enum Stage {
    /// As it was lowered.
    Raw(Lowered),
    /// As it is when it has been simplified, with what was put in it.
    Simple(Lowered, BTreeSet<FuncIdx>),
    /// It is being simplified, or is not to be copied.
    Away,
}

impl Parts {
    /// `fns` are the program's functions as they were lowered, each with its module, and
    /// `tops` the toplevels.
    pub(crate) fn new(
        fns: Vec<(ModuleKey, Lowered)>,
        tops: &[(ModuleKey, Lowered)],
        main: Option<FuncIdx>,
    ) -> Parts {
        let outlines: Vec<Outline> = fns.iter().map(|(_, f)| Outline::of(&f.core)).collect();
        let starts: Vec<Outline> = tops.iter().map(|(_, f)| Outline::of(&f.core)).collect();
        let graph = CallGraph::new(&outlines, &starts, main);
        let held: Vec<Held> = fns.iter().map(|(_, f)| Held::of(&f.core)).collect();
        let at = |f: FuncIdx| {
            let by = graph.place(f).only_in?.index();
            Some(At {
                across: *held.get(by)?.across.get(&f)?,
                halves: outlines.get(by)?.names.get(&f)?.halves,
            })
        };
        let at: Vec<At> = (0..)
            .map(FuncIdx)
            .take(fns.len())
            .map(|f| at(f).unwrap_or_default())
            .collect();
        let nodes = outlines.iter().map(|outline| outline.size.nodes);
        let nodes = nodes.fold(0, u32::saturating_add);
        let mut takes = BTreeSet::new();
        for (this, ((_, f), outline)) in (0..).map(FuncIdx).zip(fns.iter().zip(&outlines)) {
            if may_turn(this, outline)
                && let Some(turns) = Turns::of(&f.core, this)
            {
                let params = turns.params.iter().enumerate();
                let called = params.filter(|(_, calls)| calls.is_some());
                takes.extend(called.map(|(i, _)| (this, i)));
            }
        }
        let handed = handed(takes, &outlines, &graph);
        let all = || outlines.iter().chain(&starts);
        let made = all().flat_map(|of| &of.names);
        let made = made.filter(|(_, naming)| naming.made).map(|(f, _)| *f);
        let takes = all().flat_map(|of| &of.hands);
        let takes = takes.filter(|hands| hands.closure.is_some());
        let lambdas: BTreeSet<FuncIdx> = made.chain(takes.map(|hands| hands.to)).collect();
        let all = fns.into_iter().zip(outlines).zip(held).zip(at);
        let mut parts: Vec<Part> = (0..)
            .map(FuncIdx)
            .zip(all)
            .map(|(this, (((of, outline), held), at))| Part {
                at,
                may_turn: may_turn(this, &outline),
                may_walk: may_walk(this, &outline),
                deep: graph.place(this).in_cycle() && !is_loop(this, &outline, &graph),
                has_lambdas: lambdas.contains(&this) || outline.calls_param,
                handed: handed.contains(&this),
                ..Part::new(of.0, of.1, outline, held.most)
            })
            .collect();
        for f in &graph.order {
            if let Some(by) = graph.place(*f).only_in
                && let Some(part) = parts.get_mut(by.index())
            {
                part.only_here.push(*f);
            }
        }
        Parts {
            parts,
            graph,
            main,
            clones: HashMap::new(),
            cloned: 0,
            unrolled: 0,
            may_add: nodes.max(MORE_NODES),
        }
    }

    /// Where `f` is in the program. A clone calls itself, and so does a rest.
    fn place(&self, f: FuncIdx) -> Place {
        let in_cycle = match self.get(f).map(|part| &part.kind) {
            Some(Kind::Rest(_) | Kind::Clone(_)) => true,
            Some(Kind::Head) => false,
            Some(Kind::Own) | None => return self.graph.place(f),
        };
        Place {
            cycle: in_cycle.then_some(f),
            alone: in_cycle,
            ring: None,
            only_in: None,
        }
    }

    /// The ring that `f`, or what it is a rest of, is in.
    fn ring(&self, f: FuncIdx) -> Option<Ring> {
        let of = match self.get(f).map(|part| &part.kind) {
            Some(Kind::Rest(of)) => *of,
            Some(Kind::Own | Kind::Head | Kind::Clone(_)) | None => f,
        };
        self.graph.place(of).ring
    }

    /// The functions that can run and are not only named in one other, each behind all
    /// that it names, but for those that are in a cycle with it.
    fn order(&self) -> Vec<FuncIdx> {
        let order = self.graph.order.iter().copied();
        // One that calls itself is in front of what hands it a lambda or an array, and so is the
        // lambda.
        let turns = |f: &FuncIdx| {
            let part = self.get(*f);
            part.is_some_and(|part| part.may_turn || part.may_walk || part.handed)
        };
        let first = |f: &FuncIdx| {
            let place = self.graph.place(*f);
            place.only_in.is_none() || place.ring.is_some() || turns(f)
        };
        order.filter(first).collect()
    }

    /// The functions that only `f` names.
    fn only_in(&self, f: FuncIdx) -> &[FuncIdx] {
        self.get(f).map_or(&[], |part| &part.only_here)
    }

    /// Take `f` out, as it was lowered.
    fn take(&mut self, f: FuncIdx) -> Option<Lowered> {
        let part = self.parts.get_mut(f.index())?;
        match std::mem::replace(&mut part.body, Stage::Away) {
            Stage::Raw(body) => Some(body),
            // It has been gone over.
            done @ (Stage::Simple(..) | Stage::Away) => {
                part.body = done;
                None
            }
        }
    }

    /// Put `f` back, which may be put in others as it is.
    fn put_back(&mut self, f: FuncIdx, body: Lowered) {
        if let Some(part) = self.parts.get_mut(f.index()) {
            part.body = Stage::Raw(body);
        }
    }

    /// Note that `f` came to be `body`, and what was done.
    fn done(&mut self, f: FuncIdx, body: &Lowered, of: &Done) {
        self.unrolled = self.unrolled.saturating_add(of.has.unrolled);
        let holds = &of.has.holds;
        let place = self.place(f);
        let in_cycle = place.in_cycle();
        let in_ring = place.ring.is_some_and(|ring| !ring.stays);
        let Some(part) = self.parts.get_mut(f.index()) else {
            return;
        };
        part.sums = sums(of);
        if !in_cycle || in_ring {
            let outline = Outline::of(&body.core);
            let size = outline.size.with(part.sums);
            (part.size, part.last) = (of.has.counts_as.unwrap_or(size), outline.last);
            if part.size.nodes <= part.most_copied() && holds.len() <= HOLDS {
                part.body = Stage::Simple(body.clone(), holds.clone());
            }
            return;
        }
        if !part.may_turn && !part.may_walk {
            return;
        }
        let size = size(body, of);
        let turns = part.may_turn.then(|| Turns::of(&body.core, f)).flatten();
        let walks = part.may_walk && size.nodes <= UNROLLED;
        let walk = walks.then(|| unroll::walk(&body.core, f)).flatten();
        if turns.is_none() && walk.is_none() {
            return;
        }
        part.size = size;
        let simple = Arc::new(Simple {
            body: body.clone(),
            holds: holds.clone(),
        });
        part.walking = walk.map(|walk| Walking {
            walk,
            body: simple.clone(),
        });
        let body = part.cloned().is_none().then_some(simple);
        part.turning = turns.map(|turns| Turning { turns, body });
    }

    /// Whether `f`, which came to be `body`, is copied where it is called, or is what clones are made
    /// of.
    fn is_copied(&self, f: FuncIdx, body: &Lowered, done: &Done) -> bool {
        let Some(part) = self.get(f) else {
            return false;
        };
        if self.place(f).in_cycle() {
            return part.may_turn && Turns::of(&body.core, f).is_some();
        }
        let most = match part.has_lambdas {
            true => part.most_copied(),
            false => SMALL,
        };
        size(body, done).nodes <= most
    }

    /// Note that `f` is of this `kind` now, and that this is `body`.
    fn set_kind(&mut self, f: FuncIdx, kind: Kind, body: Stage) {
        if let Some(part) = self.parts.get_mut(f.index()) {
            part.kind = kind;
        }
        self.set_body(f, body);
    }

    fn set_quiet(&mut self, f: FuncIdx, quiet: bool) {
        if let Some(part) = self.parts.get_mut(f.index()) {
            part.quiet = quiet;
        }
    }

    fn set_body(&mut self, f: FuncIdx, body: Stage) {
        if let Some(part) = self.parts.get_mut(f.index()) {
            if let Stage::Raw(body) | Stage::Simple(body, _) = &body {
                let outline = Outline::of(&body.core);
                (part.size, part.last) = (outline.size, outline.last);
            }
            part.body = body;
        }
    }

    /// Note the clones that have been asked for, each behind all functions that there are.
    fn add(&mut self, asked: Vec<Asked>) {
        for asked in asked {
            self.clones.insert(asked.key, Made::As(asked.func));
            self.cloned = self.cloned.saturating_add(asked.nodes);
            self.parts.push(*asked.part);
        }
    }

    /// Whether the clone `f`, which came to be `body`, has all its lambdas in it.
    fn has_lambdas(&self, f: FuncIdx, body: &Lowered) -> bool {
        let cloned = self.get(f).and_then(Part::cloned);
        cloned.is_some_and(|cloned| !specialise::binds(&body.core, &cloned.makes))
    }

    /// Throw away the clones from `first` on, and make those that are `refused` never again.
    fn throw_away(&mut self, first: usize, refused: &[FuncIdx], cloned: u32) {
        for f in refused {
            if let Some(cloned) = self.get(*f).and_then(Part::cloned) {
                let key = cloned.key.clone();
                self.clones.insert(key, Made::Refused);
            }
        }
        for made in self.clones.values_mut() {
            if let Made::As(f) = made
                && f.index() >= first
            {
                *made = Made::Fit;
            }
        }
        self.parts.truncate(first);
        self.cloned = cloned;
    }

    fn get(&self, f: FuncIdx) -> Option<&Part> {
        self.parts.get(f.index())
    }

    /// 0 for a function of the program, and for a clone one more than that of the function that
    /// it is called in the place of.
    fn generation(&self, f: FuncIdx) -> u32 {
        let cloned = self.get(f).and_then(Part::cloned);
        cloned.map_or(0, |cloned| cloned.generation)
    }

    /// What a clone has to know of `f`, when its body may be put somewhere.
    fn lambda(&self, f: FuncIdx) -> Option<Lambda<'_>> {
        let part = self.get(f)?;
        let body = match &part.body {
            Stage::Raw(body) | Stage::Simple(body, _) => body,
            Stage::Away => return None,
        };
        let captures = &part.captures;
        let core = &body.core;
        Some(Lambda { core, captures })
    }
}

/// Code of a program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Code {
    Function(FuncIdx),
    /// The toplevel with this number.
    Top(usize),
}

/// What is done with each function of a program.
pub(crate) trait Passes {
    type Error;

    /// `code` as it was lowered.
    fn lower(&mut self, code: Code) -> Result<Lowered, Self::Error>;

    /// What is put in another as it was lowered, without what nothing reads in it.
    fn walk_back(&mut self, lowered: Lowered) -> Result<Lowered, Self::Error>;

    /// Simplify `code`, which is as it was lowered, with what `host` gives put in it.
    fn simplify(
        &mut self,
        code: Code,
        lowered: Lowered,
        host: Option<Host<'_>>,
    ) -> Result<(Lowered, Done), Self::Error>;

    /// Simplify a clone of a function, or say that it would hold too much.
    fn simplify_clone(
        &mut self,
        lowered: Lowered,
        host: Host<'_>,
    ) -> Result<Option<(Lowered, Done)>, Self::Error>;

    /// Do the rest, of what came of it.
    fn finish(&mut self, code: Code, simple: Lowered, done: Done) -> Result<(), Self::Error>;

    /// Whether nobody can tell when a value of type `ty` ends ([`crate::quiet`]).
    fn ends_quietly(&mut self, ty: RTy) -> Result<bool, Self::Error>;

    /// Split `f`, which came to be `simple`, when that is worth it. Its rests are the functions
    /// from `first` on.
    fn split(
        &mut self,
        f: FuncIdx,
        simple: &Lowered,
        first: usize,
    ) -> Result<Option<Split>, Self::Error>;

    /// Do the rest of `f`, which is a rest of `of`.
    fn finish_rest(
        &mut self,
        f: FuncIdx,
        of: FuncIdx,
        simple: Lowered,
        done: Done,
    ) -> Result<(), Self::Error>;

    /// Do the rest of `f`, which is the clone that `of` says. What it is a clone of, and
    /// the clones in front of it, are done.
    fn finish_clone(
        &mut self,
        f: FuncIdx,
        of: &Cloned,
        simple: Lowered,
        done: Done,
    ) -> Result<(), Self::Error>;
}

/// Go over every function of `parts`, each behind those that may be put in it, and then over
/// the toplevels.
pub(crate) fn each<P: Passes>(
    mut parts: Parts,
    tops: Vec<(ModuleKey, Lowered)>,
    passes: &mut P,
) -> Result<(), P::Error> {
    let fns = parts.parts.len();
    for i in 0..fns {
        let Ok(f) = FuncIdx::from_usize(i) else {
            continue;
        };
        if parts.graph.place(f).only_in.is_some()
            && let Some(lowered) = parts.take(f)
        {
            let body = passes.walk_back(lowered)?;
            parts.put_back(f, body);
        }
    }
    for first in parts.order() {
        let mut work = vec![first];
        while let Some(f) = work.pop() {
            let Some(lowered) = parts.take(f) else {
                continue;
            };
            let in_ring = parts.graph.place(f).ring.is_some();
            if in_ring {
                parts.set_quiet(f, is_quiet(passes, &lowered)?);
            }
            let Settled {
                simple,
                done,
                copied,
            } = settle(&mut parts, passes, Settles::Function(f), lowered)?;
            parts.done(f, &simple, &done);
            if in_ring {
                parts.set_quiet(f, is_quiet(passes, &simple)?);
            }
            let simple = split_up(&mut parts, passes, f, simple, &done.has.holds)?;
            // A copy of a function that is as it was lowered calls what only that named, which
            // is gone over in front of that and so is taken by neither.
            let copied = copied.iter().flat_map(|of| parts.only_in(*of));
            let copied: Vec<FuncIdx> = copied.copied().collect();
            // What only it names, or what is in it now does, and it does not have is next.
            let mut only: Vec<FuncIdx> = parts.only_in(f).to_vec();
            while let Some(of) = only.pop() {
                match done.has.taken.contains(&of) {
                    true => only.extend(parts.only_in(of)),
                    false => work.push(of),
                }
            }
            work.extend(copied);
            passes.finish(Code::Function(f), simple, done)?;
        }
    }
    // What is left runs nowhere by itself, or is all in others now.
    for i in 0..fns {
        let Ok(f) = FuncIdx::from_usize(i) else {
            continue;
        };
        if let Some(lowered) = parts.take(f) {
            let code = Code::Function(f);
            let (simple, done) = passes.simplify(code, lowered, None)?;
            passes.finish(code, simple, done)?;
        }
    }
    for (i, (module, lowered)) in tops.into_iter().enumerate() {
        let code = Code::Top(i);
        let settles = Settles::Top(i, &module);
        let Settled { simple, done, .. } = settle(&mut parts, passes, settles, lowered)?;
        passes.finish(code, simple, done)?;
    }
    Ok(())
}

/// How large `body` counts as: as large as before its sums were worked out once. So what is put where
/// does not depend on them, and neither does what a trace says.
fn size(body: &Lowered, done: &Done) -> Size {
    Outline::of(&body.core).size.with(sums(done))
}

/// How many sums there are fewer for working each out once.
fn sums(done: &Done) -> u32 {
    done.rules.times(Rule::Sum).saturating_add(done.has.sums)
}

/// Whether nobody can tell when any value that `f` holds ends.
fn is_quiet<P: Passes>(passes: &mut P, f: &Lowered) -> Result<bool, P::Error> {
    let mut types: BTreeSet<RTy> = f.core.params.iter().map(|p| p.ty).collect();
    nodes::each_ref(&f.core.body, &mut |e| {
        nodes::binds(e, &mut |bind| {
            types.insert(bind.ty);
        });
    });
    for ty in types {
        if !passes.ends_quietly(ty)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `f` holds more than one value of which somebody can tell when it ends. Those that end at one
/// place do so in the order of their registers, which are others when something else is held.
fn is_loud<P: Passes>(passes: &mut P, f: &Lowered) -> Result<bool, P::Error> {
    let mut loud = BTreeSet::new();
    for p in &f.core.params {
        if !passes.ends_quietly(p.ty)? {
            loud.insert(p.id);
        }
    }
    let mut binds = Vec::new();
    // What each value is made of, when that is all it holds.
    let mut made = BTreeMap::new();
    nodes::each_ref(&f.core.body, &mut |e| {
        nodes::binds(e, &mut |bind| binds.push(*bind));
        if let CoreExpr::Let { bind, rhs, .. } = e {
            match rhs {
                Atom::Closure { .. }
                | Atom::PrimOp { .. }
                | Atom::Ctor { .. }
                | Atom::Update { .. }
                | Atom::Local(_)
                | Atom::Const(_)
                | Atom::Nil
                | Atom::Bool(_) => {
                    let mut of = Vec::new();
                    rhs.for_each_operand(|l| of.push(l));
                    made.insert(bind.id, of);
                }
                Atom::Load(_) | Atom::Intrinsic { .. } | Atom::Call { .. } => {}
            }
        }
    });
    let mut parts = Vec::new();
    for bind in binds {
        if passes.ends_quietly(bind.ty)? {
            continue;
        }
        match made.remove(&bind.id) {
            Some(of) => parts.push((bind.id, of)),
            None => {
                loud.insert(bind.id);
            }
        }
    }
    let mut found = usize::MAX;
    while found != loud.len() {
        found = loud.len();
        let of = |(_, of): &&(LocalId, Vec<LocalId>)| of.iter().any(|l| loud.contains(l));
        let more: Vec<LocalId> = parts.iter().filter(of).map(|(l, _)| *l).collect();
        loud.extend(more);
    }
    Ok(loud.len() > 1)
}

/// Split `f`, which came to be `simple`, when that is worth it, and do the rest of what it goes on
/// as. Gives what is left of it.
fn split_up<P: Passes>(
    parts: &mut Parts,
    passes: &mut P,
    f: FuncIdx,
    simple: Lowered,
    holds: &BTreeSet<FuncIdx>,
) -> Result<Lowered, P::Error> {
    let place = parts.place(f);
    let Some(part) = parts.get(f) else {
        return Ok(simple);
    };
    if !place.in_cycle() || part.stops || part.turning.is_some() {
        return Ok(simple);
    }
    let (first, module) = (parts.parts.len(), part.module.clone());
    let Some(Split { head, rests }) = passes.split(f, &simple, first)? else {
        return Ok(simple);
    };
    // What it holds would end earlier or in another order.
    if !is_quiet(passes, &simple)? {
        return Ok(simple);
    }
    let most = Held::of(&simple.core).most;
    parts.set_kind(f, Kind::Head, Stage::Simple(head.clone(), holds.clone()));
    for rest in rests {
        let outline = Outline::of(&rest.core);
        parts.parts.push(Part {
            kind: Kind::Rest(f),
            quiet: true,
            ..Part::new(module.clone(), rest, outline, most)
        });
    }
    let mut done = Vec::new();
    for i in first..parts.parts.len() {
        let rest = FuncIdx::from_usize(i).ok();
        let lowered = rest.and_then(|rest| Some((rest, parts.take(rest)?)));
        let made = match lowered.and_then(|of| Some((of, Host::new(parts, rest?, Asks::None)?))) {
            Some(((rest, lowered), host)) => {
                let simple = passes.simplify_clone(lowered, host)?;
                simple.map(|(simple, done)| (rest, simple, done))
            }
            None => None,
        };
        // It is all for nothing where a rest still calls the head.
        match made.filter(|(_, simple, _)| !Outline::of(&simple.core).names.contains_key(&f)) {
            Some(made) => done.push(made),
            None => {
                parts.parts.truncate(first);
                parts.set_kind(f, Kind::Own, Stage::Away);
                return Ok(simple);
            }
        }
    }
    for (rest, simple, done) in done {
        let (mut simple, done) = once_more(parts, passes, rest, simple, done)?;
        split::call_itself(&mut simple, rest);
        passes.finish_rest(rest, f, simple, done)?;
    }
    Ok(head)
}

/// Put the rest `f`, which came to be `simple`, in the places of its calls of itself, when that is
/// not much. What it calls there stays a call.
fn once_more<P: Passes>(
    parts: &mut Parts,
    passes: &mut P,
    f: FuncIdx,
    simple: Lowered,
    done: Done,
) -> Result<(Lowered, Done), P::Error> {
    let size = Outline::of(&simple.core).size;
    let more = size
        .nodes
        .saturating_mul(split::Calls::of(&simple.core.body, f).going_on);
    let ring = parts.ring(f).map(|ring| ring.of);
    let back = |to| ring.is_some() && parts.ring(to).map(|ring| ring.of) == ring;
    if more == 0 || more > AGAIN || split::ends_as(&simple.core.body, f, &back) {
        return Ok((simple, done));
    }
    let mut again = simple.clone();
    split::call_itself(&mut again, f);
    parts.set_body(f, Stage::Simple(again, done.has.holds.clone()));
    let twice = match Host::new(parts, f, Asks::None) {
        Some(host) => passes.simplify_clone(simple.clone(), host)?,
        None => None,
    };
    parts.set_body(f, Stage::Away);
    Ok(match twice {
        Some((simple, mut twice)) if twice.has.holds.contains(&f) => {
            twice.rules.add(&done.rules);
            (simple, twice)
        }
        Some(_) | None => (simple, done),
    })
}

/// What came of a function.
struct Settled {
    simple: Lowered,
    done: Done,
    /// The functions of which it, or a clone that was made for it, has a copy as they were
    /// lowered.
    copied: BTreeSet<FuncIdx>,
}

/// What is to be simplified: a function, or a toplevel, which is of a module.
#[derive(Clone, Copy)]
enum Settles<'m> {
    Function(FuncIdx),
    Top(usize, &'m ModuleKey),
}

impl<'m> Settles<'m> {
    fn function(self) -> Option<FuncIdx> {
        match self {
            Settles::Function(f) => Some(f),
            Settles::Top(..) => None,
        }
    }

    fn code(self) -> Code {
        match self {
            Settles::Function(f) => Code::Function(f),
            Settles::Top(i, _) => Code::Top(i),
        }
    }

    fn host<'p>(self, parts: &'p Parts, asks: Asks) -> Option<Host<'p>>
    where
        'm: 'p,
    {
        match self {
            Settles::Function(f) => Host::new(parts, f, asks),
            Settles::Top(_, module) => Some(Host::top(parts, module, asks)),
        }
    }
}

/// Simplify what `settles` says, and the clones that it asks for.
fn settle<P: Passes>(
    parts: &mut Parts,
    passes: &mut P,
    settles: Settles<'_>,
    lowered: Lowered,
) -> Result<Settled, P::Error> {
    let (first, cloned) = (parts.parts.len(), parts.cloned);
    let code = settles.code();
    let mut lowered = lowered;
    let mut tries = 1;
    loop {
        let asks = Asks::when(tries);
        let host = settles.host(parts, asks).map(Host::holding_back);
        let (mut simple, mut done) = passes.simplify(code, lowered, host)?;
        let function = settles.function();
        if done.has.held_back && !function.is_some_and(|f| parts.is_copied(f, &simple, &done)) {
            let lowered = passes.lower(code)?;
            let host = settles.host(parts, asks);
            let (all, with) = passes.simplify(code, lowered, host)?;
            if !is_loud(passes, &all)? {
                // What is put where does not depend on it.
                let counts_as = Some(size(&simple, &done));
                (simple, done) = (all, with);
                done.has.counts_as = counts_as;
            }
        }
        parts.add(std::mem::take(&mut done.has.asked));
        let mut copied = std::mem::take(&mut done.has.copied);
        let mut clones = Vec::new();
        let mut refused = Vec::new();
        // A clone may ask for more.
        for i in first.. {
            let (Ok(f), true) = (FuncIdx::from_usize(i), i < parts.parts.len()) else {
                break;
            };
            let Some(lowered) = parts.take(f) else {
                continue;
            };
            let Some(host) = Host::new(parts, f, asks) else {
                refused.push(f);
                continue;
            };
            match passes.simplify_clone(lowered, host)? {
                Some((simple, mut done)) if parts.has_lambdas(f, &simple) => {
                    parts.add(std::mem::take(&mut done.has.asked));
                    parts.done(f, &simple, &done);
                    copied.append(&mut done.has.copied);
                    clones.push((f, simple, done));
                }
                Some(_) | None => refused.push(f),
            }
        }
        if refused.is_empty() {
            for (f, simple, done) in clones {
                if let Some(of) = parts.get(f).and_then(Part::cloned) {
                    passes.finish_clone(f, of, simple, done)?;
                }
            }
            return Ok(Settled {
                simple,
                done,
                copied,
            });
        }
        parts.throw_away(first, &refused, cloned);
        lowered = passes.lower(code)?;
        tries = tries.saturating_add(1);
    }
}

/// What is put in one function.
#[derive(Clone)]
pub(crate) struct Host<'p> {
    parts: &'p Parts,
    /// The function that it is, when it is no toplevel.
    of: Option<FuncIdx>,
    module: &'p ModuleKey,
    /// How many nodes it has, with those that were put in it.
    nodes: u32,
    /// How many values more it may hold for a body that has its one call here.
    more: usize,
    /// The functions that were only named here, and are nowhere else now, and where they
    /// are here.
    taken: BTreeMap<FuncIdx, At>,
    /// Those of which there is a copy here as they were lowered, and that are elsewhere too.
    copied: BTreeSet<FuncIdx>,
    /// Every function that has been put in it.
    holds: BTreeSet<FuncIdx>,
    /// Those of which a closure is made here and that are called by their names too.
    named: BTreeSet<FuncIdx>,
    asks: Asks,
    /// Whether loops may be unrolled in it, and how many nodes they have put there.
    unrolls: bool,
    unrolled: u32,
    /// Whether a clone may be for lambdas that are deep in each other.
    may_go_deep: bool,
    /// Whether neither is done where it may be, and whether there was such a place.
    holds_back: bool,
    has_place: bool,
    /// The arrays of the loops that are unrolled in it. There is room for all their turns.
    unrolling: BTreeSet<LocalId>,
    /// How many sums what was put in it has fewer for working each out once.
    sums: u32,
    /// Whether it calls a clone.
    clones: bool,
    /// Those that it asked for, and where each is.
    asked: Vec<Asked>,
    places: HashMap<Key, FuncIdx>,
}

/// A clone that has been asked for.
#[derive(Clone)]
pub(crate) struct Asked {
    func: FuncIdx,
    key: Key,
    part: Box<Part>,
    /// How many nodes it starts with.
    nodes: u32,
}

/// A clone to call in the place of a function.
pub(crate) struct ClonedCall {
    pub func: FuncIdx,
    /// What it is called with: an argument of the call, or a capture of the lambda that
    /// this is, or of one of its captures.
    pub takes: Vec<(usize, Vec<usize>)>,
}

/// What has been put in one function.
#[derive(Default)]
pub(crate) struct Has {
    /// The functions that are nowhere else now.
    pub taken: BTreeSet<FuncIdx>,
    /// Those that are elsewhere too, of which it has a copy as they were lowered.
    pub copied: BTreeSet<FuncIdx>,
    /// All that are in it.
    pub holds: BTreeSet<FuncIdx>,
    /// The clones that it asked for.
    pub asked: Vec<Asked>,
    /// How many sums those have fewer for working each out once.
    pub sums: u32,
    /// How many nodes loops have put in it.
    pub unrolled: u32,
    /// Whether a loop could be unrolled in it that is not, or a clone called for lambdas that are
    /// deep in each other.
    pub held_back: bool,
    /// Whether one was, or was asked for.
    pub went_ahead: bool,
    /// How large it counts as, when that is not how large it is.
    pub counts_as: Option<Size>,
    /// Whether it calls a clone.
    pub clones: bool,
}

/// A body to put in the place of a call.
pub(crate) struct Put<'p> {
    pub rule: Rule,
    pub body: &'p Lowered,
    /// The values that it calls last.
    pub last: &'p [Last],
    func: FuncIdx,
    size: Size,
    /// When it is a turn of a loop.
    turn: Option<Turn>,
}

/// A turn of a loop over an array that is written out.
#[derive(Clone, Copy)]
struct Turn {
    array: LocalId,
    /// How many nodes it and those behind it put there, when it is the first.
    nodes: u32,
}

impl Put<'_> {
    /// The function that it is, when the frame of a call of it still counts as one where the body
    /// is in its place. There are as many frames of a recursion as before for whoever asks.
    pub(crate) fn counts(&self) -> Option<FuncIdx> {
        let counts = matches!(
            self.rule,
            Rule::Tests | Rule::Ring | Rule::Itself | Rule::Unrolled
        );
        counts.then_some(self.func)
    }

    /// What the body calls as itself, when it may.
    pub(crate) fn itself(&self) -> Option<Callee> {
        if self.rule == Rule::Itself {
            Some(Callee::Self_)
        } else {
            (self.rule == Rule::Unrolled).then_some(Callee::Known(self.func))
        }
    }
}

impl<'p> Host<'p> {
    /// For `of`, which has been taken out of `parts`.
    fn new(parts: &'p Parts, of: FuncIdx, asks: Asks) -> Option<Host<'p>> {
        let part = parts.get(of)?;
        let held = match &part.kind {
            Kind::Clone(cloned) => parts.get(cloned.key.of).and_then(|of| {
                let turning = of.turning.as_ref()?;
                Some(turning.body.as_ref()?.holds.clone())
            }),
            Kind::Rest(of) => parts.get(*of).and_then(|of| match &of.body {
                Stage::Simple(_, holds) => Some(holds.clone()),
                Stage::Raw(_) | Stage::Away => None,
            }),
            Kind::Own | Kind::Head => None,
        };
        // A loop in what runs once is not worth it.
        let once = parts.main == Some(of) && !parts.place(of).in_cycle();
        // What a clone or a rest comes to be is not looked at again ([`is_loud`]), so it is plain.
        let own = matches!(part.kind, Kind::Own);
        Some(Host {
            of: Some(of),
            unrolls: own && !once,
            may_go_deep: own,
            nodes: part.size.nodes,
            holds: held.unwrap_or_default(),
            ..Host::top(parts, &part.module, asks)
        })
    }

    /// For a toplevel of `module`.
    fn top(parts: &'p Parts, module: &'p ModuleKey, asks: Asks) -> Host<'p> {
        Host {
            parts,
            of: None,
            module,
            nodes: 0,
            more: MORE,
            taken: BTreeMap::new(),
            copied: BTreeSet::new(),
            holds: BTreeSet::new(),
            named: BTreeSet::new(),
            asks,
            unrolls: false,
            unrolled: 0,
            may_go_deep: true,
            holds_back: false,
            has_place: false,
            unrolling: BTreeSet::new(),
            sums: 0,
            clones: false,
            asked: Vec::new(),
            places: HashMap::new(),
        }
    }

    /// The same, where what has its one call here may make it hold no more.
    pub(crate) fn sparing(self) -> Host<'p> {
        Host {
            more: 0,
            ..self.plain()
        }
    }

    /// The same, where no loop is unrolled and no clone is for lambdas that are deep in each other.
    pub(crate) fn plain(self) -> Host<'p> {
        Host {
            unrolls: false,
            may_go_deep: false,
            ..self
        }
    }

    /// The same, where that is so too, but it is noted whether there was a place for it.
    fn holding_back(self) -> Host<'p> {
        Host {
            holds_back: true,
            ..self
        }
    }

    /// Whether to do what could be held back, here where there is a place for it.
    pub(crate) fn goes_ahead(&mut self) -> bool {
        self.has_place = true;
        !self.holds_back
    }

    pub(crate) fn may_go_deep(&self) -> bool {
        self.may_go_deep
    }

    /// The most values that it may hold with what is put in it.
    pub(crate) fn most(&self) -> usize {
        let Some(part) = self.of.and_then(|of| self.parts.get(of)) else {
            return FULL;
        };
        // There may be a great many frames of a clone that goes on behind a call of itself.
        let few = if self.deep() { 0 } else { FEW };
        part.most.saturating_mul(2).clamp(few, FULL)
    }

    /// Whether it is a clone that goes on behind a call of itself.
    fn deep(&self) -> bool {
        let part = self.of.and_then(|of| self.parts.get(of));
        part.and_then(Part::cloned)
            .is_some_and(|cloned| cloned.deep)
    }

    /// What was put in it.
    pub(crate) fn has(self) -> Has {
        Has {
            taken: self.taken.into_keys().collect(),
            copied: self.copied,
            holds: self.holds,
            clones: self.clones,
            sums: self.sums,
            unrolled: self.unrolled,
            held_back: self.has_place && self.holds_back,
            went_ahead: self.has_place && !self.holds_back,
            counts_as: None,
            asked: self.asked,
        }
    }

    /// What to put in the place of a call of `f` by its name, which nests no deeper than
    /// `room`. It is `handed` a lambda that is made here, or it is not, and is called `last` or goes
    /// on.
    pub(crate) fn call(&self, f: FuncIdx, handed: bool, last: bool, room: u32) -> Option<Put<'p>> {
        let part = self.fits(f, room, MOST)?;
        if self.of == Some(f) && !last {
            return part.put(f, Rule::Itself);
        }
        if let Kind::Head = part.kind {
            let of = self.of.and_then(|of| self.parts.get(of));
            let mine = of.is_some_and(|of| matches!(of.kind, Kind::Rest(of) if of == f));
            let goes = mine || self.ring_with(f, part, last).is_some();
            return part.put(f, Rule::Tests).filter(|_| goes);
        }
        if self.parts.place(f).in_cycle() {
            let goes = self
                .ring_with(f, part, last)
                .is_some_and(|ring| !ring.stays);
            return part.put(f, Rule::Ring).filter(|_| goes);
        }
        let rule = match &part.body {
            Stage::Raw(_) if self.only_here(f) && self.has_room(f, part) => Rule::OneCall,
            Stage::Simple(..) if part.size.nodes <= SMALL => Rule::Small,
            Stage::Simple(..) if handed && part.size.nodes <= LAMBDA => Rule::Handed,
            Stage::Raw(_) | Stage::Simple(..) | Stage::Away => return None,
        };
        part.put(f, rule)
    }

    /// The ring that this function and `f` are in, when the one may be put in the other. A call that
    /// is last is a jump, and the frame is that of what it calls. And what either holds would end
    /// earlier or in another order.
    fn ring_with(&self, f: FuncIdx, part: &Part, last: bool) -> Option<Ring> {
        let of = self.of?;
        let quiet = part.quiet && self.parts.get(of)?.quiet;
        let (own, ring) = self.parts.ring(of).zip(self.parts.ring(f))?;
        let fits = quiet && !last && part.size.nodes <= RING;
        (own.of == ring.of && fits).then_some(ring)
    }

    /// What to put in the place of a call of a closure of `f` that is made here. It is
    /// called `once`, and does not go anywhere else, or it may be.
    pub(crate) fn lambda(&self, f: FuncIdx, once: bool, room: u32) -> Option<Put<'p>> {
        // One that was to fit by `lambda_in` does, whatever was put here since.
        let part = self.fits(f, room, MOST.saturating_mul(2))?;
        let raw = matches!(part.body, Stage::Raw(_));
        if raw && once && !part.itself && self.only_here(f) && self.has_room(f, part) {
            return part.put(f, Rule::OnceLambda);
        }
        let small = part.size.nodes <= part.most_copied();
        let copied = !self.parts.place(f).in_cycle() && small;
        copied.then(|| part.put(f, Rule::Lambda)).flatten()
    }

    /// Whether a closure of `f` that is made here is put in the place of a call in `put`
    /// too, or is no matter there.
    pub(crate) fn lambda_in(&self, put: &Put<'p>, f: FuncIdx, once: bool, room: u32) -> bool {
        let room = room.saturating_sub(put.size.height);
        let nodes = self.nodes.saturating_add(put.size.nodes);
        self.lambda(f, once, room)
            .is_some_and(|inner| nodes.saturating_add(inner.size.nodes) <= MOST)
    }

    /// How the function `f` uses the lambdas that it is handed, when there may be a clone of it
    /// for them.
    pub(crate) fn turns(&self, f: FuncIdx) -> Option<&'p Turns> {
        let part = self.parts.get(f)?;
        let turning = part.turning.as_ref()?;
        let mine = same_unit(self.module, &part.module);
        (mine && self.parts.generation(f) < GENERATIONS).then_some(&turning.turns)
    }

    /// How the function `f` walks an array, when it is a loop that may be unrolled here.
    pub(crate) fn walk(&self, f: FuncIdx) -> Option<&'p Walk> {
        let walking = self.parts.get(f)?.walking.as_ref()?;
        self.unrolls.then_some(&walking.walk)
    }

    /// Whether a loop over `array` is unrolled here.
    pub(crate) fn is_unrolling(&self, array: LocalId) -> bool {
        self.unrolling.contains(&array)
    }

    /// Note that `array` is what is left of that of a loop which is unrolled here.
    pub(crate) fn goes_round(&mut self, array: LocalId) {
        self.unrolling.insert(array);
    }

    /// What to put in the place of a call of the loop `f` with `array`, of `len` elements, which
    /// nests no deeper than `room`. On each turn it calls each of `lambdas` so many times.
    pub(crate) fn turn(
        &self,
        f: FuncIdx,
        (array, len): (LocalId, usize),
        lambdas: &[(FuncIdx, u32)],
        room: u32,
    ) -> Option<Put<'p>> {
        let part = self.fits(f, room, MOST)?;
        let body = &part.walking.as_ref()?.body.body;
        let nodes = match self.is_unrolling(array) {
            // It is the next of a loop for which there is room.
            true => 0,
            false => self.turns_of(part, len, lambdas)?,
        };
        Some(Put {
            rule: Rule::Unrolled,
            body,
            last: &part.last,
            func: f,
            size: part.size,
            turn: Some(Turn { array, nodes }),
        })
    }

    /// How many nodes all the turns of the loop `part` over an array of `len` elements are, when
    /// there is room for them.
    fn turns_of(&self, part: &Part, len: usize, lambdas: &[(FuncIdx, u32)]) -> Option<u32> {
        let own = self.of.and_then(|of| self.parts.get(of));
        let most = match own.is_some_and(|own| own.deep) {
            true => LISTED_DEEP,
            false => LISTED,
        };
        let turns = u32::try_from(len).ok().filter(|_| len <= most)?;
        let lambdas = lambdas.iter().map(|(f, times)| {
            let nodes = self.parts.get(*f).map_or(0, |part| part.size.nodes);
            nodes.saturating_mul(*times)
        });
        let turn = lambdas.fold(part.size.nodes, u32::saturating_add);
        // It is put there once for each element, and once more to find that there is none.
        let nodes = turn.saturating_mul(turns).saturating_add(part.size.nodes);
        let here = self.unrolled.saturating_add(nodes);
        let all = self.parts.unrolled.saturating_add(here);
        let fits = here <= UNROLLED && all <= self.parts.may_add;
        fits.then_some(nodes)
    }

    /// What a call of `f` would be one of, which is `handed` these.
    pub(crate) fn called(&self, f: FuncIdx, handed: &[(usize, Shape)]) -> Level<Arc<Key>> {
        let ways = ways(handed).filter(|way| !way.is_empty());
        let mut keys = ways.map(|way| self.key(f, &way));
        let made = |key: &Key| match self.parts.clones.get(key) {
            Some(Made::As(_)) => true,
            Some(Made::Fit) => self.asks != Asks::None,
            Some(Made::Refused) => false,
            None => self.asks == Asks::Any && self.allowed(key).is_some(),
        };
        let key = keys.find(made);
        key.map_or(Level::Func(f), |key| Level::Clone(Arc::new(key)))
    }

    /// Which clone of `f` the one for what it is `handed` is.
    fn key(&self, f: FuncIdx, handed: &[(usize, Shape)]) -> Key {
        let cloned = self.parts.get(f).and_then(Part::cloned);
        let (of, with) = match cloned {
            Some(cloned) => {
                let mut with = cloned.key.with.clone();
                for (i, shape) in handed {
                    if let Some(origin) = cloned.takes.get(*i) {
                        specialise::note(&mut with, origin, shape.clone());
                    }
                }
                (cloned.key.of, with)
            }
            None => (f, handed.to_vec()),
        };
        let module = self.module.clone();
        Key { module, of, with }
    }

    /// The values that the function `f` calls last.
    pub(crate) fn last(&self, f: FuncIdx) -> &'p [Last] {
        self.parts.get(f).map_or(&[], |part| &part.last)
    }

    /// Whether a clone may have the function `f` in it, which is the lambda that it is for.
    pub(crate) fn in_clone(&self, f: FuncIdx) -> bool {
        self.parts.lambda(f).is_some()
            && self.parts.get(f).is_some_and(|part| {
                let mine = same_unit(self.module, &part.module);
                let small = part.size.nodes <= part.most_copied();
                mine && small && !part.stops && !self.parts.place(f).in_cycle()
            })
    }

    /// The clone of `f` for what it is `handed`, which are the numbers of some parameters and
    /// what each is.
    pub(crate) fn clone_of(
        &mut self,
        pool: &ResolvedPool,
        f: FuncIdx,
        handed: &[(usize, Shape)],
    ) -> Result<Option<ClonedCall>, LinkError> {
        let Some(part) = self.parts.get(f) else {
            return Ok(None);
        };
        for way in ways(handed) {
            let key = self.key(f, &way);
            if let Some(func) = self.made(pool, &key, self.parts.generation(f))? {
                let takes = self.takes(func);
                let from = part.cloned().map(|cloned| cloned.takes.as_slice());
                let takes = takes.iter().map(|origin| taken(from, origin));
                let Some(takes) = takes.collect() else {
                    return Ok(None);
                };
                // A lambda that is in a clone is in another function too.
                let funcs = key.with.iter().flat_map(|(_, shape)| shape.funcs());
                self.named.extend(funcs);
                self.clones = true;
                return Ok(Some(ClonedCall { func, takes }));
            }
        }
        Ok(None)
    }

    /// The clone that `key` says, which is asked for when there is none. It is
    /// asked for where a function of this `generation` is handed a lambda.
    fn made(
        &mut self,
        pool: &ResolvedPool,
        key: &Key,
        generation: u32,
    ) -> Result<Option<FuncIdx>, LinkError> {
        match self.parts.clones.get(key) {
            Some(Made::As(f)) => return Ok(Some(*f)),
            Some(Made::Fit) if self.asks != Asks::None => {}
            None if self.asks == Asks::Any => {}
            Some(Made::Refused | Made::Fit) | None => return Ok(None),
        }
        if let Some(f) = self.places.get(key) {
            return Ok(Some(*f));
        }
        let Some(func) = self.next() else {
            return Ok(None);
        };
        let Some((of, nodes)) = self.allowed(key) else {
            return Ok(None);
        };
        let lambda = |f| self.parts.lambda(f);
        let (deep, most) = (of.turns.deep, Held::of(&of.body.core).most);
        let Some(clone) = specialise::body(pool, of, key, &lambda)? else {
            return Ok(None);
        };
        let outline = Outline::of(&clone.body.core);
        let cloned = Cloned {
            key: key.clone(),
            takes: clone.takes,
            makes: clone.makes,
            generation: generation.saturating_add(1),
            deep,
        };
        let part = Part {
            may_turn: true,
            may_walk: self.parts.get(key.of).is_some_and(|of| of.may_walk),
            kind: Kind::Clone(cloned),
            ..Part::new(self.module.clone(), clone.body, outline, most)
        };
        self.places.insert(key.clone(), func);
        self.asked.push(Asked {
            func,
            key: key.clone(),
            part: Box::new(part),
            nodes,
        });
        Ok(Some(func))
    }

    /// Where the next clone is that is asked for.
    fn next(&self) -> Option<FuncIdx> {
        let i = self.parts.parts.len().checked_add(self.asked.len())?;
        FuncIdx::from_usize(i).ok()
    }

    /// What the clone `f` takes.
    fn takes(&self, f: FuncIdx) -> &[Origin] {
        let asked = f.index().checked_sub(self.parts.parts.len());
        let part = match asked {
            Some(i) => self.asked.get(i).map(|asked| &*asked.part),
            None => self.parts.get(f),
        };
        let cloned = part.and_then(Part::cloned);
        cloned.map_or(&[], |cloned| &cloned.takes)
    }

    /// The function that `key` is a clone of, and how many nodes the clone would start with,
    /// when it may be made.
    fn allowed(&self, key: &Key) -> Option<(specialise::Of<'p>, u32)> {
        let part = self.parts.get(key.of)?;
        let turning = part.turning.as_ref()?;
        let of = specialise::Of {
            body: &turning.body.as_ref()?.body,
            turns: &turning.turns,
        };
        if of.turns.deep && !specialise::pays(&of, key.of, &key.with) {
            return None;
        }
        let mut nodes = part.size.nodes;
        for (i, shape) in &key.with {
            let calls = (*turning.turns.params.get(*i)?)?;
            // Where it goes on behind the call, what the lambda calls last has to be known.
            let last = &self.parts.get(shape.func)?.last;
            let gives_way = |last: &Last| match last {
                Last::Capture(i) => {
                    let at = usize::try_from(i.0).ok();
                    at.is_some_and(|at| matches!(shape.captures.get(at), Some(Some(_))))
                }
                Last::Param(..) | Last::Other => false,
            };
            if shape.depth() > DEPTH || calls.goes_on && !last.iter().all(gives_way) {
                return None;
            }
            let funcs = shape.funcs().into_iter();
            let own = funcs.filter_map(|f| Some(self.parts.get(f)?.size.nodes));
            let own = own.fold(0, u32::saturating_add);
            nodes = nodes.saturating_add(own.saturating_mul(calls.times));
        }
        let asked = self.asked.iter().map(|asked| asked.nodes);
        let all = asked.fold(self.parts.cloned, u32::saturating_add);
        let fits = nodes <= CLONE && all.saturating_add(nodes) <= self.parts.may_add;
        fits.then_some((of, nodes))
    }

    /// Note that `f`, of which a closure is made here, is called by its name.
    pub(crate) fn named(&mut self, f: FuncIdx) {
        self.named.insert(f);
    }

    /// Note that `put` was put here.
    pub(crate) fn put(&mut self, put: &Put<'p>) {
        self.nodes = self.nodes.saturating_add(put.size.nodes);
        let sums = self.parts.get(put.func).map_or(0, |part| part.sums);
        self.sums = self.sums.saturating_add(sums);
        if put.rule == Rule::OneCall || put.rule == Rule::OnceLambda {
            let at = self.at(put.func).unwrap_or_default();
            self.taken.insert(put.func, at);
        }
        self.holds.insert(put.func);
        if let Some(Turn { array, nodes }) = put.turn {
            self.unrolled = self.unrolled.saturating_add(nodes);
            self.unrolling.insert(array);
            let of = self.parts.get(put.func);
            let walking = of.and_then(|part| part.walking.as_ref());
            self.holds
                .extend(walking.iter().flat_map(|of| &of.body.holds));
        }
        match self.parts.get(put.func).map(|part| &part.body) {
            Some(Stage::Simple(_, holds)) => self.holds.extend(holds),
            Some(Stage::Raw(_)) if !self.taken.contains_key(&put.func) => {
                self.copied.insert(put.func);
            }
            Some(Stage::Raw(_) | Stage::Away) | None => {}
        }
    }

    /// `f`, when with it there are no more than `most` nodes here, it nests no deeper than
    /// `room` and its code may be here.
    fn fits(&self, f: FuncIdx, room: u32, most: u32) -> Option<&'p Part> {
        self.of?;
        let part = self.parts.get(f)?;
        let nodes = self.nodes.saturating_add(part.size.nodes);
        let fits = nodes <= most && part.size.height <= room && !part.stops;
        (fits && same_unit(self.module, &part.module)).then_some(part)
    }

    /// Whether nothing but what is here names `f`, and that once.
    fn only_here(&self, f: FuncIdx) -> bool {
        let again =
            self.taken.contains_key(&f) || self.holds.contains(&f) || self.named.contains(&f);
        !again && self.at(f).is_some()
    }

    /// Whether `f`, which is only named here, may be put there for all that it holds and for
    /// its size.
    fn has_room(&self, f: FuncIdx, part: &Part) -> bool {
        let Some((own_at, at)) = self.of.zip(self.at(f)) else {
            return false;
        };
        let Some(own) = self.parts.get(own_at) else {
            return false;
        };
        let place = self.parts.place(own_at);
        let copied = own.size.nodes <= SMALL && !place.in_cycle() && place.only_in.is_none();
        let nodes = self.nodes.saturating_add(part.size.nodes);
        if copied && at.halves > 0 && nodes > SMALL || own.handed && nodes > CLONE {
            return false;
        }
        let more = self.more.checked_shr(at.halves).unwrap_or(0);
        at.across.saturating_add(part.most) <= own.most.saturating_add(more)
    }

    /// Where `f` is here, when what names it is here.
    fn at(&self, f: FuncIdx) -> Option<At> {
        let by = self.parts.graph.place(f).only_in?;
        let of = self.parts.get(f)?.at;
        if Some(by) == self.of {
            return Some(of);
        }
        let around = self.taken.get(&by)?;
        Some(At {
            across: around.across.saturating_add(of.across),
            halves: around.halves.saturating_add(of.halves),
        })
    }
}

/// Whether `this` may call itself and what it is handed.
fn may_turn(this: FuncIdx, outline: &Outline) -> bool {
    outline.itself && outline.calls_param && !outline.names.contains_key(&this)
}

/// Whether `this` may call itself and take the first element off what it is handed.
fn may_walk(this: FuncIdx, outline: &Outline) -> bool {
    outline.itself && outline.walks_param && !outline.names.contains_key(&this)
}

/// Whether `this` only comes to call itself where it is done.
fn is_loop(this: FuncIdx, outline: &Outline, graph: &CallGraph) -> bool {
    let named = outline.names.contains_key(&this);
    graph.place(this).alone && !outline.itself_deep && !named
}

/// What a clone may know of what a function is `handed`, the most first: all of it, the lambdas three
/// deep, or with nothing of what they captured.
fn ways(handed: &[(usize, Shape)]) -> impl Iterator<Item = Vec<(usize, Shape)>> {
    let way = |depth| -> Vec<(usize, Shape)> {
        let cut = handed.iter().map(|(i, shape)| (*i, shape.cut(depth)));
        cut.collect()
    };
    let mut ways = vec![handed.to_vec()];
    for way in [DEPTH_SEEN, 1].map(way) {
        if ways.last() != Some(&way) {
            ways.push(way);
        }
    }
    ways.into_iter()
}

/// The lambdas that are handed to a function that calls itself and them, or that hands them
/// on to one. `takes` are the functions that call themselves and the parameters that each
/// calls.
fn handed(
    mut takes: BTreeSet<(FuncIdx, usize)>,
    outlines: &[Outline],
    graph: &CallGraph,
) -> BTreeSet<FuncIdx> {
    for f in &graph.order {
        for hands in outlines.get(f.index()).into_iter().flat_map(|of| &of.hands) {
            if takes.contains(&(hands.to, hands.at)) {
                takes.extend(hands.params.iter().map(|i| (*f, *i)));
            }
        }
    }
    let all = outlines.iter().flat_map(|outline| &outline.hands);
    let to = all.filter(|hands| takes.contains(&(hands.to, hands.at)));
    let mut handed: BTreeSet<FuncIdx> = to.filter_map(|hands| hands.closure).collect();
    let small = |f: &FuncIdx| {
        let outline = outlines.get(f.index());
        outline.is_some_and(|of| of.size.nodes <= LAMBDA) && !graph.place(*f).in_cycle()
    };
    handed.retain(small);
    handed
}

/// Where what came from `origin` is in a call of a function, which takes what is `from`
/// these, or its own parameters.
fn taken(from: Option<&[Origin]>, origin: &Origin) -> Option<(usize, Vec<usize>)> {
    let Some(from) = from else {
        return Some((origin.param, origin.path.clone()));
    };
    let mut from = from.iter().enumerate();
    from.find_map(|(i, of)| {
        let rest = origin.path.strip_prefix(of.path.as_slice())?;
        (of.param == origin.param).then(|| (i, rest.to_vec()))
    })
}

impl Part {
    fn cloned(&self) -> Option<&Cloned> {
        match &self.kind {
            Kind::Clone(cloned) => Some(cloned),
            Kind::Own | Kind::Head | Kind::Rest(_) => None,
        }
    }

    /// The most nodes that it may have to be copied as a lambda. One that may be in a clone
    /// had no more than others when it was lowered, and may have come to have more in it.
    fn most_copied(&self) -> u32 {
        if self.handed { CLONE } else { LAMBDA }
    }

    fn new(module: ModuleKey, body: Lowered, outline: Outline, most: usize) -> Part {
        Part {
            module,
            body: Stage::Raw(body),
            size: outline.size,
            sums: 0,
            most,
            at: At::default(),
            itself: outline.itself,
            stops: outline.stops,
            last: outline.last,
            only_here: Vec::new(),
            captures: outline.captures,
            may_turn: false,
            handed: false,
            turning: None,
            deep: false,
            has_lambdas: false,
            may_walk: false,
            walking: None,
            quiet: false,
            kind: Kind::Own,
        }
    }

    fn put(&self, func: FuncIdx, rule: Rule) -> Option<Put<'_>> {
        let body = match &self.body {
            Stage::Raw(body) | Stage::Simple(body, _) => body,
            Stage::Away => return None,
        };
        Some(Put {
            rule,
            body,
            last: &self.last,
            func,
            size: self.size,
            turn: None,
        })
    }
}

#[cfg(test)]
mod tests;
