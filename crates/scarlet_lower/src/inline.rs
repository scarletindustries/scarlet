//! What may be put in the place of a call. The simplifier asks as it meets the calls of a
//! function, and walks what it is given like the rest.
//!
//! A function is copied when it is small, or when a lambda that is made in the caller is
//! passed to it and it is not large. A lambda that is made in the caller is copied when it
//! is not large. These are of functions that are already simplified, and none of them is in
//! a cycle, so there is always less left to copy.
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

use std::collections::{BTreeMap, BTreeSet};

use scarlet_ir::core_ir::{FuncIdx, Rule};
use scarlet_ir::tivec::Idx;
use scarlet_types::name::ModuleKey;

use crate::callgraph::{CallGraph, Last, Outline, Size};
use crate::lower::Lowered;
use crate::simplify::held::Held;
use crate::simplify::{Done, FULL};

/// The most nodes of a function that is copied wherever it is called.
const SMALL: u32 = 16;

/// The most nodes of a lambda that is copied, and of a function that is copied because it
/// is handed one.
const LAMBDA: u32 = 60;

/// What a function may come to have by what is put in it.
const MOST: u32 = 3000;

/// The most functions that one has in it and is copied all the same. A long chain of small
/// functions would else name all of those behind it in each.
const HOLDS: usize = 64;

/// How many values more than by itself a function may hold for a body that is put in the
/// place of its one call. That is where each run of the function comes to the call, and half
/// of it where half of them may. A frame takes as much of the stack as the most that is held
/// anywhere in its function, and the VM goes over all of it at each return.
const MORE: usize = 16;

/// A function with what is put in it holds no more than twice what it held, or than this.
const FEW: usize = 16;

/// Whether code of `callee` may be a part of code of `caller`. A module can then be
/// replaced while a program runs without the modules that use it, unless it is one of the
/// standard library's.
fn same_unit(caller: &ModuleKey, callee: &ModuleKey) -> bool {
    caller == callee || callee.is_stdlib()
}

/// Every function of a program, as it may be put somewhere.
pub(crate) struct Parts {
    parts: Vec<Part>,
    graph: CallGraph,
}

struct Part {
    module: ModuleKey,
    body: Stage,
    /// How large that is.
    size: Size,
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
}

/// Where a function that only one other names is named in that.
#[derive(Clone, Copy, Default)]
struct At {
    /// How many values are held across there.
    across: usize,
    /// How often the branches around it halve what comes there.
    halves: u32,
}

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
    /// `starts` the toplevels.
    pub(crate) fn new<'l>(
        fns: Vec<(ModuleKey, Lowered)>,
        starts: impl Iterator<Item = &'l Lowered>,
        main: Option<FuncIdx>,
    ) -> Parts {
        let outlines: Vec<Outline> = fns.iter().map(|(_, f)| Outline::of(&f.core)).collect();
        let starts: Vec<Outline> = starts.map(|f| Outline::of(&f.core)).collect();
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
        let all = fns.into_iter().zip(outlines).zip(held).zip(at);
        let mut parts: Vec<Part> = all
            .map(|((((module, f), outline), held), at)| Part {
                module,
                body: Stage::Raw(f),
                size: outline.size,
                most: held.most,
                at,
                itself: outline.itself,
                stops: outline.stops,
                last: outline.last,
                only_here: Vec::new(),
            })
            .collect();
        for f in &graph.order {
            if let Some(by) = graph.place(*f).only_in
                && let Some(part) = parts.get_mut(by.index())
            {
                part.only_here.push(*f);
            }
        }
        Parts { parts, graph }
    }

    /// The functions that can run and are not only named in one other, each behind all
    /// that it names, but for those that are in a cycle with it.
    fn order(&self) -> Vec<FuncIdx> {
        let order = self.graph.order.iter().copied();
        let first = |f: &FuncIdx| self.graph.place(*f).only_in.is_none();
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
            Stage::Simple(..) | Stage::Away => None,
        }
    }

    /// Put `f` back, which may be put in others as it is.
    fn put_back(&mut self, f: FuncIdx, body: Lowered) {
        if let Some(part) = self.parts.get_mut(f.index()) {
            part.body = Stage::Raw(body);
        }
    }

    /// Note that `f` came to be `body`, in which `holds` have been put.
    fn done(&mut self, f: FuncIdx, body: &Lowered, holds: &BTreeSet<FuncIdx>) {
        if self.graph.place(f).in_cycle {
            return;
        }
        let Some(part) = self.parts.get_mut(f.index()) else {
            return;
        };
        let outline = Outline::of(&body.core);
        (part.size, part.last) = (outline.size, outline.last);
        if part.size.nodes <= LAMBDA && holds.len() <= HOLDS {
            part.body = Stage::Simple(body.clone(), holds.clone());
        }
    }

    fn get(&self, f: FuncIdx) -> Option<&Part> {
        self.parts.get(f.index())
    }
}

/// What is done with each function of a program.
pub(crate) trait Passes {
    type Error;

    /// What is put in another as it was lowered, without what nothing reads in it.
    fn walk_back(&mut self, lowered: Lowered) -> Result<Lowered, Self::Error>;

    /// Simplify `f`, which is as it was lowered, with what `host` gives put in it.
    fn simplify(
        &mut self,
        f: FuncIdx,
        lowered: Lowered,
        host: Option<Host<'_>>,
    ) -> Result<(Lowered, Done), Self::Error>;

    /// Do the rest, of what came of it.
    fn finish(&mut self, f: FuncIdx, simple: Lowered, done: Done) -> Result<(), Self::Error>;
}

/// Go over every function of `parts`, each behind those that may be put in it.
pub(crate) fn each<P: Passes>(mut parts: Parts, passes: &mut P) -> Result<(), P::Error> {
    for i in 0..parts.parts.len() {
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
            let host = Host::new(&parts, f);
            let (simple, done) = passes.simplify(f, lowered, host)?;
            parts.done(f, &simple, &done.has.holds);
            // A copy of a function that is as it was lowered calls what only that named, which
            // is gone over in front of that and so is taken by neither.
            let copied = done.has.copied.iter().flat_map(|of| parts.only_in(*of));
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
            passes.finish(f, simple, done)?;
        }
    }
    // What is left runs nowhere by itself, or is all in others now.
    for i in 0..parts.parts.len() {
        let Ok(f) = FuncIdx::from_usize(i) else {
            continue;
        };
        if let Some(lowered) = parts.take(f) {
            let (simple, done) = passes.simplify(f, lowered, None)?;
            passes.finish(f, simple, done)?;
        }
    }
    Ok(())
}

/// What is put in one function.
#[derive(Clone)]
pub(crate) struct Host<'p> {
    parts: &'p Parts,
    of: FuncIdx,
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
}

/// A body to put in the place of a call.
pub(crate) struct Put<'p> {
    pub rule: Rule,
    pub body: &'p Lowered,
    /// The values that it calls last.
    pub last: &'p [Last],
    func: FuncIdx,
    size: Size,
}

impl<'p> Host<'p> {
    /// For `of`, which has been taken out of `parts`.
    fn new(parts: &'p Parts, of: FuncIdx) -> Option<Host<'p>> {
        let part = parts.get(of)?;
        Some(Host {
            parts,
            of,
            module: &part.module,
            nodes: part.size.nodes,
            more: MORE,
            taken: BTreeMap::new(),
            copied: BTreeSet::new(),
            holds: BTreeSet::new(),
            named: BTreeSet::new(),
        })
    }

    /// The same, where what has its one call here may make it hold no more.
    pub(crate) fn sparing(self) -> Host<'p> {
        Host { more: 0, ..self }
    }

    /// The most values that it may hold with what is put in it.
    pub(crate) fn most(&self) -> usize {
        let before = self.parts.get(self.of).map_or(0, |part| part.most);
        before.saturating_mul(2).clamp(FEW, FULL)
    }

    /// What was put in it.
    pub(crate) fn has(self) -> Has {
        Has {
            taken: self.taken.into_keys().collect(),
            copied: self.copied,
            holds: self.holds,
        }
    }

    /// What to put in the place of a call of `f` by its name, which nests no deeper than
    /// `room`. It is `handed` a lambda that is made here, or it is not.
    pub(crate) fn call(&self, f: FuncIdx, handed: bool, room: u32) -> Option<Put<'p>> {
        let part = self.fits(f, room, MOST)?;
        if self.parts.graph.place(f).in_cycle {
            return None;
        }
        let rule = match &part.body {
            Stage::Raw(_) if self.only_here(f) && self.has_room(f, part) => Rule::OneCall,
            Stage::Simple(..) if part.size.nodes <= SMALL => Rule::Small,
            Stage::Simple(..) if handed && part.size.nodes <= LAMBDA => Rule::Handed,
            Stage::Raw(_) | Stage::Simple(..) | Stage::Away => return None,
        };
        part.put(f, rule)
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
        let copied = !self.parts.graph.place(f).in_cycle && part.size.nodes <= LAMBDA;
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

    /// Note that `f`, of which a closure is made here, is called by its name.
    pub(crate) fn named(&mut self, f: FuncIdx) {
        self.named.insert(f);
    }

    /// Note that `put` was put here.
    pub(crate) fn put(&mut self, put: &Put<'p>) {
        self.nodes = self.nodes.saturating_add(put.size.nodes);
        if put.rule == Rule::OneCall || put.rule == Rule::OnceLambda {
            let at = self.at(put.func).unwrap_or_default();
            self.taken.insert(put.func, at);
        }
        self.holds.insert(put.func);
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
        let (Some(at), Some(own)) = (self.at(f), self.parts.get(self.of)) else {
            return false;
        };
        let place = self.parts.graph.place(self.of);
        let copied = own.size.nodes <= SMALL && !place.in_cycle && place.only_in.is_none();
        let nodes = self.nodes.saturating_add(part.size.nodes);
        if copied && at.halves > 0 && nodes > SMALL {
            return false;
        }
        let more = self.more.checked_shr(at.halves).unwrap_or(0);
        at.across.saturating_add(part.most) <= own.most.saturating_add(more)
    }

    /// Where `f` is here, when what names it is here.
    fn at(&self, f: FuncIdx) -> Option<At> {
        let by = self.parts.graph.place(f).only_in?;
        let of = self.parts.get(f)?.at;
        if by == self.of {
            return Some(of);
        }
        let around = self.taken.get(&by)?;
        Some(At {
            across: around.across.saturating_add(of.across),
            halves: around.halves.saturating_add(of.halves),
        })
    }
}

impl Part {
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
        })
    }
}

#[cfg(test)]
mod tests;
