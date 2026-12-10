//! Records that are taken apart in front of a branch.
//!
//! [`Counter::made_again`] takes a record apart in front of an update of it, and looks no further up
//! than to the branch that the update is in. But a field may be read in front of that branch, as `t.top` is in
//! `match t.top { Disk(_, next) -> T(..t, top: next), Empty -> T(..t, errors: t.errors + 1) }`. It is counted
//! there, and what the branch then takes apart is something that the record holds too.
//!
//! So where a record is over on every way on from a branch, with no call in front of that, it is taken apart
//! where it is first read, and a way that updates it makes a new one. That is done when no way is dearer for it, but
//! for a way out of a loop. That may take as much more as a turn of the loop takes less.

use std::collections::{BTreeMap, BTreeSet};

use super::{Counter, Live, Read, calls_one, is_wide, price, read_of};
use crate::nodes;
use crate::program::InternalLinkError;
use crate::spine::Frame;
use crate::tail_args::reads;
use crate::{Atom, CoreBind, CoreExpr, LocalId, Pass, PrimOp, Takes, VariantRef};

/// A record that is read in front of a branch.
struct Record {
    local: LocalId,
    variant: VariantRef,
    /// How many fields it has.
    all: usize,
    /// Where in the spine the first of the reads is.
    at: usize,
    /// The field that each local is which is read there.
    front: BTreeMap<LocalId, u16>,
}

/// What is done with a record on one way on from a branch.
struct Way {
    /// The fields that are read on it or in front of it.
    read: BTreeSet<u16>,
    /// How many reads are on it.
    behind: usize,
    /// How many parts of the record it takes apart that the record holds too, and how many arrays it
    /// cuts.
    held: usize,
    cut: usize,
    ends: Ends,
    /// Whether it ends in a call of the function that it is in.
    turns: bool,
}

/// How a record is over.
enum Ends {
    /// It is updated, and these fields are set.
    Updated(BTreeSet<u16>),
    Dropped,
}

/// What was done on a way up to some place.
#[derive(Clone)]
struct So {
    /// The field that each local is which is one of the record.
    fields: BTreeMap<LocalId, u16>,
    behind: usize,
    /// Those that fields are read of, with one of the reads and the fields that all of them are of.
    parts: BTreeMap<LocalId, (Read, BTreeSet<u16>)>,
    /// Those that a probe is given.
    cut: BTreeSet<LocalId>,
    /// Those of both kinds that were when the record was read last.
    before: BTreeSet<LocalId>,
    /// What is named for anything else, and what is kept there.
    named: Live,
    kept: Live,
}

impl Way {
    /// Whether it is one that a record is taken apart for.
    fn is_for(&self) -> bool {
        match self.ends {
            Ends::Updated(_) => true,
            Ends::Dropped => self.held > 0 || self.cut > 0,
        }
    }

    /// Whether the field is needed on it.
    fn needs(&self, field: u16) -> bool {
        self.read.contains(&field)
            || match &self.ends {
                Ends::Updated(sets) => !sets.contains(&field),
                Ends::Dropped => false,
            }
    }

    /// About how many machine instructions it runs for the record, which has `all` fields and is read
    /// `front` times in front of the branch, as it is.
    fn price(&self, all: usize, front: usize) -> usize {
        let front = front.saturating_mul(price::READ);
        let reads = self.behind.saturating_mul(price::READ);
        let held = self.held.saturating_mul(price::HELD);
        let again = price::made_again(all);
        let behind = match &self.ends {
            Ends::Updated(sets) => {
                let updated = price::update(sets.len()).saturating_add(reads);
                let updated = updated.saturating_add(held);
                // It may be made again on the way, which then gives up what the record held.
                match again.saturating_add(price::LEAST) < updated {
                    true => again.saturating_add(self.held.saturating_mul(price::DROP)),
                    false => updated,
                }
            }
            Ends::Dropped => reads.saturating_add(held).saturating_add(price::DROP),
        };
        let cut = self.cut.saturating_mul(price::CUT);
        front.saturating_add(behind).saturating_add(cut)
    }

    /// The same when the record is taken apart in front of the branch.
    fn price_apart(&self, all: usize) -> usize {
        let fields = (0..=u16::MAX).take(all);
        let dropped = fields.filter(|field| !self.needs(*field)).count();
        let made = match &self.ends {
            Ends::Updated(_) => price::made_again(all),
            Ends::Dropped => price::apart(all),
        };
        made.saturating_add(dropped.saturating_mul(price::DROP))
    }
}

impl Record {
    /// Whether it is cheaper to take it apart in front of all of `ways`. No way is dearer then, but for
    /// one out of a loop, which may take as much more as a turn of the loop takes less.
    fn pays(&self, ways: &[Way]) -> bool {
        let old = |way: &Way| way.price(self.all, self.front.len());
        let gain = |way: &Way| old(way).saturating_sub(way.price_apart(self.all));
        let turns = ways.iter().filter(|way| way.is_for() && way.turns);
        let turn = turns.map(gain).min().unwrap_or(0);
        let no_dearer = |way: &Way| {
            let more = match way.is_for() || way.turns {
                true => 0,
                false => turn,
            };
            way.price_apart(self.all) <= old(way).saturating_add(more)
        };
        let gains = |way: &Way| way.is_for() && gain(way) > price::LEAST;
        ways.iter().all(no_dearer) && ways.iter().any(gains)
    }
}

impl Counter<'_> {
    /// `e`, which is behind `spine`, with each record that is read there taken apart there for what
    /// comes behind, when `e` is a branch and that is cheaper.
    pub(super) fn ahead(
        &mut self,
        spine: &mut Vec<Frame>,
        mut e: CoreExpr,
    ) -> Result<CoreExpr, InternalLinkError> {
        let branches = match &e {
            CoreExpr::If { .. } | CoreExpr::Switch { .. } | CoreExpr::Probe { .. } => true,
            CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
            CoreExpr::Let { .. }
            | CoreExpr::LetParts { .. }
            | CoreExpr::SetGlobal { .. }
            | CoreExpr::Join { .. }
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. }
            | CoreExpr::NoArm => false,
        };
        if !branches {
            return Ok(e);
        }
        let straight = spine.iter().rev().take_while(|frame| goes_on(frame));
        let read = straight.filter_map(|frame| frame.reads().map(|(_, of, _)| of));
        let records: BTreeSet<LocalId> = read.collect();
        for local in records {
            // Each one that is taken apart makes more locals.
            if is_wide(&self.locals) {
                break;
            }
            let Some(record) = self.read_in_front(local, spine)? else {
                continue;
            };
            let mut ways = Vec::new();
            let so = So {
                fields: record.front.clone(),
                behind: 0,
                parts: BTreeMap::new(),
                cut: BTreeSet::new(),
                before: BTreeSet::new(),
                named: Live::new(),
                kept: Live::new(),
            };
            if self.ways(local, &e, so, &mut ways)? && record.pays(&ways) {
                self.take_apart(&record, spine, &mut e);
            }
        }
        Ok(e)
    }

    /// `local` as a record that is read in `spine`, when it can be taken apart there.
    fn read_in_front(
        &mut self,
        local: LocalId,
        spine: &[Frame],
    ) -> Result<Option<Record>, InternalLinkError> {
        let Some((variant, all)) = self.record(local)? else {
            return Ok(None);
        };
        if self.is_live(&Live::new(), local) {
            return Ok(None);
        }
        let mut at = spine.len();
        let mut front = BTreeMap::new();
        for (i, frame) in spine.iter().enumerate().rev() {
            match frame.reads() {
                Some((field, of, is)) if of == local => {
                    front.insert(is, field);
                    at = i;
                }
                _ if !goes_on(frame) || self.lets_by(frame, local).is_none() => break,
                _ => {}
            }
        }
        Ok(Some(Record {
            local,
            variant,
            all,
            at,
            front,
        }))
    }

    /// Add to `ways` each way on through `e`, with `so` done in front of it. Gives whether `record` is
    /// over on every one of them, with no call in front of that, and is not made again of what is
    /// also somewhere else.
    fn ways(
        &mut self,
        record: LocalId,
        mut e: &CoreExpr,
        mut so: So,
        ways: &mut Vec<Way>,
    ) -> Result<bool, InternalLinkError> {
        loop {
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    if let Atom::Update { base, sets, .. } = rhs
                        && *base == record
                    {
                        return self.updated_there(record, sets, body, so, ways);
                    }
                    if matches!(rhs, Atom::Call { .. }) {
                        return Ok(self.dropped_there(record, e, so, ways));
                    }
                    match read_of(rhs) {
                        Some((field, of)) if of == record => {
                            so.fields.insert(bind.id, field);
                            so.behind = so.behind.saturating_add(1);
                            so.before = so.parts.keys().chain(&so.cut).copied().collect();
                        }
                        _ => self.seen(bind, rhs, &mut so)?,
                    }
                    e = body;
                }
                CoreExpr::Join { id, body, cont, .. } => {
                    let read = reads(body);
                    if calls_one(body) || !self.reached.contains(id) {
                        return Ok(self.dropped_there(record, e, so, ways));
                    }
                    so.kept.extend(read.iter().copied());
                    so.named.extend(read);
                    e = cont;
                }
                CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
                CoreExpr::LetParts { .. }
                | CoreExpr::SetGlobal { .. }
                | CoreExpr::Ret(_)
                | CoreExpr::RetParts(_)
                | CoreExpr::TailCall { .. }
                | CoreExpr::Jump { .. } => {
                    return Ok(self.dropped_there(record, e, so, ways));
                }
                CoreExpr::NoArm => return Ok(true),
                CoreExpr::If { then, els, .. } => {
                    return Ok(self.ways(record, then, so.clone(), ways)?
                        && self.ways(record, els, so, ways)?);
                }
                CoreExpr::Probe {
                    op,
                    args,
                    hit,
                    miss,
                    ..
                } => {
                    let mut found = so.clone();
                    for (i, l) in args.iter().enumerate() {
                        match op.takes(i) == Takes::Keeps && so.fields.contains_key(l) {
                            true => found.cut.insert(*l),
                            false => found.named.insert(*l),
                        };
                    }
                    so.named.extend(args);
                    return Ok(self.ways(record, hit, found, ways)?
                        && self.ways(record, miss, so, ways)?);
                }
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default,
                } => {
                    let says = self.says(cases);
                    let arms = cases.arms().into_iter().chain(default.as_deref());
                    for (says, arm) in says.into_iter().zip(arms) {
                        let so = so.clone();
                        if !self.in_case(*scrut, says, |cx| cx.ways(record, arm, so, ways))? {
                            return Ok(false);
                        }
                    }
                    return Ok(*scrut != record);
                }
            }
        }
    }

    /// Note in `so` what `rhs`, which is what `bind` is, reads.
    fn seen(&mut self, bind: &CoreBind, rhs: &Atom, so: &mut So) -> Result<(), InternalLinkError> {
        match self.part_read(bind, rhs)? {
            Some(read) if so.fields.contains_key(&read.cell) => {
                let part = so.parts.entry(read.cell);
                let (_, fields) = part.or_insert_with(|| (read, BTreeSet::new()));
                fields.insert(read.field);
            }
            _ => rhs.for_each_use(|l, takes| {
                so.named.insert(l);
                if takes == Takes::Keeps {
                    so.kept.insert(l);
                }
            }),
        }
        Ok(())
    }

    /// [`Self::ways`], where `record` is updated with `sets` and `body` is behind that.
    fn updated_there(
        &mut self,
        record: LocalId,
        sets: &[(u16, LocalId)],
        body: &CoreExpr,
        mut so: So,
        ways: &mut Vec<Way>,
    ) -> Result<bool, InternalLinkError> {
        let live = self.read_behind(body);
        let is_set = |field: u16| sets.iter().any(|(i, _)| *i == field);
        let kept = so.fields.iter().filter(|(_, field)| !is_set(**field));
        let given = sets.iter().map(|(_, l)| *l).chain(kept.map(|(l, _)| *l));
        let given: Vec<(LocalId, Takes)> = given.map(|l| (l, Takes::Keeps)).collect();
        let mut elsewhere = live.clone();
        elsewhere.extend(&so.kept);
        let shares = self.passes(&given, &elsewhere)?;
        so.named.extend(sets.iter().map(|(_, l)| *l));
        let shares = shares.iter().any(|x| x.pass == Pass::Copy);
        if shares || so.named.contains(&record) || live.contains(&record) {
            return Ok(false);
        }
        let is_held = |cell: LocalId| so.fields.get(&cell).is_some_and(|i| is_set(*i));
        let ends = Ends::Updated(sets.iter().map(|(i, _)| *i).collect());
        ways.push(self.way(&so, &live, is_held, ends, self.turns(body)));
        Ok(true)
    }

    /// [`Self::ways`], where `record` has to be over in front of `e`.
    fn dropped_there(&self, record: LocalId, e: &CoreExpr, so: So, ways: &mut Vec<Way>) -> bool {
        let live = self.read_behind(e);
        let is_held = |cell: LocalId| so.before.contains(&cell);
        ways.push(self.way(&so, &live, is_held, Ends::Dropped, self.turns(e)));
        !so.named.contains(&record) && !live.contains(&record)
    }

    /// The way that `so` was done on, with `live` read behind, where the record holds what `is_held`.
    fn way(
        &self,
        so: &So,
        live: &Live,
        is_held: impl Fn(LocalId) -> bool,
        ends: Ends,
        turns: bool,
    ) -> Way {
        let ended = |cell: LocalId| {
            let over = !so.named.contains(&cell) && !self.is_live(live, cell);
            over && is_held(cell)
        };
        let apart = |(cell, (read, fields)): &(&LocalId, &(Read, BTreeSet<u16>))| {
            ended(**cell) && (read.by_case || self.pays(read.whole, fields.len()))
        };
        Way {
            read: so.fields.values().copied().collect(),
            behind: so.behind,
            held: so.parts.iter().filter(apart).count(),
            cut: so.cut.iter().filter(|cell| ended(**cell)).count(),
            ends,
            turns,
        }
    }

    /// Whether `e` ends in a call of the function that it is in.
    fn turns(&self, e: &CoreExpr) -> bool {
        let mut turns = false;
        nodes::each_ref(e, &mut |e| {
            if let CoreExpr::TailCall { callee, .. } = e {
                turns |= self
                    .calls
                    .this
                    .is_some_and(|this| nodes::is_self(*callee, this.of));
            }
        });
        turns
    }

    /// What is read in `e` and in what it jumps to.
    fn read_behind(&self, e: &CoreExpr) -> Live {
        let mut read = reads(e);
        nodes::each_ref(e, &mut |e| {
            if let CoreExpr::Jump { to, .. } = e {
                read.extend(self.entered.get(to).into_iter().flatten());
            }
        });
        read
    }

    /// Take `record` apart in `spine`, in front of `e`.
    fn take_apart(&mut self, record: &Record, spine: &mut Vec<Frame>, e: &mut CoreExpr) {
        let Record {
            local,
            variant,
            all,
            ..
        } = *record;
        let mut is: BTreeMap<u16, LocalId> = record.front.iter().map(|(l, i)| (*i, *l)).collect();
        let mut types = BTreeMap::new();
        nodes::each_ref(e, &mut |e| {
            if let CoreExpr::Let { bind, rhs, .. } = e
                && let Some((field, of)) = read_of(rhs)
                && of == local
            {
                types.insert(field, bind.ty);
            }
        });
        let mut more = Vec::new();
        for field in (0..=u16::MAX).take(all) {
            if is.contains_key(&field) {
                continue;
            }
            let ty = types.get(&field).copied().unwrap_or(self.any);
            let Ok(id) = self.locals.push(ty) else {
                return;
            };
            is.insert(field, id);
            self.unread.insert(id);
            more.push(Frame::Let {
                bind: CoreBind::new(id, ty),
                rhs: Atom::prim(PrimOp::Field(field), vec![local]),
            });
        }
        let mut names: BTreeMap<LocalId, LocalId> = BTreeMap::new();
        nodes::each(e, &mut |e| {
            while let CoreExpr::Let { bind, rhs, body } = e
                && let Some((field, of)) = read_of(rhs)
                && of == local
                && let Some(l) = is.get(&field)
            {
                names.insert(bind.id, *l);
                *e = std::mem::replace(&mut **body, CoreExpr::NoArm);
            }
            if let CoreExpr::Let { rhs, .. } = e
                && let Atom::Update { base, sets, .. } = rhs
                && *base == local
            {
                let mut fields = is.clone();
                fields.extend(sets.iter().copied());
                let fields = fields.into_values().collect();
                *rhs = Atom::Ctor { variant, fields };
            }
        });
        nodes::each(e, &mut |e| {
            nodes::rename(e, &|l| names.get(&l).copied().unwrap_or(l));
        });
        let behind = spine.split_off(record.at);
        let (reads, rest): (Vec<Frame>, Vec<Frame>) = behind
            .into_iter()
            .partition(|frame| frame.field_of(local).is_some());
        spine.extend(reads);
        spine.extend(more);
        spine.extend(rest);
    }
}

/// Whether `frame` is a line that calls nothing.
fn goes_on(frame: &Frame) -> bool {
    matches!(frame, Frame::Let { .. }) && !frame.calls()
}
