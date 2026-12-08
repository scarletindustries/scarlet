//! Every function's instructions in one array.
//!
//! A jump and a call by name hold the place they go to, so the interpreter
//! looks no function up to run one it knows. Places are given out in a first
//! pass, because a function may call one that comes after it. A function that
//! reads captures finds them only when it runs as a closure, so a call by name
//! to one is refused here, where what every callee reads is known.

use std::collections::BTreeMap;

use scarlet_ir::core_ir::FuncIdx;
use scarlet_ir::tivec::TiVec;

use super::ins::{
    Assign, Back, Callee, Dst, Gone, GoneList, Ins, Label, Lists, Makes, OwnRoom, Place, Places,
    RetGives, SplitWide, Src, Table, TailGives, Taken, Unplaced, VReg,
};
use super::moves::{Body, Fitted};
use super::regset::RegSet;
use super::{Block, BlockId, Entry, EntryPc, Pc, Reg, Room};
use crate::Audit;
use crate::frame::{Link, RESULT};
use crate::stop::{Broken, Stop};

/// The instructions a load puts in that the program does not have.
pub(super) struct Extra<'a> {
    /// Where to list the blocks, for a load that counts them. Each starts
    /// with an [`Ins::Count`].
    pub(super) count: Option<&'a mut Vec<Block>>,
    /// When the run is to audit its heap. A load for one that is to do it
    /// before every instruction has an [`Ins::Audit`] in front of each, the
    /// `Count`s among them, and an [`Ins::AuditMade`] for each value whose type
    /// says what it may be: after the instruction that writes it, and where
    /// the function starts for a parameter.
    pub(super) audit: Audit,
}

impl Extra<'_> {
    pub(super) fn audits_each(&self) -> bool {
        match self.audit {
            Audit::EachInstruction => true,
            Audit::Never | Audit::AtEnd => false,
        }
    }
}

/// The program's instructions, and where each function's are.
pub(super) struct Placed {
    pub(super) ins: Vec<Ins<Reg>>,
    pub(super) lists: Lists<Reg>,
    pub(super) funcs: TiVec<FuncIdx, Entry>,
    pub(super) toplevels: Vec<Entry>,
    /// Where each function's instructions are, the functions first and then the toplevels.
    pub(super) laid: Vec<Laid>,
}

/// Where the instructions of one function are.
pub(super) struct Laid {
    /// Where each starts, with what was put in front of it.
    starts: Vec<u32>,
    /// Where each is itself.
    real: Vec<u32>,
}

impl Laid {
    /// Where instruction `at` is.
    pub(super) fn real(&self, at: usize) -> Option<usize> {
        self.real.get(at).map(|pc| *pc as usize)
    }

    /// Every place from where instruction `at` starts to where it is.
    pub(super) fn pcs(&self, at: usize) -> std::ops::RangeInclusive<u32> {
        match (self.starts.get(at), self.real.get(at)) {
            (Some(start), Some(real)) => *start..=*real,
            (Some(_) | None, _) => std::ops::RangeInclusive::new(1, 0),
        }
    }

    /// The instruction that a jump to `pc` goes to.
    pub(super) fn index_of(&self, pc: u32) -> Option<usize> {
        self.starts.binary_search(&pc).ok()
    }
}

pub(super) fn emit(
    funcs: &TiVec<FuncIdx, Fitted>,
    toplevels: &[Fitted],
    mut extra: Extra<'_>,
) -> Result<Placed, Stop> {
    let mut ins = vec![Ins::Halt { src: Taken(RESULT) }];
    let mut end = ins.len();
    let mut blocks = 0usize;
    // First where each function starts and where in it each instruction goes.
    let mut plan = |f: &Fitted| {
        let plan = Plan::new(&f.body, end, &mut blocks, &extra)?;
        end = plan.end;
        Ok::<Plan, Stop>(plan)
    };
    let mut func_plans = TiVec::new();
    for f in funcs {
        let full = |_| Stop::broken(Broken::TooManyFunctions);
        func_plans.push(plan(f)?).map_err(full)?;
    }
    let mut top_plans = Vec::new();
    for f in toplevels {
        top_plans.push(plan(f)?);
    }
    let mut out = Out {
        funcs,
        plans: &func_plans,
        lists: Lists::default(),
        gone: BTreeMap::new(),
        extra: &mut extra,
    };
    ins.reserve_exact(end.saturating_sub(ins.len()));
    let mut laid = Vec::new();
    for (f, plan) in funcs.into_iter().zip(&func_plans) {
        laid.push(out.write(&mut ins, &f.body, plan)?);
    }
    for (f, plan) in toplevels.iter().zip(&top_plans) {
        laid.push(out.write(&mut ins, &f.body, plan)?);
    }
    let lists = out.lists;
    let entry = |(f, plan): (&Fitted, &Plan)| {
        Ok::<Entry, Stop>(Entry {
            name: f.name.clone(),
            pc: EntryPc(position(plan.start)?),
            end: Pc(position(plan.end)?),
            params: f.params,
            results: f.results,
            own: f.body.own,
            closure: f.body.closure,
        })
    };
    Ok(Placed {
        ins,
        lists,
        laid,
        funcs: funcs
            .into_iter()
            .zip(&func_plans)
            .map(entry)
            .collect::<Result<_, _>>()?,
        toplevels: toplevels
            .iter()
            .zip(&top_plans)
            .map(entry)
            .collect::<Result<_, _>>()?,
    })
}

/// `at` as an instruction's place, when a place can name one so far on.
fn position(at: usize) -> Result<u32, Stop> {
    let place = u32::try_from(at).ok().filter(|at| *at < Link::PLACES);
    place.ok_or(Stop::ProgramTooLong)
}

/// Where one function's instructions go.
struct Plan {
    start: usize,
    end: usize,
    /// Where each instruction starts, which is at the first of what was put in
    /// front of it. A jump to it goes there.
    places: Vec<u32>,
    /// The block each instruction is the first of, for a load that counts
    /// them.
    heads: Vec<Option<BlockId>>,
}

impl Plan {
    fn new(body: &Body, start: usize, blocks: &mut usize, extra: &Extra<'_>) -> Result<Plan, Stop> {
        let mut heads = vec![None; body.ins.len()];
        if extra.count.is_some() {
            for (head, starts) in heads.iter_mut().zip(block_heads(body)) {
                if starts {
                    *head = Some(BlockId(position(*blocks)?));
                    *blocks = blocks.saturating_add(1);
                }
            }
        }
        // An audit goes in front of a count as well as of the instruction.
        let (each, with_count) = if extra.audits_each() { (2, 4) } else { (1, 2) };
        let mut end = start;
        let mut places = Vec::with_capacity(body.ins.len());
        let hit = hit(body);
        for (i, (ins, head)) in body.ins.iter().zip(&heads).enumerate() {
            places.push(position(end)?);
            end = end.saturating_add(if head.is_some() { with_count } else { each });
            if extra.audits_each() {
                let params = if i == 0 { audits(body, None).len() } else { 0 };
                end = end.saturating_add(params);
                let found = hit.filter(|(at, _)| *at == i);
                end = end.saturating_add(found.map_or(0, |(_, ins)| audits(body, Some(ins)).len()));
                end = end.saturating_add(behind(body, ins).len());
            }
        }
        position(end)?;
        Ok(Plan {
            start,
            end,
            places,
            heads,
        })
    }
}

/// Whether each instruction of `body` is the first of a basic block.
///
/// A block starts at the function's first instruction, at every instruction a
/// jump names, and after every instruction that may continue anywhere but at
/// the next one. So an instruction runs only when its block's head has, and
/// when it has run, the rest of the block does, unless the run stops.
fn block_heads(body: &Body) -> Vec<bool> {
    let mut heads = vec![false; body.ins.len()];
    let mut head = |i: usize| {
        if let Some(h) = heads.get_mut(i) {
            *h = true;
        }
    };
    head(0);
    for (i, ins) in body.ins.iter().enumerate() {
        let mut jumps = false;
        ins.targets(&body.lists, &mut |l| {
            jumps = true;
            if let Some(to) = body.labels.get(l.0 as usize) {
                head(*to);
            }
        });
        if jumps || !ins.falls_through() {
            head(i.saturating_add(1));
        }
    }
    heads
}

/// The instructions so far, and everything that says what a name in one of
/// them means.
struct Out<'a, 'x> {
    funcs: &'a TiVec<FuncIdx, Fitted>,
    plans: &'a TiVec<FuncIdx, Plan>,
    lists: Lists<Reg>,
    /// The number of each set in [`Lists::gone`].
    gone: BTreeMap<RegSet, GoneList>,
    extra: &'a mut Extra<'x>,
}

impl Out<'_, '_> {
    fn write(&mut self, out: &mut Vec<Ins<Reg>>, body: &Body, plan: &Plan) -> Result<Laid, Stop> {
        for ins in &body.ins {
            if let Ins::TailCallValueFew { gone, .. }
            | Ins::TailCallValue { gone, .. }
            | Ins::TailCallValueWide { gone, .. } = ins
            {
                self.number(*gone)?;
            }
        }
        let at = At {
            funcs: self.funcs,
            plans: self.plans,
            gone: &self.gone,
            body,
            plan,
            start: EntryPc(position(plan.start)?),
            regs: position(self.lists.regs.len())?,
            args: position(self.lists.args.len())?,
            calls: position(self.lists.calls.len())?,
            dsts: position(self.lists.dsts.len())?,
            sets: position(self.lists.sets.len())?,
            tables: position(self.lists.tables.len())?,
            places: position(self.lists.places.len())?,
            splits: position(self.lists.splits.len())?,
        };
        let stop = |why| unplaced(at.funcs, why);
        for list in &body.lists.regs {
            let regs: Result<Box<[Reg]>, _> = list.iter().map(|r| at.reg(*r)).collect();
            self.lists.regs.push(regs.map_err(stop)?);
        }
        for list in &body.lists.args {
            let args = list.iter().map(|a| Place::place(*a, &at));
            let args: Result<Box<[_]>, _> = args.collect();
            self.lists.args.push(args.map_err(stop)?);
        }
        for list in &body.lists.calls {
            let args = list.iter().map(|a| Place::place(*a, &at));
            let args: Result<Box<[_]>, _> = args.collect();
            self.lists.calls.push(args.map_err(stop)?);
        }
        for list in &body.lists.dsts {
            let dsts = list.iter().map(|d| Place::place(*d, &at));
            let dsts: Result<Box<[_]>, _> = dsts.collect();
            self.lists.dsts.push(dsts.map_err(stop)?);
        }
        for list in &body.lists.sets {
            let sets = list.iter().map(|s| {
                Ok(Assign {
                    field: s.field,
                    value: Place::place(s.value, &at)?,
                })
            });
            let sets: Result<Box<[_]>, _> = sets.collect();
            self.lists.sets.push(sets.map_err(stop)?);
        }
        let tables = body.lists.tables.iter().map(|to| at.label(*to));
        let tables: Result<Vec<_>, _> = tables.collect();
        self.lists.tables.extend(tables.map_err(stop)?);
        for list in &body.lists.places {
            let places = list.iter().map(|(n, to)| Ok((*n, at.label(*to)?)));
            let places: Result<Box<[_]>, _> = places.collect();
            self.lists.places.push(places.map_err(stop)?);
        }
        for list in &body.lists.splits {
            let elements = list.elements.iter();
            let elements = elements.map(|hit| Place::place(*hit, &at));
            let elements: Result<Box<[_]>, _> = elements.collect();
            self.lists.splits.push(SplitWide {
                split: list.split,
                elements: elements.map_err(stop)?,
            });
        }
        let each = self.extra.audits_each();
        let audit = each.then_some(Ins::Audit);
        let made = |out: &mut Vec<Ins<Reg>>, of: &dyn Fn() -> Vec<Ins<VReg>>| {
            if each {
                for check in of() {
                    out.push(check.place(&at).map_err(stop)?);
                }
            }
            Ok::<(), Stop>(())
        };
        made(out, &|| audits(body, None))?;
        let mut block = Block::default();
        let mut real = Vec::with_capacity(body.ins.len());
        let hit = hit(body);
        for (i, (ins, head)) in body.ins.iter().zip(&plan.heads).enumerate() {
            if let Some((_, ins)) = hit.filter(|(at, _)| *at == i) {
                made(out, &|| audits(body, Some(ins)))?;
            }
            if let Some(number) = head {
                Self::close(self.extra, &mut block);
                out.extend(audit);
                out.push(Ins::Count { block: *number });
            }
            if self.extra.count.is_some() {
                block.ops.push(ins.op());
                block.lent = block.lent.saturating_add(ins.lends(&body.lists));
            }
            out.extend(audit);
            real.push(position(out.len())?);
            out.push(ins.place(&at).map_err(stop)?);
            made(out, &|| behind(body, ins))?;
        }
        Self::close(self.extra, &mut block);
        let starts = plan.places.clone();
        Ok(Laid { starts, real })
    }

    /// Give a set of registers its number, when it has none yet.
    fn number(&mut self, TailGives(regs): TailGives) -> Result<(), Stop> {
        if !self.gone.contains_key(&regs) {
            let at = u16::try_from(self.lists.gone.len()).map_err(|_| Stop::ProgramTooLong)?;
            self.lists.gone.push(regs.highest_first().collect());
            self.gone.insert(regs, GoneList(at));
        }
        Ok(())
    }

    /// Put `block` on the list of blocks, for a load that has one.
    fn close(extra: &mut Extra<'_>, block: &mut Block) {
        if let Some(blocks) = &mut extra.count
            && !block.ops.is_empty()
        {
            blocks.push(std::mem::take(block));
        }
    }
}

/// The checks of what `ins` writes, or of the parameters of `body`.
fn audits(body: &Body, ins: Option<&Ins<VReg>>) -> Vec<Ins<VReg>> {
    let mut checks = Vec::new();
    let mut check = |v: VReg, made: Makes| {
        // A register that a tail call moves to has a number no value has.
        let kind = body.kinds.get(v.0 as usize).copied().flatten();
        let may = made.min(kind.unwrap_or(Makes::Any));
        if matches!(may, Makes::NoCell | Makes::Int) {
            checks.push(Ins::AuditMade { src: Src(v), may });
        }
    };
    match ins {
        None => body.params.iter().for_each(|p| check(*p, Makes::Any)),
        Some(ins) => ins.operands(&body.lists, &mut |v, role| {
            if role.writes() {
                check(v, ins.makes());
            }
        }),
    }
    checks
}

/// The checks that go behind `ins`. What one that jumps on a hit writes is checked where it jumps to.
fn behind(body: &Body, ins: &Ins<VReg>) -> Vec<Ins<VReg>> {
    match ins.hit() {
        Some(_) => Vec::new(),
        None => audits(body, Some(ins)),
    }
}

/// Where the loop of `body` jumps on a hit, and an instruction that does.
fn hit(body: &Body) -> Option<(usize, &Ins<VReg>)> {
    body.turned.iter().find_map(|turn| {
        let ins = body.ins.get(turn.test)?;
        let Label(hit) = ins.hit()?;
        let at = body.labels.get(hit as usize)?;
        Some((*at, ins))
    })
}

/// How the load stops for an instruction that gets no place.
fn unplaced(funcs: &TiVec<FuncIdx, Fitted>, why: Unplaced) -> Stop {
    match why {
        Unplaced::NoPlace => Stop::broken(Broken::NoPlace),
        Unplaced::NeedsClosure(func) => match funcs.get(func) {
            Some(f) => f.called_by_name(),
            None => Stop::broken(Broken::NoPlace),
        },
    }
}

/// What the names in one function's instructions mean.
struct At<'a> {
    funcs: &'a TiVec<FuncIdx, Fitted>,
    plans: &'a TiVec<FuncIdx, Plan>,
    gone: &'a BTreeMap<RegSet, GoneList>,
    body: &'a Body,
    plan: &'a Plan,
    start: EntryPc,
    /// How many lists the functions before this one have.
    regs: u32,
    args: u32,
    calls: u32,
    dsts: u32,
    sets: u32,
    tables: u32,
    places: u32,
    splits: u32,
}

impl Places<Reg> for At<'_> {
    fn reg(&self, r: VReg) -> Result<Reg, Unplaced> {
        let reg = self.body.regs.get(r.0 as usize).copied().flatten();
        reg.ok_or(Unplaced::NoPlace)
    }

    fn label(&self, l: Label) -> Result<Pc, Unplaced> {
        let i = self.body.labels.get(l.0 as usize);
        let place = i.and_then(|i| self.plan.places.get(*i));
        place.copied().map(Pc).ok_or(Unplaced::NoPlace)
    }

    fn entry(&self, Callee(f): Callee) -> Result<EntryPc, Unplaced> {
        let (Some(callee), Some(plan)) = (self.funcs.get(f), self.plans.get(f)) else {
            return Err(Unplaced::NoPlace);
        };
        if callee.body.closure.keeps() {
            return Err(Unplaced::NeedsClosure(f));
        }
        let start = u32::try_from(plan.start);
        start.map(EntryPc).map_err(|_| Unplaced::NoPlace)
    }

    fn own_entry(&self) -> EntryPc {
        self.start
    }

    fn own(&self, OwnRoom(of): OwnRoom) -> Room {
        of.unwrap_or(self.body.own)
    }

    fn back(&self, dst: Reg, of: OwnRoom) -> Back {
        Back::new(self.own(of), Dst(dst))
    }

    fn ret(&self, RetGives(gone): RetGives) -> Gone {
        gone
    }

    fn reg_list(&self, i: u32) -> Result<u32, Unplaced> {
        list(self.body.lists.regs.get(i as usize), self.regs, i)
    }

    fn arg_list(&self, i: u32) -> Result<u32, Unplaced> {
        list(self.body.lists.args.get(i as usize), self.args, i)
    }

    fn call_list(&self, i: u32) -> Result<u32, Unplaced> {
        list(self.body.lists.calls.get(i as usize), self.calls, i)
    }

    fn dst_list(&self, i: u32) -> Result<u32, Unplaced> {
        list(self.body.lists.dsts.get(i as usize), self.dsts, i)
    }

    fn set_list(&self, i: u32) -> Result<u32, Unplaced> {
        list(self.body.lists.sets.get(i as usize), self.sets, i)
    }

    fn table(&self, table: Table) -> Result<Table, Unplaced> {
        let last = table.first.checked_add(u32::from(table.last));
        let last = last.ok_or(Unplaced::NoPlace)?;
        let found = self.body.lists.tables.get(last as usize);
        list(found, self.tables, last)?;
        Ok(Table {
            first: list(found, self.tables, table.first)?,
            ..table
        })
    }

    fn place_list(&self, i: u32) -> Result<u32, Unplaced> {
        list(self.body.lists.places.get(i as usize), self.places, i)
    }

    fn gone(&self, TailGives(gone): TailGives) -> Result<GoneList, Unplaced> {
        self.gone.get(&gone).copied().ok_or(Unplaced::NoPlace)
    }

    fn split_list(&self, i: u32) -> Result<u32, Unplaced> {
        list(self.body.lists.splits.get(i as usize), self.splits, i)
    }
}

/// The number in the whole program of a function's own list `i`, which is
/// `found`, with `before` of them in the functions before it.
fn list<L>(found: Option<&L>, before: u32, i: u32) -> Result<u32, Unplaced> {
    let number = found.and_then(|_| before.checked_add(i));
    number.ok_or(Unplaced::NoPlace)
}

#[cfg(test)]
mod tests;
