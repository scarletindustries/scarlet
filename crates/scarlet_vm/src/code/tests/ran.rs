//! Functions run over the values they name, and over registers and slots, for the tests of the
//! passes.

use std::cmp::Ordering;

use super::super::ins::{Ins, Label, Leaves, Lists, Makes, Reg, Role, VReg};
use super::super::moves::Body;
use super::super::translate::{Draft, Step, TailTo};
use super::random::variant;
use super::targets;
use crate::frame::{self, WINDOW};
use crate::value::Tag;

/// A value in what runs below: what made it, by a number that says so, and which
/// cell it is when it is one.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Made {
    by: u64,
    cell: Option<u64>,
    /// Whether it is lent, and is a cell that something else holds.
    lent: bool,
}

fn mix(of: impl IntoIterator<Item = u64>) -> u64 {
    of.into_iter().fold(0x9E37_79B9_7F4A_7C15, |h, x| {
        (h ^ x).wrapping_mul(0x2545_F491_4F6C_DD1D).rotate_left(29)
    })
}

/// What an instruction gives is what it gives for the values it reads, so two
/// runs that read the same give the same. This says what for `dst`th of those
/// it writes.
fn gives(ins: &Ins<VReg>, read: &[u64], dst: u64) -> u64 {
    // One whose operands are in a list does the same.
    let kind = ins.op().name().trim_end_matches("Wide");
    let kind = kind.trim_end_matches("Over");
    let kind = match kind {
        "ArrayNext" => "ArrayUncons",
        kind => kind,
    };
    let kind = kind.bytes().map(u64::from);
    mix(read.iter().copied().chain(kind).chain([dst]))
}

/// Whether the comparison that `ins` jumps by holds, when its first operand stands in `order` to the
/// second. `None` is that it jumps by none.
pub(in super::super) fn holds(ins: &Ins<VReg>, order: Ordering) -> Option<bool> {
    let name = ins.op().name();
    let of = name.strip_prefix("JumpUnlessInt");
    let of = of.or_else(|| name.strip_prefix("JumpUnlessFloat"))?;
    match of.trim_end_matches('K') {
        "Eq" => Some(order.is_eq()),
        "Ne" => Some(order.is_ne()),
        "Lt" => Some(order.is_lt()),
        "Le" => Some(order.is_le()),
        "Gt" => Some(order.is_gt()),
        "Ge" => Some(order.is_ge()),
        _ => None,
    }
}

/// Where `ins` goes instead of on to the next, when it read `read`. No value in a cell
/// goes where `words` says that there is none.
fn goes(ins: &Ins<VReg>, read: &[u64], lists: &Lists<VReg>, words: &[Label]) -> Option<Label> {
    let mut to = targets(ins, lists);
    let fits = |l: &Label| read[0] % 4 == 1 || !words.contains(l);
    // One that compares has as many outcomes for any two that it reads.
    let order = read
        .first()
        .map(|a| (a % 3).cmp(&read.get(1).map_or(1, |b| b % 3)));
    if let Some(holds) = order.and_then(|order| holds(ins, order)) {
        return to.pop().filter(|_| !holds);
    }
    match ins {
        Ins::Jump { .. } => to.pop(),
        Ins::Switch { table, .. } => {
            let from = usize::try_from(variant(read[0], *table)).expect("a few");
            let all = to[from..].iter().chain(&to[..from]);
            Some(all.copied().find(fits).unwrap_or(to[from]))
        }
        // Only what is no cell has a place of its own.
        Ins::SwitchInt { table, .. } => {
            let first = u64::try_from(table.first).expect("a few");
            let past = (read[0] / 4 % 16).checked_sub(first);
            let last = u64::from(table.table.last);
            let at = past.filter(|_| !in_a_cell(Makes::Any, read[0]));
            let at = at.unwrap_or(last).min(last);
            Some(to[usize::try_from(at).expect("a few")])
        }
        Ins::SwitchIntFar { places, to, .. } => {
            let n = i64::try_from(read[0] / 4 % 16).expect("a few");
            let mut all = places.places(lists).iter();
            let case = all.find(|(k, _)| *k == n && !in_a_cell(Makes::Any, read[0]));
            Some(case.map_or(*to, |(_, to)| *to))
        }
        // Only a small Int is the one that is asked for.
        Ins::JumpUnlessInt { .. } if in_a_cell(Makes::Int, read[0]) => to.pop(),
        Ins::JumpUnlessTag { tag, .. } if !tag.is_cell() => to.pop().filter(|_| read[0] % 4 != 1),
        Ins::JumpUnlessTag { .. } => {
            let jumps = gives(ins, read, 99).is_multiple_of(3);
            to.pop().filter(|l| jumps && fits(l))
        }
        ins => to.pop().filter(|_| gives(ins, read, 99).is_multiple_of(3)),
    }
}

/// Whether a value that may be what `may` says is in a cell. Where a test can
/// find that it has no fields it is not.
fn in_a_cell(may: Makes, by: u64) -> bool {
    match may {
        Makes::NoCell => false,
        Makes::Int => by % 4 == 3,
        Makes::Lent | Makes::Any => by % 4 != 1,
    }
}

/// A run's tail calls and how it ended, each with the values it passed.
pub(in super::super) type Trace = Vec<(char, Vec<u64>)>;

const TURNS: usize = 12;

/// Run `d` over values, as it was before anything had a register.
pub(in super::super) fn run_values(d: &Draft) -> Trace {
    let mut trace = Trace::new();
    let mut values: Vec<u64> = vec![0; d.values as usize];
    for (p, i) in d.params.iter().zip(1..) {
        values[p.0 as usize] = mix([i]);
    }
    let mut at = 0;
    while trace.len() < TURNS {
        let step = &d.steps[at];
        at += 1;
        let ins = match step {
            Step::Ins(ins) => ins,
            Step::End(_) => continue,
            Step::TailCall { to, args } => {
                let args: Vec<u64> = args.iter().map(|a| values[a.0 as usize]).collect();
                trace.push(('t', args.clone()));
                if *to != TailTo::Own {
                    return trace;
                }
                for (p, v) in d.params.iter().zip(args) {
                    values[p.0 as usize] = v;
                }
                at = 0;
                continue;
            }
        };
        let mut read = Vec::new();
        let mut writes = Vec::new();
        step.operands(&d.lists, &mut |v, role| match role {
            Role::Write { .. } | Role::WriteOnHit { .. } => writes.push(v),
            Role::Drop => {}
            Role::Look | Role::End(_) | Role::Share | Role::Pass { .. } | Role::Take => {
                read.push(values[v.0 as usize]);
            }
        });
        if let Some(to) = goes(ins, &read, &d.lists, &d.words) {
            at = d.labels[to.0 as usize];
            continue;
        }
        if !ins.falls_through() {
            trace.push(('r', read));
            return trace;
        }
        if let Ins::Move { dst, src } = ins {
            values[dst.0.0 as usize] = values[src.reg.0 as usize];
            continue;
        }
        for (v, i) in writes.into_iter().zip(0..) {
            values[v.0 as usize] = gives(ins, &read, i);
        }
    }
    trace
}

/// A frame's registers and slots, and how many references there are to each cell.
struct Regs {
    regs: Vec<Option<Made>>,
    slots: Vec<Option<Made>>,
    /// The registers that hold what a slot lends, with the slot.
    lent: Vec<(usize, usize)>,
    made: u64,
}

impl Regs {
    fn cells(&self) -> impl Iterator<Item = usize> {
        let cell = |(i, m): (usize, &Option<Made>)| m.and_then(|m| m.cell).map(|_| i);
        self.regs.iter().enumerate().filter_map(cell)
    }

    /// A slot with a cell.
    fn left(&self, here: usize) -> Result<(), String> {
        let cell = |m: &Option<Made>| m.is_some_and(|m| m.cell.is_some());
        match self.slots.iter().position(cell) {
            Some(s) => Err(format!("{here}: s{s} is left with a cell")),
            None => Ok(()),
        }
    }

    /// Put `m` in slot `to`.
    fn spill(&mut self, here: usize, to: usize, m: Made) -> Result<(), String> {
        if self.slots[to].is_some_and(|m| m.cell.is_some()) {
            return Err(format!("{here}: s{to} is written over a cell"));
        }
        self.slots[to] = Some(m);
        Ok(())
    }

    /// Get what is in slot `from` for register `r`.
    fn unspill(&mut self, at: (usize, usize), from: usize, leaves: Leaves) -> Result<Made, String> {
        let (here, r) = at;
        self.lent.retain(|(of, _)| *of != r);
        let m = self.slots[from].ok_or(format!("{here}: s{from} is empty"))?;
        if m.cell.is_none() {
            return Ok(m);
        }
        if leaves == Leaves::Value {
            self.lent.push((r, from));
            return Ok(Made {
                cell: None,
                lent: true,
                ..m
            });
        }
        self.slots[from] = None;
        for (r, slot) in std::mem::take(&mut self.lent) {
            match slot == from {
                true => self.regs[r] = None,
                false => self.lent.push((r, slot)),
            }
        }
        Ok(m)
    }
}

/// Run `body` over registers, as the machine would, and say what is wrong: a
/// register read that is empty or stale, a write over a cell that does not say so, or a cell
/// that is left behind where a frame ends or starts again.
pub(in super::super) fn run_regs(body: &Body, words: &[Label]) -> Result<Trace, String> {
    let params = body.params.len();
    let mut trace = Trace::new();
    let mut f = Regs {
        regs: vec![None; WINDOW],
        slots: vec![None; frame::slots(body.own)],
        lent: Vec::new(),
        made: 0,
    };
    let at_reg = |v: VReg| usize::from(body.regs[v.0 as usize].expect("a register").0);
    let may = |v: VReg| body.kinds.get(v.0 as usize).copied().flatten();
    // What `may` be a value, which has a reference unless it is lent.
    let value = |may: Makes, by: u64, made: &mut u64| {
        *made += 1;
        let (is, lent) = (in_a_cell(may, by), may == Makes::Lent);
        let cell = (is && !lent).then_some(*made);
        let lent = is && lent;
        Made { by, cell, lent }
    };
    for ((i, p), at) in (1..).zip(&body.params).zip(0..) {
        let may = may(*p).expect("a type");
        assert!(!body.lent.has(at) || matches!(may, Makes::Lent | Makes::NoCell));
        f.regs[at_reg(*p)] = Some(value(may, mix([i]), &mut f.made));
    }
    // What the parameters hold where the function starts again.
    let again = |f: &mut Regs, here: usize| -> Result<Vec<u64>, String> {
        let left = f.cells().find(|r| !(2..params + 2).contains(r));
        if let Some(r) = left {
            return Err(format!("{here}: r{r} is left with a cell"));
        }
        f.left(here)?;
        let mixed = (0..params).find(|i| {
            let m = f.regs[i + 2].expect("it is passed");
            let (lent, held) = (m.lent, m.cell.is_some());
            lent && !body.lent.has(*i) || held && body.lent.has(*i)
        });
        if let Some(i) = mixed {
            return Err(format!("{here}: parameter {i} is not lent as it was"));
        }
        let passed = (0..params).map(|i| f.regs[i + 2].map_or(0, |m| m.by));
        Ok(passed.collect())
    };
    let mut at = 0;
    while trace.len() < TURNS {
        let ins = &body.ins[at];
        let here = at;
        if body.turned.iter().any(|turn| turn.from == here) {
            trace.push(('t', again(&mut f, here)?));
        }
        at += 1;
        let mut read = Vec::new();
        let mut takes = Vec::new();
        let mut writes = Vec::new();
        let mut jumping = Vec::new();
        // What a frame's end gives up has no number here, but a register.
        let gone: Vec<Reg> = match ins {
            Ins::RetDrop { gone, .. }
            | Ins::RetClosure { gone, .. }
            | Ins::RetParts { gone, .. }
            | Ins::RetPartsWide { gone, .. } => gone.0.regs().collect(),
            Ins::TailCallValueFew { gone, .. }
            | Ins::TailCallValue { gone, .. }
            | Ins::TailCallValueWide { gone, .. } => gone.0.highest_first().collect(),
            _ => Vec::new(),
        };
        let mut wrong = None;
        ins.operands(&body.lists, &mut |v, role| {
            let r = at_reg(v);
            match role {
                Role::Write { over } | Role::WriteOnHit { over } => writes.push((v, r, over)),
                Role::Drop => {
                    if f.regs[r].is_some_and(|m| m.lent) {
                        wrong = Some(format!("{here}: r{r} is lent and given up"));
                    }
                    takes.push(r);
                }
                Role::Look | Role::End(_) | Role::Share | Role::Pass { .. } | Role::Take => {
                    let lent = f.regs[r].is_some_and(|m| m.lent);
                    if lent && role.gives_away() && !ins.moves() {
                        wrong = Some(format!("{here}: r{r} is lent and handed on"));
                    }
                    let held = f.regs[r].is_some_and(|m| m.cell.is_some());
                    if held && matches!(ins, Ins::FieldLent { .. }) {
                        wrong = Some(format!("{here}: r{r} is not lent"));
                    }
                    match f.regs[r] {
                        Some(m) => read.push(m),
                        None => wrong = Some(format!("{here}: r{r} is empty")),
                    }
                    let ends = matches!(role, Role::End(_));
                    let cell = f.regs[r].is_some_and(|m| m.cell.is_some());
                    if role.gives_away() && (cell || ends) {
                        takes.push(r);
                    }
                    if let Role::End(on) = role
                        && on.jumping()
                    {
                        jumping.push(r);
                    }
                }
            }
        });
        // Each move reads its own.
        if let Some(wrong) = wrong {
            return Err(wrong);
        }
        let by: Vec<u64> = read.iter().map(|m| m.by).collect();
        if let Ins::Jump { to } = ins {
            at = body.labels[to.0 as usize];
            if at == 0 {
                trace.push(('t', again(&mut f, here)?));
            }
            continue;
        }
        if let Ins::Enter { .. } = ins {
            // Those that hold a cell are the callee's parameters, as far as
            // there are any.
            let cells: Vec<usize> = f.cells().collect();
            let passed: Vec<u64> = (2..)
                .map_while(|r| f.regs.get(r).copied().flatten())
                .map(|m| m.by)
                .collect();
            if let Some(r) = cells.iter().find(|r| **r >= passed.len() + 2) {
                return Err(format!("{here}: r{r} is left with a cell"));
            }
            f.left(here)?;
            trace.push(('t', passed));
            return Ok(trace);
        }
        let mut to = goes(ins, &by, &body.lists, words);
        // The test for a constructor that jumps where the function's first does not.
        if let Ins::JumpIfTag {
            src,
            tag,
            to: there,
        } = ins
        {
            let turn = body.turned.iter().find(|turn| turn.test == here);
            let first = &body.ins[turn
                .map(|turn| turn.kept + turn.test - turn.from)
                .expect("a turn")];
            let same = |of: VReg, is: Tag| at_reg(of) == at_reg(src.0) && is == *tag;
            match first {
                Ins::JumpUnlessTag { src, tag, .. } if same(src.0, *tag) => {
                    let jumps = goes(first, &by, &body.lists, words).is_some();
                    to = (!jumps).then_some(*there);
                }
                first => return Err(format!("{here}: no opposite of {first:?}")),
            }
        }
        // It goes on where the first would jump, and jumps behind what it does.
        let mut hit = None;
        if let Some(there) = ins.hit() {
            if to.is_some() {
                continue;
            }
            hit = Some(body.labels[there.0 as usize]);
        }
        if let Some(to) = to {
            jumping.iter().for_each(|r| f.regs[*r] = None);
            at = body.labels[to.0 as usize];
            if at == 0 {
                trace.push(('t', again(&mut f, here)?));
            }
            continue;
        }
        if !ins.falls_through() {
            takes.extend(gone.iter().map(|r| usize::from(r.0)));
            if let Some(r) = f.cells().find(|r| ins.leaves_frame() && !takes.contains(r)) {
                return Err(format!("{here}: r{r} is left with a cell"));
            }
            if ins.leaves_frame() {
                f.left(here)?;
            }
            trace.push(('r', by));
            return Ok(trace);
        }
        let moved = |m: Made, taken: bool, made: &mut u64| {
            // A share is a reference more to the same cell. Here each reference
            // is told apart, so that one that is lost or had twice shows.
            if m.cell.is_none() && !m.lent || taken {
                return m;
            }
            *made += 1;
            Made {
                cell: Some(*made),
                lent: false,
                ..m
            }
        };
        let written: Vec<Made> = match ins {
            Ins::Move { src, .. } | Ins::MoveOver { src, .. } => {
                vec![moved(read[0], src.moved, &mut f.made)]
            }
            Ins::Move2 { .. } | Ins::Move3 { .. } => read,
            Ins::Spill { to, .. } => {
                f.spill(here, usize::from(to.0), read[0])?;
                Vec::new()
            }
            Ins::Unspill { from, leaves, .. } => {
                let at = (here, writes[0].1);
                vec![f.unspill(at, usize::from(from.0), *leaves)?]
            }
            ins => (0..)
                .zip(&writes)
                .map(|(i, (v, ..))| {
                    let by = gives(ins, &by, i);
                    let may = ins.makes().min(may(*v).expect("a type"));
                    value(may, by, &mut f.made)
                })
                .collect(),
        };
        for r in takes {
            f.regs[r] = None;
        }
        let over = |r: &usize| writes.iter().any(|(_, w, _)| w == r);
        let lends = matches!(ins, Ins::Unspill { .. });
        f.lent.retain(|(r, _)| lends || !over(r));
        for ((_, r, over), m) in writes.into_iter().zip(written) {
            let cell = f.regs[r].is_some_and(|m| m.cell.is_some());
            if cell && !over {
                return Err(format!("{here}: r{r} is written over a cell"));
            }
            f.regs[r] = Some(m);
        }
        let mut cells: Vec<u64> = f
            .regs
            .iter()
            .filter_map(|m| m.and_then(|m| m.cell))
            .collect();
        let all = cells.len();
        cells.sort_unstable();
        cells.dedup();
        if cells.len() < all {
            return Err(format!("{here}: two registers have one reference"));
        }
        at = hit.unwrap_or(at);
    }
    Ok(trace)
}
