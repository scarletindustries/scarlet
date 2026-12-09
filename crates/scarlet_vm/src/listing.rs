//! The loaded instructions as text, for `scarlet dis --instrs`.
//!
//! One line per instruction: its number in its function, which a jump names,
//! then the registers it writes, its kind, and the rest of it in the order its
//! fields are declared. A register is `r3`. A frame's first two are its own
//! (`frame.rs`), so its parameters start at `r2`. An operand written `move r3`
//! gives up the register's reference instead of adding one. One written `end r3` is looked at
//! and given up then, `end r3 if on` when the run goes on at the next instruction and
//! `end r3 if not` when it jumps. A register written `over r3` gives up what it holds when it
//! is written, and `drop r3` is one that a return or a tail call gives up. `s3` is a place of
//! the frame past its registers, and `lent` is what stays there. `_` is a field of a
//! cell or a piece of an array that goes to no register. A length is `3` for three
//! elements and `3..` for three or more. A constructor is its type and
//! its variant, `10.0`, and a test of one is the variant alone, because the test
//! does not look at the type: `.1` has no fields and `.1(..)` has some. `-> 7`
//! is where the instruction may continue instead of at the next one. A switch has one
//! for each place it goes, with the variants or the Ints it goes there for, `.0 .2 -> 4`
//! or `-1 7 -> 4`, and `_` is every other value. Each kind is spelt as a counted run
//! spells it (`counts.rs`), so a count can be read against a listing.

use std::collections::HashMap;
use std::fmt::{self, Write as _};

use scarlet_ir::core_ir::{ConstId, FuncIdx, GlobalSlot, Program, Whole};
use scarlet_ir::intrinsic::Intrinsic;

use crate::array::End;
use crate::binary;
use crate::code::{self, Code, Entry, Ins, Reg};
use crate::code::{
    AnyDst, AnyHit, Arg, ArgList, Args, Assign, AssignList, Back, BitsOp, BlockId, CallArg,
    CallArgs, CallList, CaptureAt, Dead, DeadList, Dst, DstList, EntryPc, FieldAt, Fields, Gone,
    GoneList, Hit, HitList, Hits, How, IntSrc, IntTable, Joins, Leaves, Length, LookList, Looks,
    Makes, MaybeAnyHit, MaybeDst, MaybeHit, Near, Newline, On, Over, Parts, Pc, PlaceList, Room,
    Sets, Shared, Slot, Split, Src, Table, Taken, TakenList, Takens, Uncounted, Uncounted4, Why,
    WhyId,
};
use crate::frame::{self, FIRST};
use crate::frozen::{Lit, LitKind};
use crate::heap::{Ctor, Layout, ReadyCtor, Unshared};
use crate::ops::NumOp;
use crate::stop::NotBuilt;
use crate::text::{self, Text};
use crate::value::{Amount, Float, IntCase, IntWord, SmallInt, Tag, Value, View};
use crate::{Audit, Stop};

/// Every function of a program as the VM loaded it.
pub struct Listing {
    fns: Vec<String>,
    toplevel: String,
}

impl Listing {
    /// The instructions of function `index`, which a Core IR listing calls
    /// `fn#index`, or `None` when the program has no such function.
    pub fn function(&self, index: usize) -> Option<&str> {
        self.fns.get(index).map(String::as_str)
    }

    /// The instructions of the entry file's toplevel.
    pub fn toplevel(&self) -> &str {
        &self.toplevel
    }
}

/// Load `program` as a run would, and list what was loaded.
pub fn listing(program: &Program) -> Result<Listing, Stop> {
    let code = code::load(crate::checked(program)?, Audit::Never)?;
    let function = |entry| function(&code, entry);
    Ok(Listing {
        fns: (&code.funcs).into_iter().map(function).collect(),
        toplevel: code.toplevels.last().map(function).unwrap_or_default(),
    })
}

fn function(code: &Code, entry: &Entry) -> String {
    let body = code.ins.get(entry.pc.index()..entry.end.index());
    let body = body.unwrap_or_default();
    // A function that did not load is one instruction, which says why.
    if let [Ins::Bad { why }] = body
        && let Some(Why::Missing(what)) = code.whys.get(why.0 as usize)
    {
        let what = NotBuilt::from(what.clone());
        return format!("; not loaded: the VM does not run {what} yet\n");
    }
    let mut out = String::new();
    // Writing to a `String` cannot fail.
    let _ = write_body(&mut out, code, entry, body);
    out
}

fn write_body(out: &mut String, code: &Code, entry: &Entry, body: &[Ins<Reg>]) -> fmt::Result {
    let (slots, params) = (frame::slots(entry.own), entry.params);
    let regs = entry.own.len().saturating_sub(slots);
    write!(out, "; loaded: {regs} registers")?;
    if slots > 0 {
        write!(out, " and {slots} slots")?;
    }
    if let Some(last) = params.checked_sub(1) {
        let s = if last == 0 { "" } else { "s" };
        write!(out, ", parameter{s} in {FIRST}")?;
        if last > 0 {
            write!(out, " to r{}", last.saturating_add(usize::from(FIRST.0)))?;
        }
    }
    out.push('\n');
    for (i, ins) in body.iter().enumerate() {
        let mut line = Line {
            code,
            entry,
            dsts: Vec::new(),
            parts: Vec::new(),
            to: None,
        };
        ins.show(&mut line);
        write!(out, "{i:>5}  ")?;
        if !line.dsts.is_empty() {
            write!(out, "{} = ", line.dsts.join(", "))?;
        }
        out.push_str(ins.op().name());
        if !line.parts.is_empty() {
            write!(out, "({})", line.parts.join(", "))?;
        }
        if let Some(to) = line.to {
            write!(out, " -> {to}")?;
        }
        out.push('\n');
    }
    Ok(())
}

/// One instruction's line, as its fields add themselves to it.
pub(crate) struct Line<'a> {
    code: &'a Code,
    entry: &'a Entry,
    dsts: Vec<String>,
    parts: Vec<String>,
    /// The number, in its function, of the instruction it may jump to.
    to: Option<usize>,
}

impl Line<'_> {
    fn part(&mut self, part: impl fmt::Display) {
        self.parts.push(part.to_string());
    }

    /// Where a switch goes, each place with what it goes there for, the first first.
    fn cases(&mut self, each: impl Iterator<Item = (Pc, String)>) {
        let mut all: Vec<(Pc, Vec<String>)> = Vec::new();
        let mut place: HashMap<usize, usize> = HashMap::new();
        for (to, of) in each {
            let at = *place.entry(to.index()).or_insert(all.len());
            match all.get_mut(at) {
                Some((_, entries)) => entries.push(of),
                None => all.push((to, vec![of])),
            }
        }
        for (to, of) in all {
            if let Some(to) = to.index().checked_sub(self.entry.pc.index()) {
                self.part(format_args!("{} -> {to}", of.join(" ")));
            }
        }
    }

    /// `reg` as one more of the registers written, or that is none.
    fn writes(&mut self, reg: Option<Reg>) {
        self.dsts.push(match reg {
            Some(reg) => reg.to_string(),
            None => "_".to_string(),
        });
    }

    /// [`Self::writes`], of one that gives up what is there.
    fn writes_over(&mut self, reg: Reg) {
        self.dsts.push(format!("over {reg}"));
    }
}

/// A field of an instruction, which adds itself to a listing's line.
pub(crate) trait Show {
    fn show(self, line: &mut Line<'_>);
}

impl fmt::Display for Reg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "r{}", self.0)
    }
}

impl fmt::Display for Arg<Reg> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.moved {
            f.write_str("move ")?;
        }
        self.reg.fmt(f)
    }
}

/// A value an instruction of `code` holds as a constant.
struct Constant<'a> {
    code: &'a Code,
    value: Value,
}

impl fmt::Display for Constant<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.value.view() {
            View::Float(x) => write!(f, "{x:?}"),
            View::Int(n) => write!(f, "{n}"),
            View::Nil => f.write_str("nil"),
            View::Bool(b) => write!(f, "{b}"),
            View::EmptyArray => f.write_str("[]"),
            View::Func(func) => write!(f, "{func}"),
            View::Nullary(v) => write!(f, "{}.{}", v.type_id.0, v.variant_idx),
            View::Frozen(lit) => f.write_str(&literal(self.code, lit)),
            // The loader makes no constant that is a cell.
            View::Cell(_) => f.write_str("a cell"),
        }
    }
}

/// A string as the program spells it, or how long a binary is.
fn literal(code: &Code, lit: Lit) -> String {
    match lit.kind() {
        LitKind::String => {
            let text = text::of_literal(&code.frozen, lit).map(Text::to_vec);
            format!("{:?}", String::from_utf8_lossy(&text.unwrap_or_default()))
        }
        LitKind::Binary => {
            let len = binary::len_of_literal(&code.frozen, lit);
            format!("{} bits", len.unwrap_or(0))
        }
    }
}

impl Show for Dst<Reg> {
    fn show(self, line: &mut Line<'_>) {
        line.writes(Some(self.0));
    }
}

impl Show for Back {
    fn show(self, line: &mut Line<'_>) {
        self.dst().show(line);
    }
}

impl Show for Over<Reg> {
    fn show(self, line: &mut Line<'_>) {
        line.writes_over(self.0);
    }
}

impl Show for AnyDst<Reg> {
    fn show(self, line: &mut Line<'_>) {
        match self.over {
            true => line.writes_over(self.reg),
            false => line.writes(Some(self.reg)),
        }
    }
}

impl Show for MaybeDst<Reg> {
    fn show(self, line: &mut Line<'_>) {
        line.writes(self.dst().map(|dst| dst.0));
    }
}

impl<const N: usize> Show for Fields<Reg, N> {
    fn show(self, line: &mut Line<'_>) {
        self.dsts().iter().for_each(|dst| dst.show(line));
    }
}

impl Show for DstList {
    fn show(self, line: &mut Line<'_>) {
        let code = line.code;
        self.dsts(&code.lists).iter().for_each(|d| d.show(line));
    }
}

impl Show for Hit<Reg> {
    fn show(self, line: &mut Line<'_>) {
        line.writes(Some(self.0));
    }
}

impl Show for AnyHit<Reg> {
    fn show(self, line: &mut Line<'_>) {
        match self.over {
            true => line.writes_over(self.reg),
            false => line.writes(Some(self.reg)),
        }
    }
}

impl Show for MaybeHit<Reg> {
    fn show(self, line: &mut Line<'_>) {
        line.writes(self.hit().map(|hit| hit.0));
    }
}

impl Show for MaybeAnyHit<Reg> {
    fn show(self, line: &mut Line<'_>) {
        match self.hit() {
            Some(hit) => hit.show(line),
            None => line.writes(None),
        }
    }
}

impl<const N: usize> Show for Hits<Reg, N> {
    fn show(self, line: &mut Line<'_>) {
        self.elements().for_each(|hit| hit.show(line));
        self.tail().show(line);
    }
}

impl Show for HitList {
    fn show(self, line: &mut Line<'_>) {
        let code = line.code;
        let Some(wide) = self.of(&code.lists) else {
            return;
        };
        wide.elements.iter().for_each(|hit| hit.show(line));
        show_split(wide.split, line);
    }
}

/// `3` for three elements and `3..` for three or more.
impl Show for Length {
    fn show(self, line: &mut Line<'_>) {
        let more = if self.more { ".." } else { "" };
        line.part(format_args!("{}{more}", self.len));
    }
}

impl Show for Near {
    fn show(self, line: &mut Line<'_>) {
        show_split(self.split(), line);
    }
}

/// The length, and which element the first register is for when that is not the first.
fn show_split(split: Split, line: &mut Line<'_>) {
    split.length.show(line);
    if split.from != 0 {
        line.part(format_args!("from {}", split.from));
    }
}

impl Show for Taken<Reg> {
    fn show(self, line: &mut Line<'_>) {
        line.part(Arg {
            reg: self.0,
            moved: true,
        });
    }
}

impl Show for IntSrc<Reg> {
    fn show(self, line: &mut Line<'_>) {
        let reg = self.reg;
        match self.ends {
            None => line.part(reg),
            Some(On::Every) => line.part(format_args!("end {reg}")),
            Some(On::Next) => line.part(format_args!("end {reg} if on")),
            Some(On::Jumping) => line.part(format_args!("end {reg} if not")),
        }
    }
}

impl Show for Gone {
    fn show(self, line: &mut Line<'_>) {
        self.regs()
            .for_each(|r| line.part(format_args!("drop {r}")));
    }
}

impl Show for GoneList {
    fn show(self, line: &mut Line<'_>) {
        let code = line.code;
        let gone = self.regs(&code.lists).iter();
        gone.for_each(|r| line.part(format_args!("drop {r}")));
    }
}

/// The fields that are one register an instruction does not write.
macro_rules! registers {
    ($($ty:ty),*) => {$(
        impl Show for $ty {
            fn show(self, line: &mut Line<'_>) {
                line.part(self.0);
            }
        }
    )*};
}

registers!(Src<Reg>, Shared<Reg>, Dead<Reg>);

impl Show for Arg<Reg> {
    fn show(self, line: &mut Line<'_>) {
        line.part(self);
    }
}

impl fmt::Display for CallArg<Reg> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self.how {
            How::Takes => "move ",
            How::Shares => "",
            How::Lends => "lend ",
        })?;
        self.reg.fmt(f)
    }
}

impl Show for CallArg<Reg> {
    fn show(self, line: &mut Line<'_>) {
        line.part(self);
    }
}

impl Show for CallArgs<Reg> {
    fn show(self, line: &mut Line<'_>) {
        self.iter().for_each(|a| line.part(a));
    }
}

impl Show for Uncounted<Reg> {
    fn show(self, line: &mut Line<'_>) {
        line.part(match self.lent {
            true => CallArg::lends(self.reg),
            false => CallArg::takes(self.reg),
        });
    }
}

impl Show for Uncounted4<Reg> {
    fn show(self, line: &mut Line<'_>) {
        self.each().into_iter().for_each(|a| a.show(line));
    }
}

impl Show for CallList {
    fn show(self, line: &mut Line<'_>) {
        let code = line.code;
        self.args(&code.lists).iter().for_each(|a| line.part(a));
    }
}

impl<const N: usize> Show for Args<Reg, N> {
    fn show(self, line: &mut Line<'_>) {
        self.iter().for_each(|a| line.part(a));
    }
}

impl<const N: usize> Show for [Dst<Reg>; N] {
    fn show(self, line: &mut Line<'_>) {
        self.into_iter().for_each(|dst| dst.show(line));
    }
}

impl<const N: usize> Show for [Taken<Reg>; N] {
    fn show(self, line: &mut Line<'_>) {
        self.into_iter().for_each(|r| r.show(line));
    }
}

impl Show for ArgList {
    fn show(self, line: &mut Line<'_>) {
        let code = line.code;
        self.args(&code.lists).iter().for_each(|a| line.part(a));
    }
}

impl<const N: usize> Show for Sets<Reg, N> {
    fn show(self, line: &mut Line<'_>) {
        self.base().show(line);
        self.layout.show(line);
        for (at, value) in self.each() {
            line.part(format_args!(".{at}: {value}"));
        }
    }
}

impl Show for AssignList {
    fn show(self, line: &mut Line<'_>) {
        let code = line.code;
        for Assign { field, value } in self.sets(&code.lists) {
            line.part(format_args!(".{field}: {value}"));
        }
    }
}

impl<const N: usize> Show for Joins<Reg, N> {
    fn show(self, line: &mut Line<'_>) {
        let taken = self.taken();
        if let Some(Taken(reg)) = taken {
            line.part(Arg::moved(reg));
        }
        let looks = self.regs().iter().skip(usize::from(taken.is_some()));
        looks.for_each(|r| line.part(r));
    }
}

impl<const N: usize> Show for Looks<Reg, N> {
    fn show(self, line: &mut Line<'_>) {
        self.regs().iter().for_each(|r| line.part(r));
    }
}

impl Show for DeadList {
    fn show(self, line: &mut Line<'_>) {
        let code = line.code;
        self.regs(&code.lists).iter().for_each(|r| line.part(r));
    }
}

impl<const N: usize> Show for Parts<Reg, N> {
    fn show(self, line: &mut Line<'_>) {
        self.dsts().iter().for_each(|dst| dst.show(line));
    }
}

impl<const N: usize> Show for Takens<Reg, N> {
    fn show(self, line: &mut Line<'_>) {
        self.regs().iter().for_each(|r| Taken(*r).show(line));
    }
}

impl Show for TakenList {
    fn show(self, line: &mut Line<'_>) {
        let code = line.code;
        self.regs(&code.lists)
            .iter()
            .for_each(|r| Taken(*r).show(line));
    }
}

impl Show for LookList {
    fn show(self, line: &mut Line<'_>) {
        let code = line.code;
        self.regs(&code.lists).iter().for_each(|r| line.part(r));
    }
}

impl Show for Pc {
    fn show(self, line: &mut Line<'_>) {
        line.to = self.index().checked_sub(line.entry.pc.index());
    }
}

impl Show for Table {
    fn show(self, line: &mut Line<'_>) {
        let entries = (0..=self.last).filter_map(|i| self.at(i, &line.code.lists.tables));
        line.cases(entries.zip(0..).map(|(to, i)| (to, format!(".{i}"))));
    }
}

/// An entry that goes where the last one does is not shown by itself.
impl Show for IntTable {
    fn show(self, line: &mut Line<'_>) {
        let other = self.other(&line.code.lists.tables);
        let ints = (0..self.table.last).zip(i64::from(self.first)..);
        let own = ints.filter_map(|(i, n)| {
            let to = self.table.at(i, &line.code.lists.tables)?;
            (Some(to) != other).then(|| (to, n.to_string()))
        });
        let other = other.map(|to| (to, "_".to_string()));
        line.cases(own.chain(other));
    }
}

impl Show for PlaceList {
    fn show(self, line: &mut Line<'_>) {
        let places = self.places(&line.code.lists).iter();
        line.cases(places.map(|(n, to)| (*to, n.to_string())));
    }
}

impl Show for EntryPc {
    fn show(self, line: &mut Line<'_>) {
        let mut funcs = (0..).map(FuncIdx).zip(&line.code.funcs);
        match funcs.find(|(_, e)| e.pc.index() == self.index()) {
            Some((func, _)) => line.part(func),
            None => line.part(format_args!("@{}", self.index())),
        }
    }
}

/// How many registers a frame has is in the listing once, at its top.
impl Show for Room {
    fn show(self, _: &mut Line<'_>) {}
}

impl Show for Value {
    fn show(self, line: &mut Line<'_>) {
        let (code, value) = (line.code, self);
        line.part(Constant { code, value });
    }
}

impl Show for Float {
    fn show(self, line: &mut Line<'_>) {
        self.value().show(line);
    }
}

impl Show for IntCase {
    fn show(self, line: &mut Line<'_>) {
        self.get().show(line);
    }
}

impl Show for IntWord {
    fn show(self, line: &mut Line<'_>) {
        self.get().show(line);
    }
}

impl Show for Amount {
    fn show(self, line: &mut Line<'_>) {
        self.get().show(line);
    }
}

impl Show for SmallInt {
    fn show(self, line: &mut Line<'_>) {
        line.part(self.get());
    }
}

impl Show for f64 {
    fn show(self, line: &mut Line<'_>) {
        line.part(format_args!("{self:?}"));
    }
}

impl Show for Ctor {
    fn show(self, line: &mut Line<'_>) {
        match line.code.ctors.name(self) {
            Some(v) => line.part(format_args!("{}.{}", v.type_id.0, v.variant_idx)),
            None => line.part(format_args!("?.{}", self.variant())),
        }
    }
}

impl Show for Layout {
    fn show(self, line: &mut Line<'_>) {
        match line.code.ctors.laid_out(self) {
            Some(v) => line.part(format_args!("{}.{}", v.type_id.0, v.variant_idx)),
            None => match self.tuple() {
                Some(len) => line.part(format_args!("{}", Whole::Tuple(len))),
                None => line.part("?"),
            },
        }
    }
}

impl Show for ReadyCtor {
    fn show(self, line: &mut Line<'_>) {
        self.layout().show(line);
    }
}

impl Show for Unshared {
    fn show(self, line: &mut Line<'_>) {
        self.layout().show(line);
    }
}

/// A variant of whatever type the value has, `.1` with no fields and `.1(..)`
/// with some.
impl Show for Tag {
    fn show(self, line: &mut Line<'_>) {
        match self.parts() {
            (variant, true) => line.part(format_args!(".{variant}(..)")),
            (variant, false) => line.part(format_args!(".{variant}")),
        }
    }
}

impl Show for Lit {
    fn show(self, line: &mut Line<'_>) {
        line.part(literal(line.code, self));
    }
}

impl Show for WhyId {
    fn show(self, line: &mut Line<'_>) {
        match line.code.whys.get(self.0 as usize) {
            Some(Why::Broken(why)) => line.part(format_args!("{why:?}")),
            Some(Why::Missing(what)) => line.part(format_args!("{what:?}")),
            None => {}
        }
    }
}

impl Show for GlobalSlot {
    fn show(self, line: &mut Line<'_>) {
        line.part(format_args!("@g{}", self.0));
    }
}

impl Show for NumOp {
    fn show(self, line: &mut Line<'_>) {
        match self {
            NumOp::Arith(op) => line.part(format_args!("{op:?}")),
            NumOp::Order(op) => line.part(format_args!("{op:?}")),
        }
    }
}

/// A constant is shown by what it is, beside this.
impl Show for ConstId {
    fn show(self, _: &mut Line<'_>) {}
}

impl Show for BlockId {
    fn show(self, line: &mut Line<'_>) {
        line.part(format_args!("block {}", self.0));
    }
}

impl Show for Newline {
    fn show(self, line: &mut Line<'_>) {
        if self.0 {
            line.part("newline");
        }
    }
}

/// The fields whose `Display` is what the listing shows.
macro_rules! displayed {
    ($($ty:ty),*) => {$(
        impl Show for $ty {
            fn show(self, line: &mut Line<'_>) {
                line.part(self);
            }
        }
    )*};
}

displayed!(u16, u32, i64, FuncIdx);

/// The fields whose `Debug` is.
macro_rules! debugged {
    ($($ty:ty),*) => {$(
        impl Show for $ty {
            fn show(self, line: &mut Line<'_>) {
                line.part(format_args!("{self:?}"));
            }
        }
    )*};
}

debugged!(BitsOp, End, Intrinsic, Makes);

impl Show for FieldAt {
    fn show(self, line: &mut Line<'_>) {
        self.index().show(line);
    }
}

impl Show for CaptureAt {
    fn show(self, line: &mut Line<'_>) {
        self.index().show(line);
    }
}

impl Show for Slot {
    fn show(self, line: &mut Line<'_>) {
        line.part(format_args!("s{}", self.0));
    }
}

impl Show for Leaves {
    fn show(self, line: &mut Line<'_>) {
        match self {
            Leaves::Nothing => {}
            Leaves::Value => line.part("lent"),
        }
    }
}
