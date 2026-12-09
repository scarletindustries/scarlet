//! The loaded program, and the loader that makes it from Core IR.
//!
//! When the program loads, each function's Core IR becomes register
//! instructions, once. Each construct maps to one instruction or a few, so
//! the listing reads like the Core IR it came from. Where the loader knows
//! something about an operand it picks an instruction for that: one that
//! holds a constant, or one that compares and jumps.
//!
//! A function goes through eight passes, and each hands the next a value:
//!
//! 1. [`translate`] makes its instructions, over values that have no register
//!    yet ([`Draft`]).
//! 2. [`live`] goes over them once from the end. It finds what each
//!    instruction may take from its register, and which values are ever held
//!    at once.
//! 3. [`alloc`] gives each value a register, and leaves out what that has made
//!    do nothing ([`alloc::Assigned`]).
//! 4. [`moves`] makes each tail call to a function it knows moves and a jump
//!    ([`moves::Body`]).
//! 5. [`kept`] says how much of the frame each call keeps.
//! 6. [`layout`] puts what a probe does on a miss behind the rest, where that takes
//!    a jump out of the hit ([`Fitted`]).
//! 7. [`turn`] puts the test that a loop starts with at its end too.
//! 8. [`emit`] puts every function's instructions in one array, where a jump
//!    and a call name a place in it.
//!
//! Before that, every constructor the program names is given what it is to the
//! VM: a value of one word, or the class of its cells ([`forms`]).
//!
//! A function's registers are numbered in a byte, and one that needs more than
//! there are is taken through again with its long literals made a piece at a
//! time ([`literals`]). One that still does is taken through with its long cells in pieces, and
//! with some of its values in slots ([`spill`]).
//!
//! The VM is being built one feature at a time. A function that uses
//! something not built yet still loads, as one instruction that says what it
//! needs, and only a call to it stops the run. So a program runs as far as
//! the VM has come.

use std::collections::BTreeMap;

use scarlet_ir::core_ir::{
    self, Abi, CloneName, Counted, FuncIdx, Lent, Level, LocalId, LoweredFn, MAX_PARAMS,
    OwnershipError, Program, Verified,
};
use scarlet_ir::intrinsic::Intrinsic;
use scarlet_ir::tivec::TiVec;

use crate::Audit;
use crate::frame::MAX_VALUES;
use crate::frozen::{Freezing, Frozen, NotFrozen};
use crate::heap::Ctors;
use crate::show::Types;
use crate::stop::{Broken, Limit, Missing, Stop};
use crate::value::Value;
use crate::word::{high_u32, low_u32};

mod ahead;
mod alloc;
mod emit;
mod forms;
#[macro_use]
mod ins;
mod kept;
mod layout;
mod lend;
mod literals;
mod live;
mod moves;
mod regset;
mod slots;
mod spill;
mod translate;
mod turn;
mod verify;

pub(crate) use forms::{Built, CtorOf};
pub(crate) use ins::{
    AnyDst, AnyHit, Arg, ArgList, Args, Assign, AssignList, Back, BitsOp, BlockId, CallArg,
    CallArgs, CallList, CaptureAt, Dead, DeadList, Dst, DstList, Elements, EntryPc, FieldAt,
    Fields, Gone, GoneList, Hands, Hit, HitList, Hits, How, Ins, IntSrc, IntTable, Joins, Leaves,
    Length, Lists, LookList, Looks, Makes, MaybeAnyHit, MaybeDst, MaybeHit, Near, Newline, On, Op,
    Over, Parts, Pc, PlaceList, Reg, Room, Sets, Shared, Slot, Split, SplitWide, Src, Table, Taken,
    TakenList, Takens, Uncounted, Uncounted4, WhyId,
};
pub(crate) use regset::RegSet;
pub(crate) use verify::{Checked, Unchecked};

use forms::Forms;
use ins::VReg;
use moves::{Body, Fitted};
use translate::Cells;

// Core IR as it is loaded: with every count stated.
type Arms<K> = core_ir::Arms<K, CoreExpr>;
type Atom = core_ir::Atom<Counted>;
type Callee = core_ir::Callee<Counted>;
type Cases = core_ir::Cases<CoreExpr>;
type CoreExpr = core_ir::CoreExpr<Counted>;
type CoreFn = core_ir::CoreFn<Counted>;

/// How many instructions 16 bits can name.
pub(crate) const SHORT: usize = 1 << u16::BITS;

/// A whole loaded program.
pub(crate) struct Code {
    /// Every function's instructions, one after another. The first is
    /// [`Ins::Halt`] and belongs to none, and so do the stops behind the last ([`Code::fill`]).
    pub(crate) ins: Vec<Ins<Reg>>,
    pub(crate) lists: Lists<Reg>,
    /// The strings and binaries the program spells, for a heap to read.
    pub(crate) frozen: Frozen,
    pub(crate) whys: Vec<Why>,
    pub(crate) funcs: TiVec<FuncIdx, Entry>,
    /// What a call of a value has to know of each of them.
    pub(crate) starts: Vec<Start>,
    /// Each module's toplevel in the order they run, with the entry file's
    /// last.
    pub(crate) toplevels: Vec<Entry>,
    pub(crate) main: Option<FuncIdx>,
    pub(crate) globals: u32,
    pub(crate) types: Types,
    /// The constructors that have fields, for a heap to name cells by.
    pub(crate) ctors: Ctors,
    /// The functions that an instruction is also in, the innermost first
    /// ([`LoweredFn::within`]), for whoever asks which functions a run is in.
    pub(crate) within: BTreeMap<usize, Box<[Level]>>,
    /// Each function's source name, for showing a function value.
    pub(crate) names: TiVec<FuncIdx, String>,
    /// The stdlib constructors the VM builds on its own.
    pub(crate) abi: Abi<Built>,
    pub(crate) empty: Empty,
}

/// The literals that a join of nothing gives. Every program has them.
#[derive(Clone, Copy)]
pub(crate) struct Empty {
    pub(crate) string: Value,
    pub(crate) binary: Value,
}

impl Empty {
    pub(crate) fn new(frozen: &mut Freezing<'_>) -> Result<Empty, NotFrozen> {
        Ok(Empty {
            string: Value::frozen(frozen.string("")?),
            binary: Value::frozen(frozen.binary(&[], 0)?),
        })
    }
}

impl Code {
    /// The function instruction `pc` is one of.
    pub(crate) fn function_at(&self, pc: usize) -> Option<&Entry> {
        let mut all = (&self.funcs).into_iter().chain(&self.toplevels);
        all.find(|e| (e.pc.index()..e.end.index()).contains(&pc))
    }

    /// The same, when that is not a module's toplevel.
    pub(crate) fn named_at(&self, pc: usize) -> Option<&Entry> {
        let mut all = (&self.funcs).into_iter();
        all.find(|e| (e.pc.index()..e.end.index()).contains(&pc))
    }

    /// The functions that instruction `pc` is in beside the one that it is one of, the innermost
    /// first.
    pub(crate) fn within(&self, pc: usize) -> &[Level] {
        self.within.get(&pc).map_or(&[], |all| all)
    }

    /// What `level` is called.
    pub(crate) fn name(&self, level: &Level) -> Option<String> {
        match level {
            Level::Func(f) => self.funcs.get(*f).map(|f| f.name.clone()),
            Level::Clone(CloneName { module, name }) => Some(format!("{module}.{name}")),
        }
    }

    /// The name of the function that the instruction before `pc` is in.
    pub(crate) fn name_before(&self, pc: usize) -> String {
        let entry = self.function_at(pc.saturating_sub(1));
        entry.map(|e| e.name.clone()).unwrap_or_default()
    }

    /// What is wrong with a run that comes to `pc`, behind the last instruction.
    pub(crate) fn past_end(&self, pc: usize) -> Broken {
        let func = self.name_before(pc);
        Broken::RanPastEnd { func }
    }

    /// Put stops behind the last instruction: one, and in a program with fewer than [`SHORT`] as
    /// many as it takes to have that many. The interpreter looks for an instruction of such a
    /// program without a test of its place.
    fn fill(&mut self) -> Result<(), Stop> {
        let past_end = Why::Broken(self.past_end(self.ins.len()));
        let why = add(&mut self.whys, past_end).map_err(|_| Stop::ProgramTooLong)?;
        let stop = Ins::Bad { why: WhyId(why) };
        let len = SHORT.max(self.ins.len().saturating_add(1));
        self.ins.reserve_exact(len.saturating_sub(self.ins.len()));
        self.ins.resize_with(len, || stop);
        Ok(())
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn why(&self, why: WhyId) -> Stop {
        match self.whys.get(why.0 as usize) {
            Some(Why::Broken(why)) => Stop::broken(why.clone()),
            Some(Why::Missing(what)) => Stop::missing(what.clone()),
            None => Stop::broken(Broken::NoPlace),
        }
    }
}

/// Why an [`Ins::Bad`] stops the run.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Why {
    Broken(Broken),
    Missing(Missing),
}

/// What a function reads of the closure it runs as.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
pub(crate) enum ReadsClosure {
    #[default]
    Nothing,
    /// A capture, so it has to run as a closure, and a call by name to it is
    /// refused ([`emit`]). One that reads itself and no capture is its function's value.
    Captures,
}

impl ReadsClosure {
    /// Whether the function's frame keeps the closure in a register, and so can run only as
    /// one.
    #[inline(always)]
    pub(crate) fn keeps(self) -> bool {
        self == ReadsClosure::Captures
    }
}

/// Where a loaded function starts, and what a call to it has to know.
#[derive(Debug)]
pub(crate) struct Entry {
    pub(crate) name: String,
    pub(crate) pc: EntryPc,
    /// One past its last instruction.
    pub(crate) end: Pc,
    /// How many arguments it takes. They arrive in the registers from
    /// [`FIRST`](crate::frame::FIRST) on.
    pub(crate) params: usize,
    /// How many values it gives back: one, or the parts of a tuple ([`Ins::RetParts`]).
    pub(crate) results: usize,
    /// How many registers a frame for it has.
    pub(crate) own: Room,
    /// What it reads of the closure it runs as.
    pub(crate) closure: ReadsClosure,
}

/// Where a function starts, how many arguments it takes, and whether it keeps the closure that it
/// runs as, in one word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Start(u64);

impl Start {
    const KEEPS: u32 = 1 << 31;

    pub(crate) fn of(entry: &Entry) -> Start {
        // It takes no more than `MAX_PARAMS`, and no call passes as many as this.
        let params = u32::try_from(entry.params).unwrap_or(!Start::KEEPS);
        let takes = params
            | if entry.closure.keeps() {
                Start::KEEPS
            } else {
                0
            };
        Start(u64::from(takes) << 32 | u64::from(entry.pc.0))
    }

    /// Where the function starts, when it takes so many arguments and `keeps` its closure.
    #[inline(always)]
    pub(crate) fn pc(self, params: u32, keeps: bool) -> Option<usize> {
        let takes = params | if keeps { Start::KEEPS } else { 0 };
        (high_u32(self.0) == takes).then_some(low_u32(self.0) as usize)
    }
}

/// A program loaded so that a run of it can say how often each instruction
/// ran ([`load_counted`]).
pub(crate) struct CountedCode {
    /// The program, with an [`Ins::Count`] at the head of every basic block.
    pub(crate) code: Checked,
    /// Each block, by the number its `Count` holds.
    pub(crate) blocks: Vec<Block>,
}

/// What each run of a block comes to.
#[derive(Default)]
pub(crate) struct Block {
    /// The kinds of its instructions.
    pub(crate) ops: Vec<Op>,
    /// The arguments that its calls lend.
    pub(crate) lent: u64,
}

/// Load `program` for a run that checks its heap when `audit` says. One that
/// is to check before every instruction gets an [`Ins::Audit`] in front of
/// each, and any other gets none.
pub(crate) fn load(program: Verified<'_>, audit: Audit) -> Result<Checked, Stop> {
    let extra = emit::Extra { count: None, audit };
    load_as(program.program(), &recheck(program), extra)
}

/// [`load`], with an [`Ins::Count`] at the head of every basic block. The
/// counts leave the audits out.
pub(crate) fn load_counted(program: Verified<'_>, audit: Audit) -> Result<CountedCode, Stop> {
    let mut blocks = Vec::new();
    let extra = emit::Extra {
        count: Some(&mut blocks),
        audit,
    };
    let code = load_as(program.program(), &recheck(program), extra)?;
    Ok(CountedCode { code, blocks })
}

/// A check of what the loader would run in the place of a function that it was handed.
type Recheck<'r> = &'r dyn Fn(&LoweredFn, core_ir::Body, &CoreFn) -> Result<(), OwnershipError>;

/// The check that `program` has passed.
fn recheck(
    program: Verified<'_>,
) -> impl Fn(&LoweredFn, core_ir::Body, &CoreFn) -> Result<(), OwnershipError> {
    move |f, body, core| program.in_place_of(f, body, core)
}

fn load_as(
    program: &Program,
    recheck: Recheck<'_>,
    extra: emit::Extra<'_>,
) -> Result<Checked, Stop> {
    let maps = extra.audits_each();
    let mut made = make(program, recheck, extra)?;
    made.code.fill()?;
    verify::check(made, maps)
}

/// A program's instructions before they are checked, and what they were made from.
struct Made {
    code: Code,
    funcs: TiVec<FuncIdx, Fitted>,
    toplevels: Vec<Fitted>,
    /// Where those are, the functions first.
    laid: Vec<emit::Laid>,
}

fn make(program: &Program, recheck: Recheck<'_>, extra: emit::Extra<'_>) -> Result<Made, Stop> {
    let full = |_| Stop::broken(Broken::TooManyFunctions);
    let source = &Source::new(program)?;
    let mut tables = Tables::default();
    let mut funcs = TiVec::new();
    let mut names = TiVec::new();
    for f in &program.fns {
        let this = funcs.next_idx().map_err(full)?;
        let fitted = fit(recheck, source, f, Some(this), &mut tables)?;
        funcs.push(fitted).map_err(full)?;
        names.push(f.name.clone()).map_err(full)?;
    }
    let mut toplevels = Vec::new();
    for f in program.inits.iter().chain([&program.toplevel]) {
        toplevels.push(fit(recheck, source, f, None, &mut tables)?);
    }
    if let Some(main) = program.main.and_then(|main| funcs.get(main))
        && main.body.closure.keeps()
    {
        return Err(main.called_by_name());
    }
    let placed = emit::emit(&funcs, &toplevels, extra)?;
    let mut within = BTreeMap::new();
    for ((f, fitted), laid) in (&program.fns).into_iter().zip(&funcs).zip(&placed.laid) {
        if !f.within.is_empty() {
            let body = &fitted.body;
            within.extend(body.ins.iter().enumerate().filter_map(|(at, ins)| {
                let all = within_of(f, ins, &body.lists)?;
                Some((laid.real(at)?, all))
            }));
        }
    }
    let empty = Empty::new(&mut tables.frozen).map_err(|_| Stop::ProgramTooLong)?;
    let starts = (&placed.funcs).into_iter().map(Start::of).collect();
    let code = Code {
        ins: placed.ins,
        lists: placed.lists,
        frozen: tables.frozen.finish(),
        whys: tables.whys,
        funcs: placed.funcs,
        starts,
        toplevels: placed.toplevels,
        main: program.main,
        globals: program.globals,
        within,
        types: program.types.clone(),
        ctors: source.ctors.clone(),
        names,
        abi: source.abi,
        empty,
    };
    Ok(Made {
        code,
        funcs,
        toplevels,
        laid: placed.laid,
    })
}

/// The functions that `ins` of `f` is also in. What it writes is what its line binds.
fn within_of(f: &LoweredFn, ins: &Ins<VReg>, lists: &Lists<VReg>) -> Option<Box<[Level]>> {
    let mut found = None;
    ins.operands(lists, &mut |VReg(v), role| {
        if role.writes() && found.is_none() {
            found = f.within.get(&LocalId(v));
        }
    });
    found.map(|all| all.as_slice().into())
}

/// The program being loaded, and what its constructors are to the VM.
struct Source<'p> {
    program: &'p Program,
    forms: Forms,
    ctors: Ctors,
    abi: Abi<Built>,
}

impl Source<'_> {
    fn new(program: &Program) -> Result<Source<'_>, Stop> {
        let (forms, ctors) = Forms::new(&program.types)?;
        let abi = program.abi.rename(&mut &forms).map_err(Stop::broken)?;
        Ok(Source {
            program,
            forms,
            ctors,
            abi,
        })
    }
}

/// What the program's instructions name, because an instruction has no room for
/// it.
#[derive(Default)]
struct Tables<'p> {
    frozen: Freezing<'p>,
    whys: Vec<Why>,
}

impl Tables<'_> {
    fn why(&mut self, why: Why) -> Result<WhyId, Unfit> {
        add(&mut self.whys, why).map(WhyId)
    }
}

/// Put `item` at the end of `list`, and give its number there.
fn add<T>(list: &mut Vec<T>, item: T) -> Result<u32, Unfit> {
    let number = u32::try_from(list.len()).map_err(|_| Unfit::TooLong)?;
    list.push(item);
    Ok(number)
}

/// Why a function did not load.
#[derive(Debug, PartialEq)]
enum Unfit {
    /// It needs something the VM does not run yet. The function still loads,
    /// and stops with this if it is ever called.
    Missing(Missing),
    /// It is not a function the compiler should have made. It stops with this
    /// if it is ever called.
    Broken(Broken),
    /// It is past a limit of the VM's. It stops with this if it is ever called.
    TooMany(Limit),
    /// The program has more of something than an instruction can name.
    TooLong,
}

impl From<Broken> for Unfit {
    fn from(why: Broken) -> Self {
        Unfit::Broken(why)
    }
}

impl From<NotFrozen> for Unfit {
    fn from(why: NotFrozen) -> Self {
        match why {
            NotFrozen::Full => Unfit::TooLong,
            NotFrozen::TooFewBytes => Unfit::Broken(Broken::TooFewBytes),
        }
    }
}

impl From<Missing> for Unfit {
    fn from(m: Missing) -> Self {
        Unfit::Missing(m)
    }
}

/// Take `f` as far as registers. `this` is the function's own index, which a
/// call to `self` means. A toplevel has none, and cannot call itself.
fn fit<'p>(
    recheck: Recheck<'_>,
    source: &Source<'p>,
    f: &LoweredFn,
    this: Option<FuncIdx>,
    tables: &mut Tables<'p>,
) -> Result<Fitted, Stop> {
    let name = format!("{}.{}", f.module, f.name);
    let whys = tables.whys.len();
    let lent = f.lent();
    let mut fitted = fit_core(source, &f.core, this, lent, None, tables);
    let holds_much = |fitted: &Result<Body, Unfit>| {
        fitted.as_ref().err() == Some(&Unfit::TooMany(Limit::Values))
    };
    let mut pieces = None;
    // A literal is built a piece at a time only here, so that a function with room
    // for its literals makes each at once.
    if holds_much(&fitted)
        && let Some(core) = literals::in_pieces(&f.core, &source.program.pool, PIECE)
    {
        // Nothing names what the last try gave. Its literals are this one's too.
        tables.whys.truncate(whys);
        let body = match this {
            Some(_) => core_ir::Body::Function,
            None => core_ir::Body::Toplevel,
        };
        fitted = match recheck(f, body, &core) {
            Ok(()) => fit_core(source, &core, this, lent, None, tables),
            Err(why) => Err(Broken::Unverified(Box::new(why)).into()),
        };
        pieces = Some(core);
    }
    let core = pieces.as_ref().unwrap_or(&f.core);
    for room in ROOMS {
        if holds_much(&fitted) {
            tables.whys.truncate(whys);
            let narrow = Some(Narrow { room, piece: PIECE });
            fitted = fit_core(source, core, this, lent, narrow, tables);
        }
    }
    let (params, results) = (f.core.params.len(), f.core.results.count());
    let why = match fitted {
        Ok(body) => return Ok(Fitted::new(name, params, results, body)),
        Err(Unfit::Missing(what)) => Why::Missing(what),
        Err(Unfit::Broken(why)) => Why::Broken(why),
        Err(Unfit::TooMany(of)) => Why::Missing(Missing::TooMany {
            func: name.clone(),
            of,
        }),
        Err(Unfit::TooLong) => return Err(Stop::ProgramTooLong),
    };
    let why = tables.why(why).map_err(|_| Stop::ProgramTooLong)?;
    Ok(Fitted::bad(name, params, results, lent, why))
}

/// How many elements of a literal, or fields of a cell, an instruction names when it is made or
/// taken apart in pieces. It is what one leaf of an array holds.
const PIECE: usize = 32;

/// How a function is taken through that has more values at once than registers.
#[derive(Clone, Copy)]
struct Narrow {
    /// How many of its values are to be in registers at once, but for an instruction that names
    /// more. The others are in slots.
    room: usize,
    /// How many fields each piece of a long cell has: [`PIECE`], or fewer in a test, so that a
    /// small cell is made in pieces there.
    piece: usize,
}

/// How much is tried. The first may not be few enough, because what is made on a way that stops
/// has a register that nothing had before. With the last each value has one only next to where it
/// is named, and then there are enough.
const ROOMS: [usize; 3] = [MAX_VALUES, 128, 0];

/// [`fit`] of `core`.
fn fit_core<'p>(
    source: &Source<'p>,
    core: &CoreFn,
    this: Option<FuncIdx>,
    lent: Lent,
    narrow: Option<Narrow>,
    tables: &mut Tables<'p>,
) -> Result<Body, Unfit> {
    if core.params.len() > MAX_PARAMS {
        return Err(Unfit::TooMany(Limit::Parameters));
    }
    let cells = narrow.map_or(Cells::Whole, |narrow| Cells::InPieces(narrow.piece));
    let mut draft = translate::translate(source, core, this, lent, cells, tables)?;
    match narrow {
        Some(Narrow { room, .. }) => draft = spill::spill(draft, room)?,
        None => lend::lend(&mut draft),
    }
    let misses = std::mem::take(&mut draft.misses);
    let held = live::settle(&mut draft)?;
    let mut body = moves::expand(alloc::allocate(draft, &held)?)?;
    kept::shorten(&mut body, &|func| {
        let f = source.program.fns.get(func)?;
        Some(f.core.params.len())
    });
    let mut body = layout::lay_out(body, &misses)?;
    let kept = turn::keep(&mut body);
    turn::turn(ahead::copy(body)?, kept)
}

/// Whether the VM runs built-in `i` when called with `argc` arguments. A
/// function calling any other still loads, and stops only when it runs.
fn built(i: Intrinsic, argc: usize) -> bool {
    let arity = match i {
        Intrinsic::MapNew
        | Intrinsic::InternalCellsMade
        | Intrinsic::InternalStringsAppendedInPlace
        | Intrinsic::TimeMonotonic
        | Intrinsic::TimeEpochMs
        | Intrinsic::OsArgv
        | Intrinsic::OsEnv
        | Intrinsic::OsTerminalSize => 0,
        Intrinsic::CryptoRandomBytes
        | Intrinsic::ProcessSleep
        | Intrinsic::OsExit
        | Intrinsic::IoReadFile
        | Intrinsic::CryptoSha1
        | Intrinsic::CryptoSha256
        | Intrinsic::CryptoSha512 => 1,
        Intrinsic::JsonParseBinary
        | Intrinsic::JsonKind
        | Intrinsic::JsonLen
        | Intrinsic::JsonEntries
        | Intrinsic::JsonElements
        | Intrinsic::JsonString
        | Intrinsic::JsonInt
        | Intrinsic::JsonIntText
        | Intrinsic::JsonFloat
        | Intrinsic::JsonBool
        | Intrinsic::JsonEncode => 1,
        Intrinsic::JsonField | Intrinsic::JsonIndex => 2,
        Intrinsic::HttpFraming | Intrinsic::HttpHeadersValid => 1,
        Intrinsic::HttpParseHead
        | Intrinsic::HttpParseResponseHead
        | Intrinsic::HttpHeaderGet
        | Intrinsic::HttpHeaderHas => 2,
        Intrinsic::HttpChunkDecode | Intrinsic::HttpSerializeHead => 3,
        Intrinsic::IoWriteFile | Intrinsic::CryptoHmacSha256 | Intrinsic::CryptoConstEq => 2,
        Intrinsic::CryptoP256Verify | Intrinsic::CryptoEd25519Verify => 3,
        Intrinsic::MapKeys | Intrinsic::MapValues | Intrinsic::MapSize | Intrinsic::MapToList => 1,
        Intrinsic::MapHas => 2,
        Intrinsic::ArrayPushCopies => 3,
        Intrinsic::StringInspect
        | Intrinsic::StringLength
        | Intrinsic::ArrayLength
        | Intrinsic::IntToString
        | Intrinsic::FloatFloor
        | Intrinsic::FloatCeil
        | Intrinsic::FloatRound
        | Intrinsic::FloatTruncate
        | Intrinsic::FloatToString
        | Intrinsic::BinaryFromString
        | Intrinsic::BinaryToString
        | Intrinsic::BinaryBitSize
        | Intrinsic::BinaryByteSize => 1,
        Intrinsic::BinaryToAsciiLower
        | Intrinsic::BinaryConcat
        | Intrinsic::StringConcat
        | Intrinsic::StringTrim
        | Intrinsic::StringToGraphemes
        | Intrinsic::IntFromString
        | Intrinsic::IntBitwiseNot => 1,
        Intrinsic::StringSplit
        | Intrinsic::StringJoin
        | Intrinsic::FloatFromDecimal
        | Intrinsic::StringContains
        | Intrinsic::IntBitwiseAnd
        | Intrinsic::IntBitwiseOr
        | Intrinsic::IntBitwiseXor
        | Intrinsic::IntBitwiseShiftLeft
        | Intrinsic::IntBitwiseShiftRight => 2,
        Intrinsic::BinaryParseInt
        | Intrinsic::BinaryEqIgnoreAsciiCase
        | Intrinsic::BinaryFromIntAscii => 2,
        Intrinsic::BinarySliceBits | Intrinsic::BinaryIndexOf | Intrinsic::StringReplace => 3,
        Intrinsic::AddressParse
        | Intrinsic::NetResolve
        | Intrinsic::NetListen
        | Intrinsic::NetAccept
        | Intrinsic::NetConnect
        | Intrinsic::NetLocalAddr
        | Intrinsic::NetClose
        | Intrinsic::SocketClose
        | Intrinsic::TlsClose => 1,
        Intrinsic::NetResolveUntil
        | Intrinsic::NetConnectUntil
        | Intrinsic::SocketRead
        | Intrinsic::SocketWrite
        | Intrinsic::SocketWriteParts
        | Intrinsic::TlsHandshake
        | Intrinsic::TlsRead
        | Intrinsic::TlsWrite => 2,
        Intrinsic::SocketReadUntil | Intrinsic::TlsHandshakeUntil | Intrinsic::TlsReadUntil => 3,
        _ => return false,
    };
    argc == arity
}

#[cfg(test)]
mod tests;
