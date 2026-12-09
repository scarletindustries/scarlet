//! The interpreter, which runs loaded instructions.
//!
//! Frames live on a stack the VM owns, not on Rust's, so a deep recursion in
//! a Scarlet program uses memory and never overflows anything. A frame is
//! registers on that stack and nothing else (`frame.rs`). The loop holds the
//! running frame's registers as one array, where it is on the stack, and the
//! place in the code. It cannot make the stack longer, so a call that needs
//! more of it leaves the loop, which starts again at that call.
//!
//! The compiler states every count, and the interpreter does what it states (`docs/vm-design.md`,
//! "Memory"). A register, a global, a field and an argument each hold one reference to their
//! value. Where a value goes on to somewhere new its instruction either adds a reference or takes
//! the register's, and where it ends an instruction gives that up: a `Drop`, one that writes over
//! it and says so, or a return that names its register. Nothing else does. A write asks nothing
//! of what was there, and a frame that ends leaves its registers as they are, so what is in a
//! register that nothing holds is stale, and nothing reads it (`frame.rs`). That this comes out
//! even is checked before a program runs (`code::verify`).
//! If a count is wrong all the same, the instruction that takes or gives up
//! a reference to a cell already freed stops the run with `Broken::DeadCell`.

use scarlet_ir::core_ir::{GlobalSlot, MAX_PARAMS, MAX_PARTS};

use crate::array::{self, End, Flat, Joined, Seq, Stored, Tried, flat};
use crate::bigint;
use crate::binary::{self, Behind};
use crate::code::CallArg;
use crate::code::{
    AnyDst, AnyHit, Arg, Args, AssignList, Back, BitsOp, CallArgs, CallList, Checked, Code,
    CountedCode, Dead, Dst, Elements, Entry, FieldAt, Fields, Gone, Hands, Hit, Hits, Ins, IntSrc,
    Joins, Makes, MaybeAnyHit, MaybeDst, MaybeHit, Near, Op, Reg, Room, SHORT, Sets, Split,
    SplitWide, Src, Taken,
};
use crate::counts::Counts;
use crate::eq;
use crate::float;
use crate::frame::{
    self, CLOSURE, FIRST, Given, LINK, Link, POISONS, RESULT, WINDOW, Window, window,
};
use crate::heap::{
    Cell, DeadCell, Fault, Heap, Kind, Layout, NotCopied, Opened, STRIDE, Shape, Unshared,
};
use crate::host::Host;
use crate::int;
use crate::map;
use crate::ops::{Arith, Compare, Order};
use crate::stop::{BadProgram, Broken, Missing, Stopped, Trace, fault};
use crate::text::{self, Sole};
use crate::value::{Float, IntCase, Value};
use crate::word::to_usize;
use crate::{Audit, Stop};

mod fetch;
mod rest;

use fetch::Fetch;
use rest::{Rest, Span, empty_cell, not_an_array};

// The handlers of the operator instructions. Each takes its operands out of
// the registers, does its operator in place when it can, and asks the one slow
// path of its kind when it cannot. The operator is a constant in every use, so
// nothing looks at it as a program runs.

/// What an instruction does that the program may ask too much of, or else the stop of the run
/// there. What can only stop for a mistake of the compiler or the VM leaves the loop with `?`,
/// which a [`Stop`] cannot.
macro_rules! or_stop {
    ($pc:ident, $base:ident, $does:expr) => {
        match $does {
            Ok(done) => done,
            Err(stop) => {
                let after = At {
                    pc: $pc,
                    base: $base,
                };
                return Err(Halted::at(after, stop));
            }
        }
    };
}

/// A new cell of `$shape` in `$dst`, given what `$given` hands on.
///
/// The operands are gone over twice. First each value that is shared gets its reference. Then the
/// values go from the registers to the cell, once there is one, so a cell that is refused has taken
/// nothing. One in the space of a freed one is a straight line, which has no [`Stop`] to look for.
macro_rules! new_cell {
    ($win:ident, $rest:ident, $pc:ident, $base:ident, $dst:ident, $shape:expr, $given:ident) => {{
        for a in $given.hands() {
            $win.add(&mut $rest.heap, a)?;
        }
        let shape = $shape;
        if !new_cell_in_freed($win.lend(), $rest, $dst, shape, $given) {
            or_stop!(
                $pc,
                $base,
                new_cell_at_end($win.lend(), $rest, $dst, shape, $given)
            );
        }
    }};
}

/// [`new_cell`] of a constructor that takes each of its few fields.
macro_rules! new_ctor {
    ($win:ident, $rest:ident, $pc:ident, $base:ident, $dst:ident, $ctor:ident, $fields:ident) => {{
        let fields = $fields.hands().map(|a| $win.hand(a));
        match $rest.heap.ctor_in_freed(*$ctor, fields) {
            Some(v) => $win.put(*$dst, v),
            None => or_stop!(
                $pc,
                $base,
                new_cell_at_end($win.lend(), $rest, $dst, $ctor.shape(), $fields)
            ),
        }
    }};
}

macro_rules! int {
    ($win:ident, $rest:ident, $pc:ident, $base:ident, $dst:ident, $a:ident, $b:ident, $op:expr) => {{
        let (x, y) = ($win.look_int($a), $win.look_int($b));
        match int::fast($op, x, y) {
            Some(v) => $win.put(*$dst, v),
            None => or_stop!(
                $pc,
                $base,
                int_slow($win.lend(), $rest, $dst, $op, (x, y), ($a, Some($b)))
            ),
        }
    }};
}

macro_rules! int_k {
    ($win:ident, $rest:ident, $pc:ident, $base:ident, $dst:ident, $a:ident, $k:ident, $op:expr) => {{
        let x = $win.look_int($a);
        match int::fast_k($op, x, $k) {
            Some(v) => $win.put(*$dst, v),
            None => or_stop!(
                $pc,
                $base,
                int_slow($win.lend(), $rest, $dst, $op, (x, $k.value()), ($a, None))
            ),
        }
    }};
}

macro_rules! int_by {
    ($win:ident, $rest:ident, $pc:ident, $base:ident, $dst:ident, $a:ident, $by:ident, $goes:ident, $op:expr) => {{
        let x = $win.look_int($a);
        match x.$goes($by) {
            Some(v) => $win.put(*$dst, v),
            None => or_stop!(
                $pc,
                $base,
                int_slow($win.lend(), $rest, $dst, $op, (x, $by.value()), ($a, None))
            ),
        }
    }};
}

macro_rules! int_k_first {
    ($win:ident, $rest:ident, $pc:ident, $base:ident, $dst:ident, $k:ident, $a:ident, $goes:ident, $op:expr) => {{
        let y = $win.look_int($a);
        match y.$goes($k) {
            Some(v) => $win.put(*$dst, v),
            None => or_stop!(
                $pc,
                $base,
                int_slow($win.lend(), $rest, $dst, $op, ($k.value(), y), ($a, None))
            ),
        }
    }};
}

macro_rules! int_holds {
    ($win:ident, $rest:ident, $a:ident, $b:ident, $op:expr) => {{
        let (x, y) = ($win.look_int($a), $win.look_int($b));
        match x.both_words(y) {
            Some((x, y)) => $op.holds(x.cmp(&y)),
            None => int_compare_slow($win.lend(), $rest, $op, (x, y), ($a, Some($b)))?,
        }
    }};
}

macro_rules! int_holds_k {
    ($win:ident, $rest:ident, $a:ident, $k:ident, $op:expr) => {{
        let x = $win.look_int($a);
        // A small Int is the only Int with its word.
        if matches!($op, Compare::Eq | Compare::Ne) && x.bits() == $k.value().bits() {
            matches!($op, Compare::Eq)
        } else {
            match x.int_word() {
                Some(x) => $op.holds(x.cmp(&$k)),
                None => int_compare_slow($win.lend(), $rest, $op, (x, $k.value()), ($a, None))?,
            }
        }
    }};
}

macro_rules! float {
    ($win:ident, $dst:ident, $a:ident, $b:ident, $op:expr) => {{
        match float::fast($op, $win.look($a), $win.look($b)) {
            Some(v) => $win.put(*$dst, v),
            None => float_slow($win.lend(), $dst, $op, $a.into(), $b.into())?,
        }
    }};
}

macro_rules! float_k {
    ($win:ident, $dst:ident, $a:ident, $k:ident, $op:expr) => {{
        match float::fast($op, $win.look($a), $k.value()) {
            Some(v) => $win.put(*$dst, v),
            None => float_slow($win.lend(), $dst, $op, $a.into(), $k.into())?,
        }
    }};
}

macro_rules! float_k_first {
    ($win:ident, $dst:ident, $k:ident, $a:ident, $op:expr) => {{
        match float::fast($op, $k.value(), $win.look($a)) {
            Some(v) => $win.put(*$dst, v),
            None => float_slow($win.lend(), $dst, $op, $k.into(), $a.into())?,
        }
    }};
}

macro_rules! float_holds {
    ($win:ident, $rest:ident, $a:ident, $b:ident, $op:expr) => {{
        match float::fast_compare($op, $win.look($a), $win.look($b)) {
            Some(holds) => holds,
            None => float_compare_slow($win.lend(), $op, $a.into(), $b.into())?,
        }
    }};
}

macro_rules! float_holds_k {
    ($win:ident, $rest:ident, $a:ident, $k:ident, $op:expr) => {{
        match float::fast_compare($op, $win.look($a), $k.value()) {
            Some(holds) => holds,
            None => float_compare_slow($win.lend(), $op, $a.into(), $k.into())?,
        }
    }};
}

macro_rules! store_bool {
    ($win:ident, $rest:ident, $dst:ident, $holds:ident($a:ident, $b:ident), $op:expr) => {{
        let holds = $holds!($win, $rest, $a, $b, $op);
        $win.put(*$dst, Value::bool(holds))
    }};
}

macro_rules! jump {
    ($win:ident, $rest:ident, $pc:ident, $to:ident, $holds:ident($a:ident, $b:ident), $op:expr) => {
        if !$holds!($win, $rest, $a, $b, $op) {
            $pc = $to.index();
        }
    };
}

pub(crate) struct Machine<'c, 'h> {
    /// Every frame's registers.
    stack: Vec<Value>,
    /// How many registers the stack may have. It is [`MAX_STACK`], but in
    /// tests.
    stack_limit: usize,
    rest: Rest<'c, 'h>,
}

/// How many registers a stack may have, which is 32 GiB of them. Where a frame
/// starts is a number of 32 bits. A callee starts no more than the longest frame
/// above its caller, so that number is exact for it too.
const MAX_STACK: usize = u32::MAX as usize - u16::MAX as usize;

/// An instruction, and the frame it is to run in.
#[derive(Clone, Copy)]
struct At {
    pc: usize,
    base: u32,
}

/// Why the loop came back.
enum Pause {
    /// The run ended, with this value.
    Done(Value),
    /// The call in front of `after` needs a window past the stack's end, for
    /// a callee that starts at `up`. It has done nothing yet, so it can run again.
    NeedStack { after: At, up: u32 },
    /// The instruction in front of `after` is one that the loop leaves to the machine: one that
    /// moves a value to a slot of its frame, which is `own` long, or from one, or one that calls
    /// or returns from a function that gives back parts.
    Aside { after: At, own: Room },
}

/// What [`Machine::grow`] did to the stack.
#[derive(Debug, PartialEq)]
enum Grown {
    Longer,
    /// Nothing. It was long enough.
    HadRoom,
}

/// Why the loop stopped the run.
struct Halted {
    stop: Stop,
    /// Where, behind the instruction, when it is something to say of the program.
    after: Option<At>,
}

impl Halted {
    #[cold]
    #[inline(never)]
    fn at(after: At, stop: Stop) -> Halted {
        let after = match stop {
            Stop::BadProgram(_) | Stop::OutputClosed | Stop::Exit(_) => None,
            Stop::NotBuiltYet(_)
            | Stop::HeapFull
            | Stop::StackFull
            | Stop::NoRoomToAudit
            | Stop::ProgramTooLong
            | Stop::TooManyConstructors => Some(after),
        };
        Halted { stop, after }
    }
}

impl From<BadProgram> for Halted {
    #[cold]
    #[inline(never)]
    fn from(bad: BadProgram) -> Halted {
        let stop = bad.into();
        Halted { stop, after: None }
    }
}

impl From<DeadCell> for Halted {
    #[cold]
    #[inline(never)]
    fn from(dead: DeadCell) -> Halted {
        BadProgram::from(dead).into()
    }
}

/// A run that reached its program's end, holding the value of the last thing
/// it ran and that value's reference. Only [`Machine::run`] makes one, so
/// whatever takes one knows the run did not stop part way.
pub(crate) struct Ended {
    last: Value,
}

impl<'c, 'h> Machine<'c, 'h> {
    pub(crate) fn new(code: &'c Checked, host: &'h mut dyn Host) -> Self {
        Machine {
            stack: Vec::new(),
            stack_limit: MAX_STACK,
            rest: Rest {
                code,
                tables: &code.lists.tables,
                starts: &code.starts,
                host,
                globals: vec![Value::NIL; code.globals as usize],
                env: None,
                ran: Vec::new(),
                heap: Heap::new(code.ctors.clone(), code.frozen.clone()),
            },
        }
    }

    /// A machine for a counted load, which counts each run of each block.
    pub(crate) fn counting(counted: &'c CountedCode, host: &'h mut dyn Host) -> Self {
        let mut machine = Machine::new(&counted.code, host);
        machine.rest.ran = vec![0; counted.blocks.len()];
        machine
    }

    /// Run every module's toplevel in order, then `main` if the program has
    /// one. The result holds the value of the last thing run, which is
    /// `main`'s, or the entry toplevel's for a script.
    pub(crate) fn run(&mut self) -> Result<Ended, Stopped> {
        let code = self.rest.code;
        let mut last = Value::NIL;
        for top in &code.toplevels {
            // Given up first, so that while a call runs every reference the
            // run holds is one an audit is told of.
            self.rest.release(last)?;
            last = self.call(top, &[])?;
        }
        if let Some(main) = code.main {
            self.rest.release(last)?;
            let main = code.funcs.get(main).ok_or(Missing::NoFunc(main));
            last = self.call(main.map_err(Stop::missing)?, &[])?;
        }
        self.rest.let_go_of_handles();
        Ok(Ended { last })
    }

    /// Call `entry` with `args` and run until it returns. The arguments'
    /// references pass to the callee, and the result's passes to the caller.
    fn call(&mut self, entry: &Entry, args: &[Value]) -> Result<Value, Stopped> {
        let at = At {
            pc: entry.pc.index(),
            base: 0,
        };
        // Nothing called this frame, so it returns to the code's first
        // instruction, the `Halt`, which takes the result from `RESULT`.
        let link = Link::new(0, Back::new(Room(0), Dst(RESULT)));
        self.grow(0)?;
        let win = window(&mut self.stack, 0);
        let mut win = win.ok_or_else(|| Stop::from(lost_window()))?;
        win.start(link);
        win.receive_all(args);
        self.go_on(at)
    }

    /// Run from `at` until the frame at the bottom of the stack returns.
    fn go_on(&mut self, mut at: At) -> Result<Value, Stopped> {
        loop {
            let (stack, rest) = (self.stack.as_mut_slice(), &mut self.rest);
            match steps(stack, rest, at).map_err(|halted| self.stopped(halted))? {
                Pause::Done(v) => return Ok(v),
                Pause::NeedStack { after, up } => {
                    let grown = self.grow(up);
                    let grown = grown.map_err(|stop| Halted::at(after, stop));
                    match grown.map_err(|halted| self.stopped(halted))? {
                        Grown::Longer => {}
                        // A call that has its room and asks for more would ask
                        // for ever.
                        Grown::HadRoom => return Err(Stop::from(lost_window()).into()),
                    }
                    at = At {
                        pc: after.pc.wrapping_sub(1),
                        base: after.base,
                    };
                }
                Pause::Aside { after, own } => {
                    let next = self.aside(after, own);
                    at = next.map_err(|halted| self.stopped(halted))?;
                }
            }
        }
    }

    /// Do the instruction in front of `after`, in a frame of `own`, that the loop left. Gives where
    /// the run goes on.
    fn aside(&mut self, after: At, own: Room) -> Result<At, Halted> {
        let ins = self.rest.code.ins.get(after.pc.wrapping_sub(1));
        if let Some(Ins::CallPartsWide { .. }) = ins {
            let grown = self.grow(after.base.wrapping_add(own.below()));
            grown.map_err(|stop| Halted::at(after, stop))?;
        }
        let (stack, rest) = (self.stack.as_mut_slice(), &mut self.rest);
        match parts_aside(stack, rest, after, own) {
            Some(next) => next,
            None => self.move_slots(after, own),
        }
    }

    /// Do the slot move in front of `after`, in a frame of `own`, and those straight behind it.
    /// Gives where the run goes on.
    fn move_slots(&mut self, after: At, own: Room) -> Result<At, Halted> {
        let base = after.base;
        let grown = self.grow(base.wrapping_add(own.below()));
        grown.map_err(|stop| Halted::at(after, stop))?;
        let mut pc = after.pc.wrapping_sub(1);
        let code = self.rest.code;
        while let Some(ins) = code.ins.get(pc)
            && let Some(moved) = move_slot(&mut self.stack, base, ins)
        {
            moved.ok_or_else(lost_window)?;
            pc = pc.wrapping_add(1);
        }
        Ok(At { pc, base })
    }

    /// Make the stack long enough for a window at `base`, and a little longer
    /// than that, so that a deep recursion asks seldom.
    #[cold]
    #[inline(never)]
    fn grow(&mut self, base: u32) -> Result<Grown, Stop> {
        let len = self.stack.len();
        let needs = (base as usize).saturating_add(WINDOW);
        if needs > self.stack_limit {
            return Err(Stop::StackFull);
        }
        if needs <= len {
            return Ok(Grown::HadRoom);
        }
        let to = needs.saturating_add(needs / 16).min(self.stack_limit);
        let more = to.saturating_sub(len);
        // The first asks for as much again as there is, and the system may
        // have less than that and still enough.
        let had = self.stack.try_reserve(more);
        had.or_else(|_| self.stack.try_reserve_exact(more))
            .map_err(|_| Stop::StackFull)?;
        // Nothing reads a register before something is written there.
        self.stack.resize(to, Value::POISON);
        Ok(Grown::Longer)
    }

    /// `halted`, with the functions that the run was in when it is known where. A function that a
    /// tail call or the compiler has put another in the place of is not among them, and neither is
    /// a module's toplevel, which no program names.
    #[cold]
    #[inline(never)]
    fn stopped(&self, halted: Halted) -> Stopped {
        let Halted { stop, after } = halted;
        let trace = after.map(|after| self.trace(after)).unwrap_or_default();
        Stopped { stop, trace }
    }

    /// The functions of the frames from the one that `after` is in. A name is looked for among all
    /// the program's functions, so those that are not shown are only counted.
    fn trace(&self, after: At) -> Trace {
        let (mut pc, mut base) = (after.pc.wrapping_sub(1), after.base);
        let mut trace = Trace::default();
        loop {
            for level in self.rest.code.within(pc) {
                match self.rest.code.name(level) {
                    Some(name) if trace.names.len() < Trace::SHOWN => trace.names.push(name),
                    Some(_) | None => trace.more = trace.more.saturating_add(1),
                }
            }
            let named = trace.names.len() < Trace::SHOWN;
            if named {
                let func = self.rest.code.named_at(pc);
                trace.names.extend(func.map(|e| e.name.clone()));
            } else {
                trace.more = trace.more.saturating_add(1);
            }
            match frame::caller(&self.stack, base) {
                Some(caller) => (pc, base) = (caller.pc, caller.base),
                None => {
                    if !named && self.rest.code.named_at(pc).is_none() {
                        trace.more = trace.more.saturating_sub(1);
                    }
                    return trace;
                }
            }
        }
    }

    /// A finished run's last value as `println` shows it, or `None` for
    /// `Nil`. Gives up the value's reference.
    pub(crate) fn shown(&mut self, ended: Ended) -> Result<Option<String>, Stop> {
        let v = ended.last;
        if v.bits() == Value::NIL.bits() {
            return Ok(None);
        }
        let shown = self.rest.show(v);
        self.rest.release(v)?;
        Ok(Some(String::from_utf8_lossy(&shown?).into_owned()))
    }

    /// Give up everything a finished run still holds: its result, every
    /// global, `os.env`'s map and the constants made. Nothing can run after
    /// this.
    fn let_go(&mut self, ended: Ended) -> Result<(), DeadCell> {
        let rest = &mut self.rest;
        rest.release(ended.last)?;
        for v in std::mem::take(&mut rest.globals) {
            rest.release(v)?;
        }
        if let Some(env) = rest.env.take() {
            rest.heap.release(env)?;
        }
        rest.heap.let_go_of_constants()
    }

    /// What a finished run of `counted` counted. This is the machine
    /// [`Self::counting`] made for it. The run reached its end, so every
    /// block that was entered ran to its last instruction, and each
    /// instruction in it ran as often as the block did.
    pub(crate) fn counts(&self, counted: &CountedCode, _: &Ended) -> Result<Counts, Stop> {
        let mut ran = [0u64; Op::ALL.len()];
        let mut lent = 0u64;
        for (block, times) in counted.blocks.iter().zip(&self.rest.ran) {
            lent = lent.saturating_add(times.saturating_mul(block.lent));
            for op in &block.ops {
                if let Some(n) = ran.get_mut(*op as usize) {
                    *n = n.saturating_add(*times);
                }
            }
        }
        // These are no part of the program. A `Count` is the counting itself,
        // and the audits and the `Halt` are in no block.
        let ops = Op::ALL
            .iter()
            .zip(ran)
            .filter(|(op, _)| !matches!(op, Op::Count | Op::Audit | Op::AuditMade | Op::Halt));
        let heap = &self.rest.heap;
        Ok(Counts {
            ops: ops.map(|(op, n)| (op.name(), n)).collect(),
            lent,
            cells_made: heap.made(),
            cells_live: heap.live_cells()?,
            heap_words: heap.words_carved(),
        })
    }

    /// End a finished run as `audit` asks. An audited run checks its heap,
    /// lets go of everything it still holds, and checks again. A cell still
    /// live after that has a count that is right and nothing outside the heap
    /// that leads to it.
    pub(crate) fn finish(&mut self, ended: Ended, audit: Audit) -> Result<(), Stop> {
        match audit {
            Audit::Never => Ok(()),
            Audit::AtEnd | Audit::EachInstruction => {
                check_ended(&self.rest, ended.last)?;
                self.let_go(ended)?;
                self.rest.let_go_of_handles();
                check_ended(&self.rest, Value::NIL)?;
                match self.rest.heap.live_cells()? {
                    0 => Ok(()),
                    cells => Err(Stop::broken(Broken::CellsLeft { cells })),
                }
            }
        }
    }
}

/// Run from `at`, until the run ends or a call needs more stack.
fn steps(stack: &mut [Value], rest: &mut Rest<'_, '_>, at: At) -> Result<Pause, Halted> {
    let ins = rest.code.ins.as_slice();
    match <&[Ins<Reg>; SHORT]>::try_from(ins) {
        // Behind the last place is the first one again, so a run has to stop there.
        Ok(ins @ [.., Ins::Bad { .. }]) => steps_in(stack, rest, at, ins),
        Ok(_) | Err(_) => steps_in(stack, rest, at, ins),
    }
}

/// [`steps`] in the program `ins`.
///
/// The stack cannot grow while this runs, so its length and where it is are
/// the same throughout, and `win` is the running frame's part of it.
///
/// What an arm carries from one instruction to the next has to be in one machine register
/// throughout, or every instruction pays for a move. So an arm that may jump should read where to
/// only once it does, and one that stops for a value should make what it says of it out of line.
#[inline(never)]
fn steps_in<'c>(
    stack: &mut [Value],
    rest: &mut Rest<'c, '_>,
    at: At,
    ins: impl Fetch<'c>,
) -> Result<Pause, Halted> {
    let code = rest.code;
    let len = stack.len();
    let At { mut pc, mut base } = at;
    let mut win = window(stack, base).ok_or_else(lost_window)?;

    // Where the callee's frame starts. `$own` is the size of the frame that calls, as a `Room` or a
    // `Back`. Every call asks this first, before it has shared or written anything, so one with no
    // room can run again from its start.
    macro_rules! room {
        ($own:expr) => {{
            let up = base.wrapping_add($own.below());
            if !fits(len, up) {
                let after = At { pc, base };
                return Ok(Pause::NeedStack { after, up });
            }
            up
        }};
    }

    // Make the frame at `$up` the running one, whose result is for `$back`.
    macro_rules! open {
        ($up:expr, $back:expr) => {{
            base = $up;
            win = window(stack, base).ok_or_else(lost_window)?;
            win.start(Link::new(pc, $back));
        }};
    }

    // Where the function value in `$callee` starts to run with so many arguments, and what it runs
    // as.
    macro_rules! callee {
        ($callee:expr, $args:expr) => {
            match rest.near_callee(win.lend(), $callee, $args.count().into()) {
                Some(found) => found,
                None => {
                    let found = rest.callee(win.lend(), $callee, $args.len());
                    let (entry, closure) = or_stop!(pc, base, found);
                    (entry.pc.index(), closure)
                }
            }
        };
    }

    // Give up what a return gives up. Most that give anything up have one register to. A loop over
    // the others here would cost every return a register of the interpreter's.
    macro_rules! leave {
        ($gone:expr) => {
            if let Some((first, others)) = $gone.first() {
                win.drop(&mut rest.heap, Dead(first))?;
                if !others.none() {
                    leave_others(win.lend(), &mut rest.heap, others)?;
                }
            }
        };
    }

    // Go on in the frame that called this one, which gets `$v`.
    macro_rules! back {
        ($v:expr) => {{
            let link = win.link();
            base = base.wrapping_sub(link.below());
            win = window(stack, base).ok_or_else(lost_window)?;
            win.put(link.dst(), $v);
            pc = link.pc();
        }};
    }

    loop {
        let Some(i) = ins.fetch(pc) else {
            return Err(ran_past_end(code, pc).into());
        };
        // `pc` names an instruction, so one past it is exact.
        pc = pc.wrapping_add(1);
        // Matched in place: a copy of the instruction would have every
        // field of it read before the jump that finds its handler.
        match *i {
            Ins::Halt { src } => return Ok(Pause::Done(win.take(src))),
            Ins::Count { block } => {
                if let Some(n) = rest.ran.get_mut(block.0 as usize) {
                    *n = n.wrapping_add(1);
                }
            }
            Ins::Audit => {
                or_stop!(pc, base, check_running(stack, rest, At { pc, base }));
                win = window(stack, base).ok_or_else(lost_window)?;
            }
            Ins::AuditMade { src, may } => check_made(&rest.heap, win.look(src), may)?,
            // Where it reads its register last it ends as other arms do, and the compiler may have it
            // jump to the end of one of them.
            Ins::Const { dst, ref value } => win.put(dst, *value),
            Ins::ConstOver { ref dst, value } => {
                win.put_over(&mut rest.heap, dst.0, value)?;
            }
            Ins::Bits {
                ref dst,
                op,
                ref args,
            } => or_stop!(pc, base, bits(win.lend(), rest, dst, op, args)),
            Ins::BitsWide { ref dst, op, args } => {
                or_stop!(
                    pc,
                    base,
                    bits_wide(win.lend(), rest, dst, op, args.regs(rest.lists()))
                );
            }
            Ins::BigInt { ref dst, n, id } => {
                let v = or_stop!(pc, base, rest.big_const(id, n));
                win.put(*dst, v);
            }
            Ins::Move { ref dst, src } => {
                let v = win.pass(&mut rest.heap, src)?;
                win.put(*dst, v);
            }
            Ins::MoveOver { ref dst, src } => {
                let v = win.pass(&mut rest.heap, src)?;
                win.put_over(&mut rest.heap, dst.0, v)?;
            }
            Ins::Move2 { ref dsts, ref srcs } => move_all(win.lend(), dsts, srcs),
            Ins::Move3 { ref dsts, ref srcs } => move_all(win.lend(), dsts, srcs),
            Ins::GetGlobal { ref dst, slot } => {
                let v = global(slot)
                    .and_then(|i| rest.globals.get(i))
                    .copied()
                    .unwrap_or(Value::NIL);
                let v = rest.share(v)?;
                win.put(*dst, v);
            }
            Ins::GetGlobalLent { ref dst, slot } => {
                let v = global(slot)
                    .and_then(|i| rest.globals.get(i))
                    .copied()
                    .unwrap_or(Value::NIL);
                win.put(*dst, v);
            }
            Ins::SetGlobal { slot, src } => {
                let v = win.pass(&mut rest.heap, src)?;
                // A global is set once.
                if let Some(g) = global(slot).and_then(|i| rest.globals.get_mut(i)) {
                    *g = v;
                }
            }
            Ins::IntAdd {
                ref dst,
                ref a,
                ref b,
            } => int!(win, rest, pc, base, dst, a, b, Arith::Add),
            Ins::IntSub {
                ref dst,
                ref a,
                ref b,
            } => int!(win, rest, pc, base, dst, a, b, Arith::Sub),
            Ins::IntMul {
                ref dst,
                ref a,
                ref b,
            } => int!(win, rest, pc, base, dst, a, b, Arith::Mul),
            Ins::IntDiv {
                ref dst,
                ref a,
                ref b,
            } => int!(win, rest, pc, base, dst, a, b, Arith::Div),
            Ins::IntRem {
                ref dst,
                ref a,
                ref b,
            } => int!(win, rest, pc, base, dst, a, b, Arith::Rem),
            Ins::IntAddK { ref dst, ref a, k } => {
                int_by!(win, rest, pc, base, dst, a, k, up, Arith::Add)
            }
            Ins::IntSubK { ref dst, ref a, k } => {
                int_by!(win, rest, pc, base, dst, a, k, down, Arith::Sub)
            }
            Ins::IntMulK { ref dst, ref a, k } => {
                int_k!(win, rest, pc, base, dst, a, k, Arith::Mul)
            }
            Ins::IntDivK { ref dst, ref a, k } => {
                int_k!(win, rest, pc, base, dst, a, k, Arith::Div)
            }
            Ins::IntRemK { ref dst, ref a, k } => {
                int_k!(win, rest, pc, base, dst, a, k, Arith::Rem)
            }
            Ins::IntRSubK { ref dst, k, ref a } => {
                int_k_first!(win, rest, pc, base, dst, k, a, taken_from, Arith::Sub)
            }
            Ins::IntEq {
                ref dst,
                ref a,
                ref b,
            } => {
                store_bool!(win, rest, dst, int_holds(a, b), Compare::Eq);
            }
            Ins::IntNe {
                ref dst,
                ref a,
                ref b,
            } => {
                store_bool!(win, rest, dst, int_holds(a, b), Compare::Ne);
            }
            Ins::IntLt {
                ref dst,
                ref a,
                ref b,
            } => {
                store_bool!(win, rest, dst, int_holds(a, b), Compare::LT);
            }
            Ins::IntLe {
                ref dst,
                ref a,
                ref b,
            } => {
                store_bool!(win, rest, dst, int_holds(a, b), Compare::LE);
            }
            Ins::IntEqK { ref dst, ref a, k } => {
                store_bool!(win, rest, dst, int_holds_k(a, k), Compare::Eq);
            }
            Ins::IntNeK { ref dst, ref a, k } => {
                store_bool!(win, rest, dst, int_holds_k(a, k), Compare::Ne);
            }
            Ins::IntLtK { ref dst, ref a, k } => {
                store_bool!(win, rest, dst, int_holds_k(a, k), Compare::LT);
            }
            Ins::IntLeK { ref dst, ref a, k } => {
                store_bool!(win, rest, dst, int_holds_k(a, k), Compare::LE);
            }
            Ins::IntGtK { ref dst, ref a, k } => {
                store_bool!(win, rest, dst, int_holds_k(a, k), Compare::GT);
            }
            Ins::IntGeK { ref dst, ref a, k } => {
                store_bool!(win, rest, dst, int_holds_k(a, k), Compare::GE);
            }
            Ins::IntNeg { ref dst, ref a } => {
                let x = win.look_int(a);
                match int::fast_neg(x) {
                    Some(v) => win.put(*dst, v),
                    None => or_stop!(pc, base, int_neg_slow(win.lend(), rest, dst, a, x)),
                }
            }
            Ins::FloatAdd { ref dst, a, b } => float!(win, dst, a, b, Arith::Add),
            Ins::FloatSub { ref dst, a, b } => float!(win, dst, a, b, Arith::Sub),
            Ins::FloatMul { ref dst, a, b } => float!(win, dst, a, b, Arith::Mul),
            Ins::FloatDiv { ref dst, a, b } => float!(win, dst, a, b, Arith::Div),
            Ins::FloatRem { ref dst, a, b } => float!(win, dst, a, b, Arith::Rem),
            Ins::FloatAddK { ref dst, a, k } => float_k!(win, dst, a, k, Arith::Add),
            Ins::FloatSubK { ref dst, a, k } => float_k!(win, dst, a, k, Arith::Sub),
            Ins::FloatMulK { ref dst, a, k } => float_k!(win, dst, a, k, Arith::Mul),
            Ins::FloatDivK { ref dst, a, k } => float_k!(win, dst, a, k, Arith::Div),
            Ins::FloatRSubK { ref dst, k, a } => {
                float_k_first!(win, dst, k, a, Arith::Sub);
            }
            Ins::FloatRDivK { ref dst, k, a } => {
                float_k_first!(win, dst, k, a, Arith::Div);
            }
            Ins::FloatLt { ref dst, a, b } => {
                store_bool!(win, rest, dst, float_holds(a, b), Order::Lt);
            }
            Ins::FloatLe { ref dst, a, b } => {
                store_bool!(win, rest, dst, float_holds(a, b), Order::Le);
            }
            Ins::FloatLtK { ref dst, a, k } => {
                store_bool!(win, rest, dst, float_holds_k(a, k), Order::Lt);
            }
            Ins::FloatLeK { ref dst, a, k } => {
                store_bool!(win, rest, dst, float_holds_k(a, k), Order::Le);
            }
            Ins::FloatGtK { ref dst, a, k } => {
                store_bool!(win, rest, dst, float_holds_k(a, k), Order::Gt);
            }
            Ins::FloatGeK { ref dst, a, k } => {
                store_bool!(win, rest, dst, float_holds_k(a, k), Order::Ge);
            }
            Ins::FloatNeg { ref dst, a } => match float::fast_neg(win.look(a)) {
                Some(v) => win.put(*dst, v),
                None => float_neg_slow(win.lend(), dst, a)?,
            },
            Ins::FloatFromInt { ref dst, ref a } => {
                let x = win.look_int(a);
                match x.small_int() {
                    Some(n) => win.put(*dst, Value::float(n as f64)),
                    None => float_from_int_slow(win.lend(), rest, dst, a, x)?,
                }
            }
            Ins::Num { ref dst, op, a, b } => {
                let (a, b) = (win.look(a), win.look(b));
                let v = or_stop!(pc, base, rest.num(op, a, b));
                win.put_any(&mut rest.heap, dst, v)?;
            }
            Ins::Neg { ref dst, a } => {
                let a = win.look(a);
                let v = or_stop!(pc, base, rest.neg(a));
                win.put_any(&mut rest.heap, dst, v)?;
            }
            Ins::Print {
                ref dst,
                a,
                newline,
            } => {
                or_stop!(pc, base, rest.print(win.look(a), newline.0));
                win.put_any(&mut rest.heap, dst, Value::NIL)?;
            }
            Ins::ToString { ref dst, a } => {
                let v = win.get(a.0);
                if rest.is_string(v) {
                    let v = rest.share(v)?;
                    win.put_any(&mut rest.heap, dst, v)?;
                } else {
                    or_stop!(pc, base, make_text(win.lend(), rest, dst, v));
                }
            }
            Ins::Concat { ref dst, ref parts } => {
                or_stop!(pc, base, concat(win.lend(), rest, dst, parts))
            }
            Ins::Append { .. } => {
                if !append_near(win.lend(), &mut rest.heap, i) {
                    or_stop!(pc, base, append_apart(win.lend(), rest, i));
                }
            }
            Ins::ConcatWide { ref dst, parts } => {
                or_stop!(
                    pc,
                    base,
                    new_string(win.lend(), rest, dst, parts.regs(rest.lists()))
                );
            }
            Ins::Ctor1 {
                ref dst,
                ref ctor,
                ref fields,
            } => new_ctor!(win, rest, pc, base, dst, ctor, fields),
            Ins::Ctor2 {
                ref dst,
                ref ctor,
                ref fields,
            } => new_ctor!(win, rest, pc, base, dst, ctor, fields),
            Ins::Ctor3 {
                ref dst,
                ref ctor,
                ref fields,
            } => new_ctor!(win, rest, pc, base, dst, ctor, fields),
            Ins::Ctor4 {
                ref dst,
                ref ctor,
                ref fields,
            } => new_ctor!(win, rest, pc, base, dst, ctor, fields),
            Ins::Ctor5 {
                ref dst,
                ref ctor,
                ref fields,
            } => new_ctor!(win, rest, pc, base, dst, ctor, fields),
            Ins::Ctor6 {
                ref dst,
                ref ctor,
                ref fields,
            } => new_ctor!(win, rest, pc, base, dst, ctor, fields),
            Ins::Ctor7 {
                ref dst,
                ctor,
                ref fields,
            } => new_cell!(win, rest, pc, base, dst, Shape::ctor(ctor), fields),
            Ins::Ctor8 {
                ref dst,
                ctor,
                ref fields,
            } => new_cell!(win, rest, pc, base, dst, Shape::ctor(ctor), fields),
            Ins::Ctor {
                ref dst,
                ctor,
                ref fields,
            } => new_cell!(win, rest, pc, base, dst, Shape::ctor(ctor), fields),
            Ins::CtorWide {
                ref dst,
                ctor,
                fields,
            } => {
                or_stop!(
                    pc,
                    base,
                    new_cell_apart(
                        win.lend(),
                        rest,
                        dst,
                        Shape::ctor(ctor),
                        fields.args(rest.lists()),
                    )
                );
            }
            Ins::Update1 { ref dst, ref sets } => {
                match set_in_place(win.lend(), &mut rest.heap, dst, sets) {
                    Some([old]) => {
                        if let Some(old) = old.as_cell() {
                            rest.heap.release_apart(old)?;
                        }
                    }
                    None => or_stop!(pc, base, update_held(win.lend(), rest, dst, sets)),
                }
            }
            Ins::Update2 { ref dst, ref sets } => {
                or_stop!(pc, base, update(win.lend(), rest, dst, sets))
            }
            Ins::Update3 { ref dst, ref sets } => {
                or_stop!(pc, base, update(win.lend(), rest, dst, sets))
            }
            Ins::UpdateWide {
                ref dst,
                base: of,
                layout,
                sets,
            } => or_stop!(
                pc,
                base,
                update_apart(win.lend(), rest, dst, of, layout, sets)
            ),
            Ins::Open1 {
                ref dsts,
                src,
                ref like,
            } => open(win.lend(), rest, dsts, src, *like)?,
            Ins::Open2 {
                ref dsts,
                src,
                ref like,
            } => open(win.lend(), rest, dsts, src, *like)?,
            Ins::Open3 {
                ref dsts,
                src,
                ref like,
            } => open(win.lend(), rest, dsts, src, *like)?,
            Ins::Open4 {
                ref dsts,
                src,
                ref like,
            } => open(win.lend(), rest, dsts, src, *like)?,
            Ins::Open5 {
                ref dsts,
                src,
                ref like,
            } => open(win.lend(), rest, dsts, src, *like)?,
            Ins::Open6 {
                ref dsts,
                src,
                ref like,
            } => open(win.lend(), rest, dsts, src, *like)?,
            Ins::Open7 {
                ref dsts,
                src,
                like,
            } => open(win.lend(), rest, dsts, src, like.unshared())?,
            Ins::Open8 {
                ref dsts,
                src,
                like,
            } => open(win.lend(), rest, dsts, src, like.unshared())?,
            Ins::OpenSome2 {
                ref dsts,
                src,
                ref like,
            } => open_some(win.lend(), rest, dsts, src, *like)?,
            Ins::OpenSome3 {
                ref dsts,
                src,
                ref like,
            } => open_some(win.lend(), rest, dsts, src, *like)?,
            Ins::OpenSome4 {
                ref dsts,
                src,
                ref like,
            } => open_some(win.lend(), rest, dsts, src, *like)?,
            Ins::OpenSome5 {
                ref dsts,
                src,
                ref like,
            } => open_some(win.lend(), rest, dsts, src, *like)?,
            Ins::OpenSome6 {
                ref dsts,
                src,
                ref like,
            } => open_some(win.lend(), rest, dsts, src, *like)?,
            Ins::OpenSome7 {
                ref dsts,
                src,
                like,
            } => open_some(win.lend(), rest, dsts, src, like.unshared())?,
            Ins::OpenSome8 {
                ref dsts,
                src,
                like,
            } => open_some(win.lend(), rest, dsts, src, like.unshared())?,
            Ins::OpenWide { dsts, src, like } => {
                open_apart(win.lend(), rest, dsts.dsts(rest.lists()), src, like)?;
            }
            Ins::Drop { reg } => win.drop(&mut rest.heap, reg)?,
            Ins::DropWide { regs } => {
                let regs = regs.regs(rest.lists());
                win.drop_each(&mut rest.heap, regs)?;
            }
            Ins::Call4 {
                back,
                ref to,
                ref args,
            } => {
                let up = room!(back);
                let values = args.each().map(|a| win.pass_uncounted(a));
                open!(up, back);
                win.receive(&values);
                pc = to.index();
            }
            Ins::Call0 { back, ref to } => {
                let up = room!(back);
                open!(up, back);
                pc = to.index();
            }
            Ins::Call1 { back, ref to, a } => {
                let up = room!(back);
                let a = win.pass_uncounted(a);
                open!(up, back);
                win.receive(&[a]);
                pc = to.index();
            }
            Ins::Call2 { back, ref to, a, b } => {
                let up = room!(back);
                let a = win.pass_uncounted(a);
                let b = win.pass_uncounted(b);
                open!(up, back);
                win.receive(&[a, b]);
                pc = to.index();
            }
            Ins::Call3 {
                back,
                ref to,
                a,
                b,
                c,
            } => {
                let up = room!(back);
                let a = win.pass_uncounted(a);
                let b = win.pass_uncounted(b);
                let c = win.pass_uncounted(c);
                open!(up, back);
                win.receive(&[a, b, c]);
                pc = to.index();
            }
            Ins::Call1Share { back, ref to, a } => {
                let up = room!(back);
                let a = win.pass_to(&mut rest.heap, a)?;
                open!(up, back);
                win.receive(&[a]);
                pc = to.index();
            }
            Ins::Call2Share { back, ref to, a, b } => {
                let up = room!(back);
                let a = win.pass_to(&mut rest.heap, a)?;
                let b = win.pass_to(&mut rest.heap, b)?;
                open!(up, back);
                win.receive(&[a, b]);
                pc = to.index();
            }
            Ins::Call3Share {
                back,
                ref to,
                a,
                b,
                c,
            } => {
                let up = room!(back);
                let a = win.pass_to(&mut rest.heap, a)?;
                let b = win.pass_to(&mut rest.heap, b)?;
                let c = win.pass_to(&mut rest.heap, c)?;
                open!(up, back);
                win.receive(&[a, b, c]);
                pc = to.index();
            }
            Ins::Call {
                dst,
                own,
                ref to,
                ref args,
            } => {
                let up = room!(own);
                let values = pass_to_few(win.lend(), rest, args)?;
                open!(up, Back::new(own, dst));
                win.receive(&values);
                pc = to.index();
            }
            Ins::CallWide {
                dst,
                own,
                ref to,
                args,
            } => {
                let up = room!(own);
                pass_each(stack, rest, base, up, args)?;
                open!(up, Back::new(own, dst));
                pc = to.index();
            }
            Ins::CallSelf {
                dst,
                own,
                ref to,
                ref args,
            } => {
                let up = room!(own);
                let closure = rest.share(win.closure())?;
                let values: [Value; 6] = pass_few(win.lend(), rest, args.iter())?;
                open!(up, Back::new(own, dst));
                win.run_as(closure);
                win.receive(&values);
                pc = to.index();
            }
            Ins::CallSelfWide {
                dst,
                own,
                ref to,
                args,
            } => {
                let up = room!(own);
                let closure = rest.share(win.closure())?;
                pass_all(stack, rest, base, up, args.args(rest.lists()))?;
                open!(up, Back::new(own, dst));
                win.run_as(closure);
                pc = to.index();
            }
            Ins::CallValueFew {
                back,
                callee,
                ref args,
            } => {
                let up = room!(back);
                let (to, closure) = callee!(callee, args);
                let values = pass_two(win.lend(), rest, args)?;
                open!(up, back);
                win.run_as(closure);
                win.receive(&values);
                pc = to;
            }
            Ins::CallValue {
                dst,
                callee,
                own,
                ref args,
            } => {
                let up = room!(own);
                let (entry, closure) =
                    or_stop!(pc, base, rest.callee(win.lend(), callee, args.len()));
                let values: [Value; 6] = pass_few(win.lend(), rest, args.iter())?;
                open!(up, Back::new(own, dst));
                win.run_as(closure);
                win.receive(&values);
                pc = entry.pc.index();
            }
            Ins::CallValueWide {
                dst,
                callee,
                own,
                args,
            } => {
                let up = room!(own);
                let args = args.args(rest.lists());
                let (entry, closure) =
                    or_stop!(pc, base, rest.callee(win.lend(), callee, args.len()));
                pass_all(stack, rest, base, up, args)?;
                open!(up, Back::new(own, dst));
                win.run_as(closure);
                pc = entry.pc.index();
            }
            // A tail call's callee takes over this frame, so a loop written as
            // tail recursion runs in constant space. A function known when the
            // program loaded is entered by a jump, once its arguments are in
            // its parameters.
            Ins::Enter { to } => pc = to.index(),
            // The callee's closure gets its own reference before this
            // frame's is given up, which may be the only other.
            Ins::TailCallValueFew {
                callee,
                ref args,
                gone,
            } => {
                let (to, closure) = callee!(callee, args);
                let values = pass_two(win.lend(), rest, args)?;
                let gone = gone.regs(rest.lists());
                win.rewrite(&mut rest.heap, gone, &values, closure)?;
                pc = to;
            }
            Ins::TailCallValue {
                callee,
                ref args,
                gone,
            } => {
                let (entry, closure) =
                    or_stop!(pc, base, rest.callee(win.lend(), callee, args.len()));
                let values: [Value; 6] = pass_few(win.lend(), rest, args.iter())?;
                let gone = gone.regs(rest.lists());
                win.rewrite(&mut rest.heap, gone, &values, closure)?;
                pc = entry.pc.index();
            }
            Ins::TailCallValueWide { callee, args, gone } => {
                let args = args.args(rest.lists());
                let (entry, closure) =
                    or_stop!(pc, base, rest.callee(win.lend(), callee, args.len()));
                let gone = gone.regs(rest.lists());
                rewrite_wide(win.lend(), rest, gone, args, closure)?;
                pc = entry.pc.index();
            }
            Ins::Closure {
                ref dst,
                func,
                ref captures,
            } => or_stop!(
                pc,
                base,
                new_cell_apart(win.lend(), rest, dst, Shape::closure(func), captures)
            ),
            Ins::ClosureWide {
                ref dst,
                func,
                captures,
            } => or_stop!(
                pc,
                base,
                new_cell_apart(
                    win.lend(),
                    rest,
                    dst,
                    Shape::closure(func),
                    captures.args(rest.lists()),
                )
            ),
            Ins::GetCapture { ref dst, ref at } => {
                let closure = win.closure().as_cell();
                match closure.and_then(|c| rest.heap.near_field(c, at.word())) {
                    Some(v) if v.as_cell().is_none_or(|c| rest.heap.count_up(c)) => {
                        win.put(*dst, v);
                    }
                    Some(_) | None => far_capture(win.lend(), rest, i, pc)?,
                }
            }
            Ins::GetSelf { ref dst } => {
                let v = rest.share(win.closure())?;
                win.put(*dst, v);
            }
            Ins::Jump { to } => pc = to.index(),
            // A test reads where it jumps to only when it jumps. Read before
            // the test, it would be one more load for a test that goes on.
            Ins::JumpUnlessTag { src, tag, ref to } => {
                if win.look(src).tag() != tag {
                    pc = to.index();
                }
            }
            // It reads where it may go in any case. Then it picks that without a branch, and its end
            // is no other arm's.
            Ins::JumpIfTag { src, tag, to } => {
                if win.look(src).tag() == tag {
                    pc = to.index();
                }
            }
            Ins::Switch { src, table } => {
                pc = match table.at(win.look(src).tag().variant(), rest.tables) {
                    Some(to) => to.index(),
                    None => return Err(no_case().into()),
                }
            }
            Ins::SwitchInt { src, table } => {
                pc = match table.at(win.look(src), rest.tables) {
                    Some(to) => to.index(),
                    None => return Err(no_case().into()),
                }
            }
            Ins::SwitchIntFar { src, places, to } => {
                let found = rest.far_case(places, win.look(src));
                pc = found.unwrap_or(to).index();
            }
            Ins::JumpUnlessInt { ref src, n, ref to } => {
                let holds = match win.look_int(src).int_word() {
                    Some(w) => n.is(w),
                    None => is_big_int(win.lend(), rest, src, n)?,
                };
                if !holds {
                    pc = to.index();
                }
            }
            Ins::JumpUnlessFloat { src, x, ref to } => {
                // What is no Float is a NaN here.
                if win.look(src).unchecked_float() != x {
                    pc = to.index();
                }
            }
            Ins::JumpUnlessStr { src, text, ref to } => {
                let v = win.look(src);
                if v.bits() != Value::frozen(text).bits() && !rest.is_text(v, text)? {
                    pc = to.index();
                }
            }
            Ins::Field {
                ref dst,
                src,
                ref at,
            } => {
                let cell = win.look(src).as_cell();
                match cell.and_then(|c| rest.heap.near_field(c, at.word())) {
                    Some(v) if v.as_cell().is_none_or(|c| rest.heap.count_up(c)) => {
                        win.put(*dst, v);
                    }
                    Some(_) | None => far_field(win.lend(), rest, i)?,
                }
            }
            Ins::FieldOver {
                ref dst,
                src,
                ref at,
            } => {
                let cell = win.look(src).as_cell();
                match cell.and_then(|c| rest.heap.near_field(c, at.word())) {
                    Some(v) if v.as_cell().is_none_or(|c| rest.heap.count_up(c)) => {
                        win.put_over(&mut rest.heap, dst.0, v)?;
                    }
                    Some(_) | None => far_field(win.lend(), rest, i)?,
                }
            }
            // With `dst` by reference this handler ended like others, and jumped to the end of one.
            Ins::FieldLent { dst, src, ref at } => {
                let cell = win.look(src).as_cell();
                match cell.and_then(|c| rest.heap.near_field(c, at.word())) {
                    Some(v) => win.put(dst, v),
                    None => far_field(win.lend(), rest, i)?,
                }
            }
            Ins::Tuple2 {
                ref dst,
                ref elements,
            } => {
                new_cell!(win, rest, pc, base, dst, Shape::TUPLE, elements)
            }
            Ins::Tuple3 {
                ref dst,
                ref elements,
            } => {
                new_cell!(win, rest, pc, base, dst, Shape::TUPLE, elements)
            }
            Ins::Tuple {
                ref dst,
                ref elements,
            } => {
                or_stop!(
                    pc,
                    base,
                    new_cell_apart(win.lend(), rest, dst, Shape::TUPLE, elements)
                )
            }
            Ins::TupleWide { ref dst, elements } => {
                or_stop!(
                    pc,
                    base,
                    new_cell_apart(
                        win.lend(),
                        rest,
                        dst,
                        Shape::TUPLE,
                        elements.args(rest.lists()),
                    )
                );
            }
            Ins::Array {
                ref dst,
                ref elements,
            } => or_stop!(pc, base, array_apart(win.lend(), rest, dst, elements)),
            Ins::ArrayWide { ref dst, elements } => {
                or_stop!(
                    pc,
                    base,
                    array_apart(win.lend(), rest, dst, elements.args(rest.lists()))
                );
            }
            Ins::Builtin {
                ref dst,
                intrinsic,
                ref args,
            } => {
                let v = or_stop!(pc, base, rest.builtin(intrinsic, win.regs(), args.regs()));
                win.put_any(&mut rest.heap, dst, v)?;
            }
            Ins::ByteAt {
                ref dst,
                bin,
                ref index,
            } => {
                let at = win.look_int(index).small_int();
                let byte = at.and_then(|at| binary::near_byte(&rest.heap, win.look(bin), at));
                match byte {
                    Some(byte) => win.put_any(&mut rest.heap, dst, Value::byte(byte))?,
                    None => or_stop!(pc, base, byte_at(win.lend(), rest, dst, bin, index)),
                }
            }
            Ins::StackDepth { ref dst } => {
                let v = or_stop!(pc, base, stack_depth(stack, rest, At { pc, base }));
                win = window(stack, base).ok_or_else(lost_window)?;
                win.put(*dst, v);
            }
            Ins::Equal { ref dst, a, b } => {
                let (a, b) = (win.look(a), win.look(b));
                let same = eq::equal(&rest.heap, a, b);
                win.put_any(&mut rest.heap, dst, Value::bool(same))?;
            }
            Ins::NotEqual { ref dst, a, b } => {
                let (a, b) = (win.look(a), win.look(b));
                let same = eq::equal(&rest.heap, a, b);
                win.put_any(&mut rest.heap, dst, Value::bool(!same))?;
            }
            Ins::Not { ref dst, a } => match win.look(a).not() {
                Some(v) => win.put(*dst, v),
                None => return Err(no_bool(win.look(a)).into()),
            },
            Ins::Range {
                ref dst,
                ref start,
                ref end,
            } => {
                let v = or_stop!(pc, base, rest.range(win.look_int(start), win.look_int(end)));
                win.end_rare(&mut rest.heap, &[start, end], true)?;
                win.put(*dst, v);
            }
            Ins::ArrayLen { ref dst, src } => {
                let of = win.look(src);
                let len = array::seq(&rest.heap, of).map(|s| s.len(&rest.heap));
                let small = len.and_then(|n| i64::try_from(n).ok());
                let len = match small.and_then(Value::int) {
                    Some(len) => len,
                    None => or_stop!(pc, base, rest.array_len(of)),
                };
                win.put_any(&mut rest.heap, dst, len)?;
            }
            Ins::ArrayPush {
                ref dst,
                src,
                item,
                end,
            } => {
                let x = win.get(item.reg);
                let near = match src.moved {
                    true if item.moved || x.as_cell().is_none() => {
                        let of = win.get(src.reg);
                        push_near(win.lend(), &mut rest.heap, *dst, of, x, end, [item, src])
                    }
                    true => push_lent(win.lend(), &mut rest.heap, i),
                    false => false,
                };
                if !near {
                    or_stop!(pc, base, array_push(win.lend(), rest, i));
                }
            }
            Ins::ArrayExtend {
                ref dst,
                src,
                items,
                end,
            } => {
                let items = items.args(rest.lists());
                or_stop!(
                    pc,
                    base,
                    array_extend(win.lend(), rest, dst, src, items, end)
                );
            }
            Ins::ArrayUncons {
                ref head,
                ref tail,
                src,
                ref miss,
            } => {
                let near = match src.moved {
                    true => {
                        let of = win.get(src.reg);
                        uncons_near(win.lend(), &mut rest.heap, *head, *tail, of, src)
                    }
                    false => Stepped::Other,
                };
                match near {
                    Stepped::Done => {}
                    Stepped::Frees(first) => rest.heap.release_apart(first)?,
                    Stepped::Empty => pc = miss.index(),
                    Stepped::Other => {
                        if !or_stop!(pc, base, array_uncons(win.lend(), rest, i)) {
                            pc = miss.index();
                        }
                    }
                }
            }
            Ins::ArrayNext {
                ref head,
                ref tail,
                src,
                ref hit,
            } => {
                let near = match src.moved {
                    true => {
                        let of = win.get(src.reg);
                        uncons_near(win.lend(), &mut rest.heap, *head, *tail, of, src)
                    }
                    false => Stepped::Other,
                };
                match near {
                    Stepped::Done => pc = hit.index(),
                    Stepped::Frees(first) => {
                        rest.heap.release_apart(first)?;
                        pc = hit.index();
                    }
                    Stepped::Empty => {}
                    Stepped::Other => {
                        if or_stop!(pc, base, array_uncons(win.lend(), rest, i)) {
                            pc = hit.index();
                        }
                    }
                }
            }
            Ins::ArraySplit {
                ref to,
                src,
                split,
                ref miss,
            } => {
                if !or_stop!(pc, base, array_split(win.lend(), rest, to, src, split)) {
                    pc = miss.index();
                }
            }
            Ins::JumpUnlessLength {
                src,
                length,
                ref to,
            } => {
                let of = win.look(src);
                let s = array::seq(&rest.heap, of).ok_or_else(|| not_an_array(of))?;
                if !array::fits(s.len(&rest.heap), length) {
                    pc = to.index();
                }
            }
            Ins::ArraySplitWide {
                elements,
                ref tail,
                src,
                ref miss,
            } => {
                let wide = elements.of(rest.lists()).ok_or_else(no_split)?;
                if !or_stop!(pc, base, split_wide(win.lend(), rest, wide, tail, src)) {
                    pc = miss.index();
                }
            }
            Ins::ArrayJoin { ref dst, a, b } => {
                pc = or_stop!(pc, base, array_join(win.lend(), rest, dst, [a, b], pc));
            }
            Ins::ArraySlice {
                ref dst,
                src,
                ref start,
                ref end,
                ref miss,
            } => {
                if !or_stop!(
                    pc,
                    base,
                    array_slice(win.lend(), rest, dst, src, [start, end])
                ) {
                    pc = miss.index();
                }
            }
            Ins::ArraySet {
                ref dst,
                src,
                ref index,
                value,
                ref miss,
            } => {
                let x = win.get(value.reg);
                let found = match src.moved {
                    true if value.moved || x.as_cell().is_none() => {
                        let (of, at) = (win.get(src.reg), win.look_int(index));
                        let gives = [value, src];
                        set_near(win.lend(), &mut rest.heap, *dst, of, at, x, gives)
                    }
                    true => set_lent(win.lend(), &mut rest.heap, i),
                    false => array::Near::Other,
                };
                match found {
                    array::Near::Found(old) => {
                        if let Some(old) = old.as_cell() {
                            rest.heap.release_apart(old)?;
                        }
                    }
                    array::Near::Past => pc = miss.index(),
                    array::Near::Other => match set_held(win.lend(), &mut rest.heap, i) {
                        Tried::Done => {}
                        Tried::Past => pc = miss.index(),
                        Tried::Other => {
                            if !or_stop!(pc, base, set_apart(win.lend(), rest, i)) {
                                pc = miss.index();
                            }
                        }
                    },
                }
            }
            Ins::ArraySwap {
                ref dst,
                src,
                ref first,
                ref second,
                ref miss,
            } => {
                let near = match dst.hit().filter(|_| src.moved) {
                    Some(to) => {
                        let (of, i, j) =
                            (win.get(src.reg), win.look_int(first), win.look_int(second));
                        swap_near(win.lend(), &mut rest.heap, *to, of, (i, j), src)
                    }
                    None => Tried::Other,
                };
                let held = match near {
                    Tried::Done | Tried::Past => near,
                    Tried::Other => swap_held(win.lend(), &mut rest.heap, i),
                };
                match held {
                    Tried::Done => {}
                    Tried::Past => pc = miss.index(),
                    Tried::Other => {
                        if !or_stop!(pc, base, array_swap(win.lend(), rest, i)) {
                            pc = miss.index();
                        }
                    }
                }
            }
            Ins::ArrayGet {
                ref dst,
                src,
                ref index,
                ref miss,
            } => {
                let (of, at) = (win.look(src), win.look_int(index));
                match dst.hit() {
                    Some(to) => match flat::near(&rest.heap, of, at) {
                        array::Near::Found(v)
                            if v.as_cell().is_none_or(|c| rest.heap.count_up(c)) =>
                        {
                            win.hit_any(&mut rest.heap, to, v)?;
                        }
                        array::Near::Past if at.small_int().is_some() => pc = miss.index(),
                        array::Near::Found(_) | array::Near::Past | array::Near::Other => {
                            match get_far(win.lend(), &mut rest.heap, of, at, *to) {
                                array::Near::Found(old) => {
                                    if let Some(old) = old.as_cell() {
                                        rest.heap.release_apart(old)?;
                                    }
                                }
                                array::Near::Past => pc = miss.index(),
                                array::Near::Other => {
                                    if !or_stop!(pc, base, array_get(win.lend(), rest, i)) {
                                        pc = miss.index();
                                    }
                                }
                            }
                        }
                    },
                    None => {
                        let has = rest.has_index(of, at)?;
                        win.end_rare(&mut rest.heap, &[index], has)?;
                        if !has {
                            pc = miss.index();
                        }
                    }
                }
            }
            Ins::Bad { why } => {
                return Err(Halted::at(At { pc, base }, rest.code.why(why)));
            }
            Ins::JumpIfFalse { cond, ref to } => {
                if !win.look(cond).is_bool() {
                    return Err(Halted::at(At { pc, base }, no_branch(win.look(cond))));
                }
                if !win.look(cond).truth() {
                    pc = to.index();
                }
            }
            Ins::MapSet {
                ref dst,
                map,
                key,
                value,
            } => {
                if !map.moved || win.get(key.reg).small_int().is_none() {
                    or_stop!(pc, base, map_set(win.lend(), rest, dst, map, key, value));
                } else {
                    match map_set_near(win.lend(), &mut rest.heap, i) {
                        Set::Done => {}
                        Set::Frees(old) => rest.heap.release_apart(old)?,
                        Set::Other => or_stop!(pc, base, map_set_apart(win.lend(), rest, i)),
                        Set::Refused(why) => return Err(Halted::at(At { pc, base }, fault(why))),
                    }
                }
            }
            Ins::MapGet {
                ref dst,
                map,
                ref key,
                ref miss,
            } => {
                let k = win.look_int(key);
                if k.small_int().is_some() {
                    match map_get_near(win.lend(), &mut rest.heap, i) {
                        Got::Done => {}
                        Got::Frees(old) => rest.heap.release_apart(old)?,
                        Got::Missing => pc = miss.index(),
                        Got::Other => {
                            if !map_get(win.lend(), rest, i)? {
                                pc = miss.index();
                            }
                        }
                    }
                } else if key.ends.is_some() && k.as_cell().is_some() {
                    if !map_get(win.lend(), rest, i)? {
                        pc = miss.index();
                    }
                } else {
                    let m = rest.map(win.look(map))?;
                    match map::get(&rest.heap, m, k) {
                        Some(v) => {
                            if let Some(to) = dst.hit() {
                                let v = rest.share(v)?;
                                win.hit_any(&mut rest.heap, to, v)?;
                            }
                        }
                        None => pc = miss.index(),
                    }
                }
            }
            Ins::MapDelete {
                ref dst,
                map,
                ref key,
            } => {
                or_stop!(pc, base, map_delete(win.lend(), rest, dst, map, key))
            }
            Ins::JumpUnlessIntEq {
                ref a,
                ref b,
                ref to,
            } => {
                jump!(win, rest, pc, to, int_holds(a, b), Compare::Eq);
            }
            Ins::JumpUnlessIntNe {
                ref a,
                ref b,
                ref to,
            } => {
                jump!(win, rest, pc, to, int_holds(a, b), Compare::Ne);
            }
            Ins::JumpUnlessIntLt {
                ref a,
                ref b,
                ref to,
            } => {
                jump!(win, rest, pc, to, int_holds(a, b), Compare::LT);
            }
            Ins::JumpUnlessIntLe {
                ref a,
                ref b,
                ref to,
            } => {
                jump!(win, rest, pc, to, int_holds(a, b), Compare::LE);
            }
            Ins::JumpUnlessIntEqK { ref a, k, ref to } => {
                jump!(win, rest, pc, to, int_holds_k(a, k), Compare::Eq);
            }
            Ins::JumpUnlessIntNeK { ref a, k, ref to } => {
                jump!(win, rest, pc, to, int_holds_k(a, k), Compare::Ne);
            }
            Ins::JumpUnlessIntLtK { ref a, k, ref to } => {
                jump!(win, rest, pc, to, int_holds_k(a, k), Compare::LT);
            }
            Ins::JumpUnlessIntLeK { ref a, k, ref to } => {
                jump!(win, rest, pc, to, int_holds_k(a, k), Compare::LE);
            }
            Ins::JumpUnlessIntGtK { ref a, k, ref to } => {
                jump!(win, rest, pc, to, int_holds_k(a, k), Compare::GT);
            }
            Ins::JumpUnlessIntGeK { ref a, k, ref to } => {
                jump!(win, rest, pc, to, int_holds_k(a, k), Compare::GE);
            }
            Ins::JumpUnlessFloatLt { a, b, ref to } => {
                jump!(win, rest, pc, to, float_holds(a, b), Order::Lt);
            }
            Ins::JumpUnlessFloatLe { a, b, ref to } => {
                jump!(win, rest, pc, to, float_holds(a, b), Order::Le);
            }
            Ins::JumpUnlessFloatLtK { a, k, ref to } => {
                jump!(win, rest, pc, to, float_holds_k(a, k), Order::Lt);
            }
            Ins::JumpUnlessFloatLeK { a, k, ref to } => {
                jump!(win, rest, pc, to, float_holds_k(a, k), Order::Le);
            }
            Ins::JumpUnlessFloatGtK { a, k, ref to } => {
                jump!(win, rest, pc, to, float_holds_k(a, k), Order::Gt);
            }
            Ins::JumpUnlessFloatGeK { a, k, ref to } => {
                jump!(win, rest, pc, to, float_holds_k(a, k), Order::Ge);
            }
            // `Machine::aside` does these.
            Ins::Spill { own, .. } | Ins::Unspill { own, .. } | Ins::CallPartsWide { own, .. } => {
                return aside(pc, base, own);
            }
            Ins::RetPartsWide { .. } => return aside(pc, base, Room::WHOLE),
            // The return finds where each part goes in the call, so the link names no register.
            Ins::CallParts {
                own, ref to, args, ..
            } => {
                let up = room!(own);
                pass_each(stack, rest, base, up, args)?;
                open!(up, Back::new(own, Dst(LINK)));
                pc = to.index();
            }
            // The caller's registers are below the frame that ends, so each part goes straight
            // down.
            Ins::RetParts { ref srcs, ref gone } => {
                leave!(gone);
                let link = win.link();
                let from = base;
                base = base.wrapping_sub(link.below());
                pc = link.pc();
                let parts = ins.fetch(pc.wrapping_sub(1));
                let Some(Ins::CallParts { dsts, .. }) = parts else {
                    return Err(BadProgram::from(Broken::Results).into());
                };
                let (srcs, dsts) = (srcs.regs(), dsts.dsts());
                if dsts.len() != srcs.len() {
                    return Err(BadProgram::from(Broken::Results).into());
                }
                for (src, dst) in srcs.iter().zip(dsts) {
                    let v = frame::take_from(stack, from, Taken(*src)).ok_or_else(lost_window)?;
                    match dst.dst() {
                        Some(dst) => frame::put_in(stack, base, *dst, v).ok_or_else(lost_window)?,
                        None => let_go_part(&mut rest.heap, v)?,
                    }
                }
                win = window(stack, base).ok_or_else(lost_window)?;
            }
            // The frame is ending, so the result's register gives its
            // reference up instead of sharing it.
            Ins::RetClosure { src, ref gone } => {
                leave!(gone);
                win.drop(&mut rest.heap, Dead(CLOSURE))?;
                let v = win.take(src);
                back!(v);
            }
            Ins::RetDrop { src, ref gone } => {
                leave!(gone);
                let v = win.take(src);
                back!(v);
            }
            Ins::Ret { src } => {
                let v = win.take(src);
                back!(v);
            }
        }
    }
}

/// Do the wide call or return of parts in front of `after`, in a frame of `own`, that the loop
/// left, where the stack has room for a callee. `None` when it is neither.
fn parts_aside(
    stack: &mut [Value],
    rest: &mut Rest<'_, '_>,
    after: At,
    own: Room,
) -> Option<Result<At, Halted>> {
    let ins = rest.code.ins.get(after.pc.wrapping_sub(1))?;
    if let Ins::CallPartsWide { to, args, .. } = *ins {
        let up = after.base.wrapping_add(own.below());
        let link = Link::new(after.pc, Back::new(own, Dst(LINK)));
        let called = call_parts(stack, rest, after.base, up, link, args);
        let next = At {
            pc: to.index(),
            base: up,
        };
        return Some(called.map(|()| next).map_err(Halted::from));
    }
    if let Ins::RetPartsWide { srcs, gone } = *ins {
        let srcs = srcs.regs(rest.lists());
        return Some(give_back(stack, rest, after.base, srcs, gone));
    }
    None
}

/// Start the frame at `up`, which returns where `link` says, with what `args` pass from the frame
/// at `base`. The return finds where each part goes in the call, so the link names no register.
fn call_parts(
    stack: &mut [Value],
    rest: &mut Rest<'_, '_>,
    base: u32,
    up: u32,
    link: Link,
    args: CallList,
) -> Result<(), BadProgram> {
    let win = window(stack, base).ok_or_else(lost_window)?;
    match pass_listed(win, rest, args.args(rest.lists()))? {
        Some(values) => {
            let mut win = window(stack, up).ok_or_else(lost_window)?;
            win.start(link);
            win.receive::<6>(&values);
        }
        None => {
            pass_each(stack, rest, base, up, args)?;
            window(stack, up).ok_or_else(lost_window)?.start(link);
        }
    }
    Ok(())
}

/// End the frame at `base`, which gives back the parts in `srcs` and gives up the registers in
/// `gone`. Each part goes where the [`Ins::CallPartsWide`] in front of the instruction that the
/// frame returns to says, and one that has no register there is given up. Gives where the run goes
/// on.
fn give_back(
    stack: &mut [Value],
    rest: &mut Rest<'_, '_>,
    base: u32,
    srcs: &[Reg],
    gone: Gone,
) -> Result<At, Halted> {
    if srcs.len() > MAX_PARTS {
        return Err(BadProgram::from(Broken::Results).into());
    }
    let mut win = window(stack, base).ok_or_else(lost_window)?;
    win.leave(&mut rest.heap, gone)?;
    let mut values = [Value::UNSET; MAX_PARTS];
    for (v, src) in values.iter_mut().zip(srcs) {
        *v = win.take(Taken(*src));
    }
    let link = win.link();
    let base = base.wrapping_sub(link.below());
    let pc = link.pc();
    let lists = rest.lists();
    let call = rest.code.ins.get(pc.wrapping_sub(1));
    let Some(Ins::CallPartsWide { dsts, .. }) = call else {
        return Err(BadProgram::from(Broken::Results).into());
    };
    let dsts = dsts.dsts(lists);
    if srcs.len() != dsts.len() {
        return Err(BadProgram::from(Broken::Results).into());
    }
    let mut win = window(stack, base).ok_or_else(lost_window)?;
    for (dst, v) in dsts.iter().zip(values) {
        match dst.dst() {
            Some(dst) => win.put(*dst, v),
            None => let_go_part(&mut rest.heap, v)?,
        }
    }
    Ok(At { pc, base })
}

/// Give up a part that a call takes back and nothing reads.
#[cold]
#[inline(never)]
fn let_go_part(heap: &mut Heap, v: Value) -> Result<(), DeadCell> {
    match v.as_cell() {
        Some(cell) => unless(heap.release_apart(cell).is_err()),
        None => Ok(()),
    }
}

/// [`pass_few`] of what `args` pass, when there are no more than `N` of them.
#[inline(always)]
fn pass_listed<const N: usize>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    args: &[CallArg<Reg>],
) -> Result<Option<[Value; N]>, DeadCell> {
    if args.len() > N {
        return Ok(None);
    }
    let mut values = [Value::UNSET; N];
    for (slot, a) in values.iter_mut().zip(args) {
        *slot = win.pass_to(&mut rest.heap, *a)?;
    }
    Ok(Some(values))
}

/// What a return gives up behind the first.
#[inline(never)]
fn leave_others(mut win: Window<'_>, heap: &mut Heap, gone: Gone) -> Result<(), DeadCell> {
    win.leave(heap, gone)
}

/// Give each of `dsts` what its one of `srcs` held.
#[inline(always)]
fn move_all<const N: usize>(mut win: Window<'_>, dsts: &[Dst<Reg>; N], srcs: &[Taken<Reg>; N]) {
    let values = srcs.map(|src| win.take(src));
    for (dst, v) in dsts.iter().zip(values) {
        win.put(*dst, v);
    }
}

/// What `args` pass. Where there are not two of them something that has no count stands for one, and
/// no program reads that.
#[inline(always)]
fn pass_two(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    args: &Args<Reg, 2>,
) -> Result<[Value; 2], DeadCell> {
    if !args.all_moved() {
        return pass_few(win, rest, args.iter());
    }
    let values = args.both().map(|r| win.get(r));
    if POISONS {
        for a in args.iter() {
            win.pass(&mut rest.heap, a)?;
        }
    }
    Ok(values)
}

/// What `args` pass, which are no more than `N`, and then nothing that a program reads: all zero
/// bits, which are cheaper to write than `Nil`s.
#[inline(always)]
fn pass_few<const N: usize>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    args: impl Iterator<Item = Arg<Reg>>,
) -> Result<[Value; N], DeadCell> {
    let mut values = [Value::UNSET; N];
    for (slot, a) in values.iter_mut().zip(args) {
        *slot = win.pass(&mut rest.heap, a)?;
    }
    Ok(values)
}

/// [`pass_few`], for a call by name. What is lent is passed as what is taken is, but that a debug
/// build leaves its register as it was.
#[inline(always)]
fn pass_to_few(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    args: &CallArgs<Reg>,
) -> Result<[Value; 6], DeadCell> {
    let mut values = [Value::UNSET; 6];
    for (i, (slot, a)) in values.iter_mut().zip(args.args()).enumerate() {
        *slot = match POISONS && args.lends(i) {
            true => win.get(a.reg),
            false => win.pass(&mut rest.heap, a)?,
        };
    }
    Ok(values)
}

/// Put what `args` pass from the frame at `base` in the parameters of the one
/// at `up`, which is starting and is above it.
#[inline(never)]
fn pass_all(
    stack: &mut [Value],
    rest: &mut Rest<'_, '_>,
    base: u32,
    up: u32,
    args: &[Arg<Reg>],
) -> Result<(), BadProgram> {
    for (a, param) in args.iter().zip(FIRST.0..) {
        let mut from = window(stack, base).ok_or_else(lost_window)?;
        let v = from.pass(&mut rest.heap, *a)?;
        let mut to = window(stack, up).ok_or_else(lost_window)?;
        to.put(Dst(Reg(param)), v);
    }
    Ok(())
}

/// [`pass_all`], for a call by name.
#[inline(never)]
fn pass_each(
    stack: &mut [Value],
    rest: &mut Rest<'_, '_>,
    base: u32,
    up: u32,
    args: CallList,
) -> Result<(), BadProgram> {
    for (a, param) in args.args(rest.lists()).iter().zip(FIRST.0..) {
        let mut from = window(stack, base).ok_or_else(lost_window)?;
        // What is no cell is passed as it is, whether it is shared or not.
        let v = from.get(a.reg);
        let v = match v.as_cell() {
            Some(_) => from.pass_to(&mut rest.heap, *a)?,
            None => v,
        };
        let mut to = window(stack, up).ok_or_else(lost_window)?;
        to.put(Dst(Reg(param)), v);
    }
    Ok(())
}

/// [`Window::rewrite`], with what `args` pass.
#[inline(never)]
fn rewrite_wide(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    gone: &[Reg],
    args: &[Arg<Reg>],
    closure: Value,
) -> Result<(), BadProgram> {
    // Room that is not used costs a store for each value all the same.
    if args.len() <= 12 {
        rewrite_up_to::<12>(win, rest, gone, args, closure)
    } else {
        rewrite_up_to::<MAX_PARAMS>(win, rest, gone, args, closure)
    }
}

/// [`rewrite_wide`], of `N` arguments at most. No call has more than
/// [`MAX_PARAMS`].
fn rewrite_up_to<const N: usize>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    gone: &[Reg],
    args: &[Arg<Reg>],
    closure: Value,
) -> Result<(), BadProgram> {
    if args.len() > N {
        return Err(Broken::NoPlace.into());
    }
    let values: [Value; N] = pass_few(win.lend(), rest, args.iter().copied())?;
    Ok(win.rewrite(&mut rest.heap, gone, &values, closure)?)
}

/// Leave the loop in front of `pc`, for the move to a slot or from one that is there. Few functions
/// have any, so the loop keeps nothing ready for it.
#[cold]
#[inline(never)]
fn aside(pc: usize, base: u32, own: Room) -> Result<Pause, Halted> {
    Ok(Pause::Aside {
        after: At { pc, base },
        own,
    })
}

/// Do `ins` in the frame at `base`, when it moves a value to a slot or from one. `Some(None)` is for
/// a stack that does not reach that far.
fn move_slot(stack: &mut [Value], base: u32, ins: &Ins<Reg>) -> Option<Option<()>> {
    if let Ins::Spill { to, src, .. } = *ins {
        return Some(frame::spill(stack, base, to, src));
    }
    if let Ins::Unspill {
        dst, from, leaves, ..
    } = *ins
    {
        return Some(frame::unspill(stack, base, dst, from, leaves));
    }
    None
}

/// How many frames there are, the one at `base` the last. Only a built-in for
/// debugging asks, so the walk is kept out of the loop's way.
#[cold]
#[inline(never)]
fn stack_depth(stack: &[Value], rest: &mut Rest<'_, '_>, after: At) -> Result<Value, Stop> {
    let mut frames = frame::depth(stack, after.base).ok_or_else(lost_window)?;
    let (mut pc, mut base) = (after.pc.wrapping_sub(1), after.base);
    loop {
        frames = frames.saturating_add(rest.code.within(pc).len());
        match frame::caller(stack, base) {
            Some(caller) => (pc, base) = (caller.pc, caller.base),
            None => break,
        }
    }
    bigint::int(&mut rest.heap, frames).map_err(fault)
}

/// Whether a stack of `len` registers has a window at `base`.
#[inline(always)]
fn fits(len: usize, base: u32) -> bool {
    (base as usize).wrapping_add(WINDOW) <= len
}

/// The stop for a frame that is not on the stack.
#[cold]
#[inline(never)]
fn lost_window() -> BadProgram {
    Broken::NoWindow.into()
}

// What an instruction does that is more than a few lines, out of line so
// that the loop keeps what it holds in the machine's registers.

/// A new cell of `shape` in `dst`, given what `given` hands on, for an instruction that is a
/// call out of the loop. The loop has a macro for the others.
#[inline(never)]
fn new_cell_apart<const N: usize, G: Hands + ?Sized>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    shape: Shape<N>,
    given: &G,
) -> Result<(), Stop> {
    for a in given.hands() {
        win.add(&mut rest.heap, a)?;
    }
    if new_cell_in_freed(win.lend(), rest, dst, shape, given) {
        return Ok(());
    }
    new_cell_at_end(win, rest, dst, shape, given)
}

/// A new cell of `shape` in `dst`, given what `given` hands on, which has been shared. It is in the
/// space of a freed one. `false`, and nothing is taken, when there is none of the size.
#[inline(always)]
fn new_cell_in_freed<const N: usize, G: Hands + ?Sized>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    shape: Shape<N>,
    given: &G,
) -> bool {
    let values = given.hands().map(|a| win.hand(a));
    match rest.heap.in_freed(shape, values) {
        Some(cell) => {
            win.put(*dst, Value::cell(cell));
            true
        }
        None => false,
    }
}

/// [`new_cell_in_freed`], at the end of the heap.
#[inline(never)]
fn new_cell_at_end<const N: usize, G: Hands + ?Sized>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    shape: Shape<N>,
    given: &G,
) -> Result<(), Stop> {
    // Each value is read through the window itself and not through a reference
    // to it, which is a load fewer.
    let mut from = win.lend();
    let values = given.hands().map(move |a| from.hand(a));
    match rest.heap.at_end(shape, values) {
        Ok(cell) => {
            win.put(*dst, Value::cell(cell));
            Ok(())
        }
        Err(refused) => {
            for a in given.hands() {
                win.take_back(&mut rest.heap, a)?;
            }
            Err(fault(refused))
        }
    }
}

/// The constructor that `sets` updates, with its values, in `dst`.
///
/// A cell that nothing else holds is written there, when every operand is
/// taken. The old values are given up once all of it is done, so a stop at one
/// that is freed leaves nothing half done. The rest is [`update_held`]'s.
#[inline(never)]
fn update<const N: usize>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    sets: &Sets<Reg, N>,
) -> Result<(), Stop> {
    let Some(old) = set_in_place(win.lend(), &mut rest.heap, dst, sets) else {
        return update_held(win, rest, dst, sets);
    };
    let mut dead = false;
    for old in old {
        if let Some(old) = old.as_cell() {
            dead |= rest.heap.release_apart(old).is_err();
        }
    }
    Ok(unless(dead)?)
}

/// [`update`] of a cell that nothing else holds, and the old values, for the caller to give up. `None`, and
/// nothing has changed, when something holds it or an operand is not taken.
#[inline(always)]
fn set_in_place<const N: usize>(
    mut win: Window<'_>,
    heap: &mut Heap,
    dst: &Dst<Reg>,
    sets: &Sets<Reg, N>,
) -> Option<[Value; N]> {
    let (base, values) = sets.taken()?;
    let v = win.get(base.0);
    let new = values.map(|r| win.get(r.0));
    let old = heap.set_alone(v.as_cell()?, sets.layout, sets.at, new)?;
    for r in values {
        win.taken(r);
    }
    win.taken(base);
    win.put(*dst, v);
    Some(old)
}

/// [`update`] of a cell that something else holds, or that this does not take,
/// and with a value that this does not take.
///
/// The values get their references first. So a cell that is to hold itself has
/// two holders, and is copied. A copy that is refused has taken nothing.
#[inline(never)]
fn update_held<const N: usize>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    sets: &Sets<Reg, N>,
) -> Result<(), Stop> {
    let heap = &mut rest.heap;
    add_each(&win, heap, sets.each().map(|(_, a)| a))?;
    let base = sets.base();
    let v = win.get(base.reg);
    let new = sets.values().map(|r| win.get(r));
    if base.moved && sets.taken().is_none() {
        let alone = |cell| heap.set_alone(cell, sets.layout, sets.at, new);
        if let Some(old) = v.as_cell().and_then(alone) {
            for (_, a) in sets.each() {
                win.handed(a);
            }
            return update_alone(win, rest, dst, base.reg, v, old);
        }
    }
    let copied = match v.as_cell() {
        Some(cell) => heap.copy_set(cell, sets.layout, sets.at, new),
        None => Err(NotCopied::Other),
    };
    let copy = match copied {
        Ok(copy) => copy,
        Err(why) => {
            let why = not_copied(heap, v, why);
            take_back_each(&win, heap, sets.each().map(|(_, a)| a))?;
            return Err(why);
        }
    };
    for (_, a) in sets.each() {
        win.handed(a);
    }
    let mut dead = false;
    if base.moved {
        dead = win.drop(heap, Dead(base.reg)).is_err();
    }
    win.put(*dst, Value::cell(copy));
    Ok(unless(dead)?)
}

/// The end of an update that wrote to `v`, whose cell nothing else holds, and had
/// `old` there.
#[inline(never)]
fn update_alone<const N: usize>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    base: Reg,
    v: Value,
    old: [Value; N],
) -> Result<(), Stop> {
    win.taken(Taken(base));
    let mut dead = false;
    for old in old {
        if let Some(old) = old.as_cell() {
            dead |= rest.heap.release(old).is_err();
        }
    }
    win.put(*dst, v);
    Ok(unless(dead)?)
}

/// [`Window::add`] each of `args`, or at a freed cell none of them.
#[inline(always)]
fn add_each(
    win: &Window<'_>,
    heap: &mut Heap,
    args: impl Iterator<Item = Arg<Reg>> + Clone,
) -> Result<(), DeadCell> {
    for (n, a) in args.clone().enumerate() {
        if let Err(dead) = win.add(heap, a) {
            take_back_each(win, heap, args.take(n))?;
            return Err(dead);
        }
    }
    Ok(())
}

/// [`Window::take_back`] each of `args`.
#[cold]
#[inline(never)]
fn take_back_each(
    win: &Window<'_>,
    heap: &mut Heap,
    args: impl Iterator<Item = Arg<Reg>>,
) -> Result<(), DeadCell> {
    for a in args {
        win.take_back(heap, a)?;
    }
    Ok(())
}

/// [`update`] of more fields, or of a long constructor.
#[inline(never)]
fn update_apart(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    base: Arg<Reg>,
    layout: Layout,
    sets: AssignList,
) -> Result<(), Stop> {
    let sets = sets.sets(&rest.code.lists);
    let heap = &mut rest.heap;
    add_each(&win, heap, sets.iter().map(|set| set.value))?;
    let v = win.get(base.reg);
    let last = sets.last().map_or(0, |set| usize::from(set.field));
    let cell = v.as_cell().filter(|_| base.moved);
    let cell = cell.filter(|c| heap.has_field(*c, layout, last));
    let mut dead = false;
    let made = match cell.filter(|c| heap.unique(*c) == Ok(true)) {
        Some(cell) => {
            for set in sets {
                let v = win.hand(set.value);
                let old = heap.set_field(cell, usize::from(set.field), v);
                if let Some(old) = old.and_then(Value::as_cell) {
                    dead |= heap.release(old).is_err();
                }
            }
            win.taken(Taken(base.reg));
            cell
        }
        None => {
            let each = sets.iter().map(|s| (s.field, win.get(s.value.reg)));
            let each: smallvec::SmallVec<[(u16, Value); STRIDE]> = each.collect();
            let copied = match v.as_cell() {
                Some(cell) => heap.copy_set_wide(cell, layout, &each),
                None => Err(NotCopied::Other),
            };
            let copy = match copied {
                Ok(copy) => copy,
                Err(why) => {
                    let why = not_copied(heap, v, why);
                    take_back_each(&win, heap, sets.iter().map(|set| set.value))?;
                    return Err(why);
                }
            };
            for set in sets {
                win.handed(set.value);
            }
            if base.moved {
                dead = win.drop(heap, Dead(base.reg)).is_err();
            }
            copy
        }
    };
    win.put(*dst, Value::cell(made));
    Ok(unless(dead)?)
}

/// The stop for an update of `v` that made no copy.
#[cold]
#[inline(never)]
fn not_copied(heap: &Heap, v: Value, why: NotCopied) -> Stop {
    match why {
        NotCopied::Refused(why) => fault(why),
        NotCopied::Other => match v.as_cell().map(|cell| heap.unique(cell)) {
            Some(Err(dead)) => dead.into(),
            Some(Ok(_)) | None => Stop::broken(Broken::UpdatedOther(v.view())),
        },
    }
}

/// Take the constructor or the tuple in `src` apart, which is as `like` says. Each field goes to its register in
/// `dsts`.
///
/// First the fields have their references: the cell's own when nothing else held
/// it, and then it is freed, and one more for each when something did. Only then is a register
/// written. So one of them may be `src`.
///
/// What stops this is a freed cell that another reference was to be added to, and nothing has then
/// changed. A field that only moves is not looked at.
///
/// A cell that `Heap::open` does not take goes to [`open_apart`], which keeps
/// another order.
#[inline(always)]
fn open<const N: usize>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dsts: &[Dst<Reg>; N],
    src: Taken<Reg>,
    like: Unshared,
) -> Result<(), BadProgram> {
    let heap = &mut rest.heap;
    let cell = win.get(src.0).as_cell();
    let fields = match cell.and_then(|cell| heap.open::<N>(cell, like)) {
        Some(Opened::Alone(fields)) => fields,
        Some(Opened::Held(cell, fields)) => {
            let mut counted = true;
            for v in fields {
                if let Some(cell) = v.as_cell() {
                    counted &= heap.count_up(cell);
                }
            }
            if !counted {
                return open_uncounted(win, rest, dsts, src, cell);
            }
            fields
        }
        None => {
            return open_apart(win, rest, Fields::all(dsts).dsts(), src, like.layout());
        }
    };
    win.taken(src);
    for (dst, v) in dsts.iter().zip(fields) {
        win.put(*dst, v);
    }
    Ok(())
}

/// The rest of an [`open`] of `cell`, which something else holds and which has lost a holder. A
/// reference has been added to each of its fields that is counted, and some are not.
#[cold]
#[inline(never)]
fn open_uncounted<const N: usize>(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dsts: &[Dst<Reg>; N],
    src: Taken<Reg>,
    cell: Cell,
) -> Result<(), BadProgram> {
    let heap = &mut rest.heap;
    let mut fields = [Value::NIL; N];
    for (i, v) in fields.iter_mut().enumerate() {
        *v = heap.field(cell, i).ok_or(DeadCell)?;
    }
    heap.count_down(&fields.map(Value::bits));
    let dsts = Fields::all(dsts);
    open_held(win, rest, &dsts, src, cell, fields)
}

/// [`open`] of a constructor with fields that go to no register.
///
/// Such a field gets no reference when something else holds the cell, and is given up when nothing
/// does. When a freed cell was to be given up, everything else is done.
#[inline(always)]
fn open_some<const N: usize>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dsts: &Fields<Reg, N>,
    src: Taken<Reg>,
    like: Unshared,
) -> Result<(), BadProgram> {
    let heap = &mut rest.heap;
    let cell = win.get(src.0).as_cell();
    match cell.and_then(|cell| heap.open::<N>(cell, like)) {
        Some(Opened::Alone(fields)) => {
            win.taken(src);
            let mut unread = false;
            for (dst, v) in dsts.dsts().iter().zip(fields) {
                match dst.dst() {
                    Some(dst) => win.put(*dst, v),
                    None => unread |= v.as_cell().is_some(),
                }
            }
            if unread {
                // They are put together here, so that only this way has them in memory.
                return give_up_unread(heap, dsts, fields.map(|v| v));
            }
            Ok(())
        }
        Some(Opened::Held(cell, fields)) => open_held(win, rest, dsts, src, cell, fields),
        None => open_apart(win, rest, dsts.dsts(), src, like.layout()),
    }
}

/// Give up each of `fields` that goes to no register.
#[inline(never)]
fn give_up_unread<const N: usize>(
    heap: &mut Heap,
    dsts: &Fields<Reg, N>,
    fields: [Value; N],
) -> Result<(), BadProgram> {
    let mut dead = false;
    for (dst, v) in dsts.dsts().iter().zip(fields) {
        if dst.dst().is_none()
            && let Some(cell) = v.as_cell()
        {
            dead |= heap.release_apart(cell).is_err();
        }
    }
    Ok(unless(dead)?)
}

/// The rest of [`open_some`] for `cell`, which something else holds and which has
/// lost a holder.
#[inline(never)]
fn open_held<const N: usize>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dsts: &Fields<Reg, N>,
    src: Taken<Reg>,
    cell: Cell,
    fields: [Value; N],
) -> Result<(), BadProgram> {
    let heap = &mut rest.heap;
    for (n, (dst, v)) in dsts.dsts().iter().zip(fields).enumerate() {
        if dst.dst().is_some() && heap.own(v).is_err() {
            return Err(unshare(heap, dsts, cell, n));
        }
    }
    win.taken(src);
    for (dst, v) in dsts.dsts().iter().zip(fields) {
        if let Some(dst) = dst.dst() {
            win.put(*dst, v);
        }
    }
    Ok(())
}

/// Give `cell` its holder back, and take back the references added to its first
/// `n` fields, because the one after them is a freed cell.
#[cold]
#[inline(never)]
fn unshare<const N: usize>(
    heap: &mut Heap,
    dsts: &Fields<Reg, N>,
    cell: Cell,
    n: usize,
) -> BadProgram {
    let mut undone = heap.share(cell);
    for (i, dst) in dsts.dsts().iter().enumerate().take(n) {
        if dst.dst().is_some()
            && let Some(field) = heap.field(cell, i).and_then(Value::as_cell)
        {
            undone = undone.and(heap.release(field));
        }
    }
    undone.err().unwrap_or(DeadCell).into()
}

/// [`open`] of any cell: one whose fields are in a list, a long one, one that is
/// never counted, and one that cannot be taken apart.
///
/// It goes field by field: each has its reference and then its register is written.
/// The cell is given up last, so until then its fields are there, whatever held it besides.
/// At a freed field that another reference was to be added to, the fields before it are in
/// their registers.
#[cold]
#[inline(never)]
fn open_apart(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dsts: &[MaybeDst<Reg>],
    src: Taken<Reg>,
    like: Layout,
) -> Result<(), BadProgram> {
    let v = win.get(src.0);
    let heap = &mut rest.heap;
    let cell = v.as_cell().ok_or_else(|| opened_other(v))?;
    let alone = heap.unique(cell)?;
    if !heap.is_ctor(cell, like, dsts.len()) {
        return Err(opened_other(v));
    }
    win.taken(src);
    let mut dead = false;
    for (run, dsts) in dsts.chunks(STRIDE).enumerate() {
        let fields = heap.run_of_values(cell, run);
        for (dst, v) in dsts.iter().zip(fields) {
            match (dst.dst(), v.as_cell()) {
                (Some(dst), _) => {
                    if !alone {
                        heap.own(v)?;
                    }
                    win.put(*dst, v);
                }
                (None, Some(cell)) if alone => dead |= heap.release_apart(cell).is_err(),
                (None, _) => {}
            }
        }
    }
    if alone {
        heap.discard(cell)?;
    } else {
        heap.release(cell)?;
    }
    Ok(unless(dead)?)
}

/// The stop for a freed cell, when `dead` says there was one.
#[inline(always)]
fn unless(dead: bool) -> Result<(), DeadCell> {
    if dead { Err(DeadCell) } else { Ok(()) }
}

/// The stop for taking `v` apart as a constructor or a tuple it is not.
#[cold]
#[inline(never)]
fn opened_other(v: Value) -> BadProgram {
    Broken::OpenedOther(v.view()).into()
}

#[inline(never)]
fn bits(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    op: BitsOp,
    args: &Joins<Reg, 8>,
) -> Result<(), Stop> {
    if op == BitsOp::Append {
        return append_bits(win, rest, dst, args);
    }
    if op == BitsOp::AppendInt {
        return append_int(win, rest, dst, args);
    }
    let v = rest.bits_op(op, win.regs(), args.regs())?;
    Ok(win.put_any(&mut rest.heap, dst, v)?)
}

#[inline(never)]
fn bits_wide(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    op: BitsOp,
    regs: &[Reg],
) -> Result<(), Stop> {
    let v = rest.bits_op(op, win.regs(), regs)?;
    Ok(win.put_any(&mut rest.heap, dst, v)?)
}

/// The binaries in `args` joined. When the first is taken and nothing else holds it, the others go
/// behind it in its cell if they have room there.
#[inline(never)]
fn append_bits(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    args: &Joins<Reg, 8>,
) -> Result<(), Stop> {
    let [a, b] = args.regs() else {
        return append_many_bits(win, rest, dst, args);
    };
    let left = match args.taken().map(|first| win.given(first)) {
        Some(given) if put_bits(&mut rest.heap, &given, win.get(*b)) => {
            return put_given(win, rest, dst, given);
        }
        given => given,
    };
    let v = rest.append(win.get(*a), win.get(*b))?;
    if let Some(given) = left {
        win.drop_given(&mut rest.heap, given)?;
    }
    Ok(win.put_any(&mut rest.heap, dst, v)?)
}

/// The binary in `args` with the bits of the Int there behind it. When the binary is taken and nothing else
/// holds it, they go behind it in its cell if they have room there.
#[inline(never)]
fn append_int(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    args: &Joins<Reg, 8>,
) -> Result<(), Stop> {
    let (Some(taken), [first, n, width]) = (args.taken(), args.regs()) else {
        let v = rest.bits_op(BitsOp::AppendInt, win.regs(), args.regs())?;
        return Ok(win.put_any(&mut rest.heap, dst, v)?);
    };
    let (first, n, width) = (win.get(*first), win.get(*n), win.get(*width));
    let given = win.given(taken);
    if put_int(&mut rest.heap, &given, n, width) {
        return put_given(win, rest, dst, given);
    }
    // More than a word of bits, or a big Int's, go there as a binary of their own does.
    let more = rest.bits_of_int(n, width)?;
    let put = put_bits(&mut rest.heap, &given, more);
    let joined = match put {
        true => None,
        false => Some(rest.append(first, more)),
    };
    rest.release(more)?;
    match joined {
        None => put_given(win, rest, dst, given),
        Some(v) => {
            win.drop_given(&mut rest.heap, given)?;
            Ok(win.put_any(&mut rest.heap, dst, v?)?)
        }
    }
}

/// Put the low `width` bits of the Int `n` behind `given` in its cell, when nothing else holds it, there is
/// room and they are no more than a word, and say whether they are there.
#[inline(always)]
fn put_int(heap: &mut Heap, given: &Given, n: Value, width: Value) -> bool {
    let (Some(n), Some(width @ 1..=64)) = (n.small_int(), width.small_int()) else {
        return false;
    };
    let width = width.cast_unsigned();
    let sole = binary::sole(heap, given);
    sole.is_some_and(|sole| sole.push_word(heap, binary::int_word(n, width), width))
}

/// [`append_bits`] of more than two, which go behind the first only where it is in a box.
#[inline(never)]
fn append_many_bits(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    args: &Joins<Reg, 8>,
) -> Result<(), Stop> {
    let left = match args.taken().map(|first| win.given(first)) {
        Some(given) if put_many_bits(&win, rest, &given, args.regs())? => {
            return put_given(win, rest, dst, given);
        }
        given => given,
    };
    let v = rest.bits_op(BitsOp::Concat, win.regs(), args.regs())?;
    if let Some(given) = left {
        win.drop_given(&mut rest.heap, given)?;
    }
    Ok(win.put_any(&mut rest.heap, dst, v)?)
}

/// Put all but the first of the binaries in `regs` behind `given`, which is the first, when
/// nothing else holds it and it is in a box with room for them, and say whether they are there.
#[inline(always)]
fn put_many_bits(
    win: &Window<'_>,
    rest: &mut Rest<'_, '_>,
    given: &Given,
    regs: &[Reg],
) -> Result<bool, Stop> {
    match binary::sole_in_box(&rest.heap, given) {
        Some(sole) => rest.extend_bits(win.regs(), sole, regs),
        None => Ok(false),
    }
}

/// Put the bits `more` behind `given` in its cell, when nothing else holds it and there is room,
/// and say whether they are there.
#[inline(always)]
fn put_bits(heap: &mut Heap, given: &Given, more: Value) -> bool {
    let Some(sole) = binary::sole(heap, given) else {
        return false;
    };
    match sole.push(heap, more) {
        Behind::Put => true,
        Behind::Not => false,
        Behind::More(sole) => sole.append(heap, more),
    }
}

/// [`Ins::ByteAt`] of a slice or a literal, and of a place where there is no byte.
#[inline(never)]
fn byte_at(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    bin: Src<Reg>,
    index: &IntSrc<Reg>,
) -> Result<(), Stop> {
    let v = rest.byte_at(win.look(bin), win.look_int(index))?;
    win.end_rare(&mut rest.heap, &[index], true)?;
    Ok(win.put_any(&mut rest.heap, dst, v)?)
}

/// A new string of what `${v}` shows, for a `v` that is none.
#[inline(never)]
fn make_text(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    v: Value,
) -> Result<(), Stop> {
    let v = rest.text_shown(v)?;
    Ok(win.put_any(&mut rest.heap, dst, v)?)
}

/// [`Ins::Append`] of strings that are like most ([`text::join_near`]), and whether they were. Nothing
/// has changed when they were not.
#[inline(never)]
fn append_near(mut win: Window<'_>, heap: &mut Heap, append: &Ins<Reg>) -> bool {
    let Ins::Append { dst, first, more } = *append else {
        return false;
    };
    if dst.over {
        return append_over(win, heap, append);
    }
    match text::join_near(heap, &win.given(first), win.look(more)) {
        Some(v) => {
            win.taken(first);
            win.put(Dst(dst.reg), v);
            true
        }
        None => false,
    }
}

/// [`append_near`] over what ends there, which is most often the string in `more`.
#[inline(never)]
fn append_over(mut win: Window<'_>, heap: &mut Heap, append: &Ins<Reg>) -> bool {
    let Ins::Append { dst, first, more } = *append else {
        return false;
    };
    let ends = win.get(dst.reg).as_cell();
    if ends.is_some_and(|cell| !heap.can_release_near(cell)) {
        return false;
    }
    match text::join_near(heap, &win.given(first), win.look(more)) {
        Some(v) => {
            win.taken(first);
            win.put(Dst(dst.reg), v);
            if let Some(cell) = ends {
                heap.release_near(cell);
            }
            true
        }
        None => false,
    }
}

/// [`Ins::Append`] of any two.
#[inline(never)]
fn append_apart(win: Window<'_>, rest: &mut Rest<'_, '_>, append: &Ins<Reg>) -> Result<(), Stop> {
    let Ins::Append { first, more, .. } = append else {
        return Err(Stop::broken(Broken::NoPlace));
    };
    match text::sole(&rest.heap, &win.given(*first)) {
        Some(sole) if sole.may_grow(&rest.heap, win.look(*more)) => {
            append_behind(win, rest, append, sole)
        }
        Some(_) | None => append_new(win, rest, append),
    }
}

/// [`append_apart`] behind `sole`, which is the first.
#[inline(never)]
fn append_behind(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    append: &Ins<Reg>,
    sole: Sole,
) -> Result<(), Stop> {
    let Ins::Append { dst, first, more } = append else {
        return Err(Stop::broken(Broken::NoPlace));
    };
    let given = win.given(*first);
    if sole.append(&mut rest.heap, win.look(*more)) {
        return Ok(win.put_given(&mut rest.heap, dst, given)?);
    }
    concat_behind(win, rest, dst, given, sole, &[first.0, more.0])
}

/// [`append_apart`] in a new string.
#[inline(never)]
fn append_new(win: Window<'_>, rest: &mut Rest<'_, '_>, append: &Ins<Reg>) -> Result<(), Stop> {
    let Ins::Append { dst, first, more } = append else {
        return Err(Stop::broken(Broken::NoPlace));
    };
    let given = win.given(*first);
    new_string_taken(win, rest, dst, given, &[first.0, more.0])
}

/// Join `parts`. When the first is taken and nothing else holds it, the others go behind it in
/// its cell if they have room there.
#[inline(never)]
fn concat(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    parts: &Joins<Reg, 8>,
) -> Result<(), Stop> {
    let regs = parts.regs();
    let Some(first) = parts.taken() else {
        return new_string(win, rest, dst, regs);
    };
    let given = win.given(first);
    match regs {
        [_, more] => concat_two(win, rest, dst, given, *more, regs),
        _ => concat_many(win, rest, dst, given, regs),
    }
}

/// [`concat`] of two parts, of which the first is given and the other is in `more`.
#[inline(never)]
fn concat_two(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    given: Given,
    more: Reg,
    regs: &[Reg],
) -> Result<(), Stop> {
    match text::sole(&rest.heap, &given) {
        Some(sole) if sole.may_grow(&rest.heap, win.get(more)) => {
            concat_behind(win, rest, dst, given, sole, regs)
        }
        Some(_) | None => new_string_taken(win, rest, dst, given, regs),
    }
}

/// [`concat`] of more than two parts, of which the first is given. They go behind it only where
/// it is in a box. A shorter one seldom has room for them, and to look costs more than it saves.
#[inline(never)]
fn concat_many(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    given: Given,
    regs: &[Reg],
) -> Result<(), Stop> {
    match text::sole_in_box(&rest.heap, &given) {
        Some(sole) => concat_behind(win, rest, dst, given, sole, regs),
        None => new_string_apart(win, rest, dst, given, regs),
    }
}

/// A new string of `parts` in `dst`.
#[inline(never)]
fn new_string(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    parts: &[Reg],
) -> Result<(), Stop> {
    let v = rest.concat(win.regs(), parts)?;
    Ok(win.put_any(&mut rest.heap, dst, v)?)
}

/// [`new_string`], when the first of `parts` is taken.
#[inline(always)]
fn new_string_taken(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    first: Given,
    parts: &[Reg],
) -> Result<(), Stop> {
    let v = rest.concat(win.regs(), parts)?;
    win.drop_given(&mut rest.heap, first)?;
    Ok(win.put_any(&mut rest.heap, dst, v)?)
}

/// [`new_string_taken`] out of line.
#[inline(never)]
fn new_string_apart(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    first: Given,
    parts: &[Reg],
) -> Result<(), Stop> {
    new_string_taken(win, rest, dst, first, parts)
}

/// The string or binary `given`, with the other part of the join behind it now, in `dst`.
#[inline(never)]
fn put_given(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    given: Given,
) -> Result<(), Stop> {
    Ok(win.put_given(&mut rest.heap, dst, given)?)
}

/// [`concat`] behind `sole`, which is `given`.
#[inline(never)]
fn concat_behind(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &AnyDst<Reg>,
    given: Given,
    sole: Sole,
    regs: &[Reg],
) -> Result<(), Stop> {
    let put = match regs {
        [_, more] if sole.append(&mut rest.heap, win.get(*more)) => true,
        [_, more @ ..] => rest.put_behind(win.regs(), sole, more)?,
        [] => false,
    };
    if put {
        put_given(win, rest, dst, given)
    } else {
        new_string_apart(win, rest, dst, given, regs)
    }
}

/// A new array of what `given` hands on in `dst`. As in `new_cell!`, the operands are gone
/// over twice, and an array that is refused has taken nothing.
#[inline(always)]
fn array<G: Hands + ?Sized>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    given: &G,
) -> Result<(), Stop> {
    let len = given.hands().len();
    if len == 0 || len > flat::MOST {
        return long_array(win, rest, dst, given);
    }
    for a in given.hands() {
        win.add(&mut rest.heap, a)?;
    }
    let values = given.hands().map(|a| win.hand(a));
    match flat::in_freed(&mut rest.heap, values) {
        Some(made) => {
            win.put(*dst, made);
            Ok(())
        }
        None => array_at_end(win, rest, dst, given),
    }
}

/// [`array`], for an instruction that is a call out of the loop.
#[inline(never)]
fn array_apart<G: Hands + ?Sized>(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    given: &G,
) -> Result<(), Stop> {
    array(win, rest, dst, given)
}

/// The rest of [`array`] when no freed cell has the size.
#[inline(never)]
fn array_at_end<G: Hands + ?Sized>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    given: &G,
) -> Result<(), Stop> {
    let mut from = win.lend();
    let values = given.hands().map(move |a| from.hand(a));
    match flat::at_end(&mut rest.heap, values) {
        Ok(made) => {
            win.put(*dst, made);
            Ok(())
        }
        Err(refused) => {
            for a in given.hands() {
                win.take_back(&mut rest.heap, a)?;
            }
            Err(fault(refused))
        }
    }
}

/// [`array`] of more elements than one cell has, or of none.
#[inline(never)]
fn long_array<G: Hands + ?Sized>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    given: &G,
) -> Result<(), Stop> {
    let mut values = Vec::with_capacity(given.hands().len());
    for a in given.hands() {
        values.push(win.pass(&mut rest.heap, a)?);
    }
    let made = array::from_values(&mut rest.heap, &values).map_err(fault)?;
    win.put(*dst, made);
    Ok(())
}

/// The array in `src`, which is `s`, as one that stores its elements, with one
/// reference. The reference is the register's when `src` gives it up, so
/// an array that nothing else holds has a count of 1. A range stores none, so the array of
/// its elements is built.
#[inline(always)]
fn to_change(
    win: &mut Window<'_>,
    rest: &mut Rest<'_, '_>,
    src: Arg<Reg>,
    s: Seq,
) -> Result<Stored, Stop> {
    match s {
        // There is no reference to take.
        Seq::Empty => Ok(Stored::Empty),
        Seq::Flat(flat) => {
            take_or_share(win, rest, src, flat.cell())?;
            Ok(Stored::Flat(flat))
        }
        Seq::Tree(cell) => {
            take_or_share(win, rest, src, cell)?;
            Ok(Stored::Tree(cell))
        }
        Seq::Range { start, end } => {
            let a = rest.built(start, end)?;
            let_go(win, rest, src)?;
            Ok(a)
        }
    }
}

/// Give up what the register of `src` holds, when `src` does.
#[inline(always)]
fn let_go(win: &mut Window<'_>, rest: &mut Rest<'_, '_>, src: Arg<Reg>) -> Result<(), DeadCell> {
    match src.moved {
        true => win.drop(&mut rest.heap, Dead(src.reg)),
        false => Ok(()),
    }
}

/// A reference to `cell`, which the register of `src` holds. It is the register's own when
/// `src` gives it up.
#[inline(always)]
fn take_or_share(
    win: &mut Window<'_>,
    rest: &mut Rest<'_, '_>,
    src: Arg<Reg>,
    cell: Cell,
) -> Result<(), DeadCell> {
    win.handed(src);
    match src.moved {
        true => Ok(()),
        false => rest.heap.share(cell),
    }
}

/// Put `x`, with its reference, at `end` of `of`, and that in `dst`, when it is an array that nothing
/// else holds. They are what `gives` hands over. Whether it did. Otherwise nothing has changed.
// The one call here is the last thing that it does, which is a jump. So it saves no registers, as long as
// nothing comes behind that.
#[inline(never)]
fn push_near(
    mut win: Window<'_>,
    heap: &mut Heap,
    dst: Dst<Reg>,
    of: Value,
    x: Value,
    end: End,
    gives: [Arg<Reg>; 2],
) -> bool {
    if !array::push_alone(heap, of, x, end) {
        return push_grown(win, heap, dst, of, x, end, gives);
    }
    for a in gives {
        win.handed(a);
    }
    win.put(dst, of);
    true
}

/// [`push_near`] of a cell that stays in its register. It has its reference first, so that an array that
/// is put in itself has another holder.
#[inline(never)]
fn push_lent(win: Window<'_>, heap: &mut Heap, push: &Ins<Reg>) -> bool {
    let Ins::ArrayPush {
        ref dst,
        src,
        item,
        end,
    } = *push
    else {
        return false;
    };
    let (of, x) = (win.get(src.reg), win.get(item.reg));
    let Some(cell) = x.as_cell().filter(|cell| heap.share(*cell).is_ok()) else {
        return false;
    };
    let did = push_near(win, heap, *dst, of, x, end, [item, src]);
    if !did {
        heap.count_one_less(cell);
    }
    did
}

/// [`push_near`] where a short array is made, in the space of a freed cell.
#[inline(never)]
fn push_grown(
    mut win: Window<'_>,
    heap: &mut Heap,
    dst: Dst<Reg>,
    of: Value,
    x: Value,
    end: End,
    gives: [Arg<Reg>; 2],
) -> bool {
    let made = match of.as_cell() {
        Some(cell) => match flat::push_doubled(heap, cell, x, end) {
            Some(new) => Some(new),
            None => return push_past_edge(win, heap, dst, of, x, end, gives),
        },
        None if of.bits() == Value::EMPTY_ARRAY.bits() => flat::one_in_freed(heap, x),
        None => None,
    };
    let Some(made) = made else {
        return false;
    };
    for a in gives {
        win.handed(a);
    }
    win.put(dst, Value::cell(made));
    true
}

/// [`push_near`] of a tree whose edge there is full.
#[inline(never)]
fn push_past_edge(
    mut win: Window<'_>,
    heap: &mut Heap,
    dst: Dst<Reg>,
    of: Value,
    x: Value,
    end: End,
    gives: [Arg<Reg>; 2],
) -> bool {
    let cell = of.as_cell();
    if !cell.is_some_and(|cell| array::push_past_edge(heap, cell, x, end)) {
        return false;
    }
    for a in gives {
        win.handed(a);
    }
    win.put(dst, of);
    true
}

/// What the `ArrayPush` that `push` is does, where [`push_near`] was not asked or did not do it.
#[inline(never)]
fn array_push(mut win: Window<'_>, rest: &mut Rest<'_, '_>, push: &Ins<Reg>) -> Result<(), Stop> {
    let Ins::ArrayPush {
        ref dst,
        src,
        item,
        end,
    } = *push
    else {
        return Err(Stop::broken(Broken::NoPlace));
    };
    let held = win.get(src.reg).as_cell();
    if let Some(cell) = held.filter(|cell| flat::may_push_twin(&rest.heap, *cell)) {
        win.add(&mut rest.heap, item)?;
        if let Some(made) = push_held(&mut rest.heap, cell, win.get(item.reg), end) {
            win.handed(item);
            if src.moved {
                rest.heap.count_one_less(cell);
                win.handed(src);
            }
            win.put(*dst, Value::cell(made));
            return Ok(());
        }
        win.take_back(&mut rest.heap, item)?;
    }
    let s = rest.seq(win.get(src.reg))?;
    let x = win.pass(&mut rest.heap, item)?;
    let a = match to_change(&mut win, rest, src, s) {
        Ok(a) => a,
        Err(stop) => return Err(rest.give_back([x], stop)),
    };
    let pushed = array::push(&mut rest.heap, a, x, end).map_err(fault)?;
    win.put(*dst, pushed);
    Ok(())
}

/// The short array `cell`, which something else holds too, with `x` at `end`, in the space of a freed
/// cell. The caller keeps its reference to `cell`.
#[inline(never)]
fn push_held(heap: &mut Heap, cell: Cell, x: Value, end: End) -> Option<Cell> {
    match flat::push_twin(heap, cell, x, end) {
        flat::Twin::Made(new) => Some(new),
        flat::Twin::Cells => flat::push_cells(heap, cell, x, end),
        flat::Twin::Not => None,
    }
}

/// The array in `src` with the values in `items` at `end` of it.
#[inline(never)]
fn array_extend(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    src: Arg<Reg>,
    items: &[Arg<Reg>],
    end: End,
) -> Result<(), Stop> {
    let s = rest.seq(win.get(src.reg))?;
    let mut values: smallvec::SmallVec<[Value; 8]> = smallvec::SmallVec::with_capacity(items.len());
    for a in items {
        values.push(win.pass(&mut rest.heap, *a)?);
    }
    let a = match to_change(&mut win, rest, src, s) {
        Ok(a) => a,
        Err(stop) => return Err(rest.give_back(values, stop)),
    };
    let longer = array::extend(&mut rest.heap, a, &values, end).map_err(fault)?;
    win.put(*dst, longer);
    Ok(())
}

/// The arrays in `a` and `b`, one after the other, into `dst`. Gives where the run goes on,
/// which is at `next` once that is done. Until then it is at this instruction again, and what
/// is left to join is in `a` and `b`.
// The loop would keep the place it came from in a register of its own if it could see that
// this one goes back to it, and every instruction would pay for that.
#[inline(never)]
fn array_join(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    [a, b]: [Taken<Reg>; 2],
    next: usize,
) -> Result<usize, Stop> {
    let (l, r) = (rest.seq(win.get(a.0))?, rest.seq(win.get(b.0))?);
    let l = to_change(&mut win, rest, Arg::moved(a.0), l)?;
    let r = match to_change(&mut win, rest, Arg::moved(b.0), r) {
        Ok(r) => r,
        Err(stop) => return Err(rest.give_back([l.value()], stop)),
    };
    // A range that is all of the join is an array of its elements by now. Kept as a range it
    // would be built again by each push on it and each write to it.
    match array::join(&mut rest.heap, l, r).map_err(fault)? {
        Joined::All(joined) => {
            win.put(*dst, joined);
            Ok(next)
        }
        Joined::Some(l, r) => {
            win.set(a.0, l);
            win.set(b.0, r);
            Ok(next.wrapping_sub(1))
        }
    }
}

/// What became of a step of `[h, ..t]` that was tried the short way.
enum Stepped {
    Done,
    /// It is done, but nothing wants the first element, which is this and is the caller's.
    Frees(Cell),
    /// The array has no first element.
    Empty,
    /// Nothing has changed, and it is done the long way.
    Other,
}

/// The first element of `of` into `head`, and the array of the others into `tail`, when `of` is an array
/// that nothing else holds. It is what `gives` hands over.
// The one call here is the last thing that it does, as in [`push_near`].
#[inline(never)]
fn uncons_near(
    win: Window<'_>,
    heap: &mut Heap,
    head: MaybeHit<Reg>,
    tail: Hit<Reg>,
    of: Value,
    gives: Arg<Reg>,
) -> Stepped {
    let Some(cell) = of.as_cell() else {
        return match of.bits() == Value::EMPTY_ARRAY.bits() {
            true => Stepped::Empty,
            false => Stepped::Other,
        };
    };
    match array::next(heap, cell) {
        Some(first) => stepped(win, (head, first), (tail, of), gives),
        None => uncons_edge(win, heap, head, tail, cell, gives),
    }
}

/// Put `first`, with its reference, and `left` where a step of `[h, ..t]` puts them.
#[inline(always)]
fn stepped(
    mut win: Window<'_>,
    (head, first): (MaybeHit<Reg>, Value),
    (tail, left): (Hit<Reg>, Value),
    gives: Arg<Reg>,
) -> Stepped {
    win.handed(gives);
    win.hit(tail, left);
    match (head.hit(), first.as_cell()) {
        (Some(head), _) => {
            win.hit(*head, first);
            Stepped::Done
        }
        (None, Some(first)) => Stepped::Frees(first),
        (None, None) => Stepped::Done,
    }
}

/// [`uncons_near`] of a short array that has one element, and of a tree that has one in its head.
#[inline(never)]
fn uncons_edge(
    win: Window<'_>,
    heap: &mut Heap,
    head: MaybeHit<Reg>,
    tail: Hit<Reg>,
    cell: Cell,
    gives: Arg<Reg>,
) -> Stepped {
    if heap.has_others(cell) {
        return uncons_taken(win, heap, head, tail, cell, gives);
    }
    let (first, left) = match flat::take_only(heap, cell) {
        Some(first) => (first, Value::EMPTY_ARRAY),
        None => match array::next_past_edge(heap, cell) {
            Some(first) => (first, Value::cell(cell)),
            None => return Stepped::Other,
        },
    };
    stepped(win, (head, first), (tail, left), gives)
}

/// [`uncons_near`] of a short array that something else holds too.
#[inline(never)]
fn uncons_taken(
    win: Window<'_>,
    heap: &mut Heap,
    head: MaybeHit<Reg>,
    tail: Hit<Reg>,
    cell: Cell,
    gives: Arg<Reg>,
) -> Stepped {
    let Some(flat) = Flat::of(heap, cell) else {
        return Stepped::Other;
    };
    let wants = head.hit().is_some();
    // Where it is refused the long way is too, and says why.
    let Ok(Some((first, left))) = flat::uncons(heap, flat, wants) else {
        return Stepped::Other;
    };
    heap.count_one_less(cell);
    stepped(win, (head, first), (tail, left), gives)
}

/// What the `ArrayUncons` that `uncons` is does, where [`uncons_near`] was not asked or did not do it.
/// Whether the array has a first element.
#[inline(never)]
fn array_uncons(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    uncons: &Ins<Reg>,
) -> Result<bool, Stop> {
    let (Ins::ArrayUncons {
        ref head,
        ref tail,
        src,
        ..
    }
    | Ins::ArrayNext {
        ref head,
        ref tail,
        src,
        ..
    }) = *uncons
    else {
        return Err(Stop::broken(Broken::NoPlace));
    };
    let head = head.hit();
    let s = rest.seq(win.get(src.reg))?;
    let wants = head.is_some();
    let found = match s {
        Seq::Empty => return Ok(false),
        Seq::Range { start, end } => rest.uncons_range(start, end, wants)?,
        Seq::Flat(flat) => flat::uncons(&mut rest.heap, flat, wants).map_err(fault)?,
        Seq::Tree(cell) => return uncons_tree(win, rest, head, tail, src, cell),
    };
    let (first, left) = found.ok_or_else(empty_cell)?;
    let_go(&mut win, rest, src)?;
    if let Some(head) = head {
        win.hit(*head, first);
    }
    win.hit(*tail, left);
    Ok(true)
}

/// [`array_uncons`] of the tree `cell`. One that something holds afterwards has the rest of its
/// head shared with what is left, and one that nothing does gives up its parts.
fn uncons_tree(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    head: Option<&Hit<Reg>>,
    tail: &Hit<Reg>,
    src: Arg<Reg>,
    cell: Cell,
) -> Result<bool, Stop> {
    if !src.moved || !rest.heap.unique(cell)? {
        let found = array::uncons(&mut rest.heap, cell, head.is_some());
        let (first, left) = found.map_err(fault)?.ok_or_else(empty_cell)?;
        let_go(&mut win, rest, src)?;
        if let Some(head) = head {
            win.hit(*head, first);
        }
        win.hit(*tail, left);
        return Ok(true);
    }
    if let Some(first) = array::next_in_root(&mut rest.heap, cell) {
        win.handed(src);
        match head {
            Some(head) => win.hit(*head, first),
            None => rest.release(first)?,
        }
        win.hit(*tail, Value::cell(cell));
        return Ok(true);
    }
    let first = array::get(&rest.heap, cell, 0).ok_or_else(empty_cell)?;
    if head.is_some() {
        rest.heap.own(first)?;
    }
    win.handed(src);
    match array::skip(&mut rest.heap, Stored::Tree(cell), 1) {
        Ok(left) => {
            if let Some(head) = head {
                win.hit(*head, first);
            }
            win.hit(*tail, left);
            Ok(true)
        }
        Err(why) => Err(rest.give_back(head.map(|_| first), fault(why))),
    }
}

/// Some elements of the array in `src` into `elements`, and what it has behind those
/// that `split` counts into `tail`. Whether it has the length that `split` says.
#[inline(never)]
fn array_split(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    to: &Hits<Reg, 4>,
    src: Arg<Reg>,
    split: Near,
) -> Result<bool, Stop> {
    split_in::<4, _>(win, rest, to, &to.tail(), src, split.split())
}

/// [`array_split`] of any number of elements.
#[inline(never)]
fn split_wide(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    wide: &SplitWide<Reg>,
    tail: &MaybeHit<Reg>,
    src: Arg<Reg>,
) -> Result<bool, Stop> {
    split_in::<16, _>(win, rest, &*wide.elements, tail, src, wide.split)
}

/// [`array_split`] with room for `N` elements, and for more where there are more.
#[inline(always)]
fn split_in<const N: usize, E: Elements + ?Sized>(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    elements: &E,
    tail: &MaybeHit<Reg>,
    src: Arg<Reg>,
    split: Split,
) -> Result<bool, Stop> {
    let v = win.get(src.reg);
    let Some(cell) = v.as_cell() else {
        return split_empty(win, rest, (elements, tail), v, split);
    };
    if let Some(flat) = Flat::of(&rest.heap, cell) {
        return split_flat::<N, E>(win, rest, elements, tail, src, (split, flat));
    }
    let len = elements.each().len();
    // All zeros, which costs the least to write.
    let mut room = [Value::from_bits(0); N];
    let mut more = Vec::new();
    let found = match room.get_mut(..len) {
        Some(room) => room,
        None => {
            more.resize(len, Value::NIL);
            more.as_mut_slice()
        }
    };
    let Some(r) = array::tree(&rest.heap, cell) else {
        return split_range(win, rest, (elements, tail), src, split, found);
    };
    if !array::fits(r.len() as u64, split.length) {
        return Ok(false);
    }
    let from = split.from as usize;
    let wanted = || elements.each().map(|hit| hit.hit().is_some());
    let mut taken = false;
    match array::head_with(&rest.heap, &r, from, len) {
        // One that this takes, and nothing else holds, hands its elements over.
        Some((head, at)) => {
            taken = src.moved
                && rest.heap.unique(cell)?
                && flat::take_run(&mut rest.heap, head.cell(), at, wanted(), found);
            if !taken {
                head.read_run(&rest.heap, at, found);
            }
        }
        None => rest.run(&r, from, found)?,
    }
    if !taken {
        for (v, wanted) in found.iter().zip(wanted()) {
            if wanted {
                rest.heap.own(*v)?;
            }
        }
    }
    let found = &*found;
    let array = Stored::Tree(cell);
    put_found(
        win,
        rest,
        (elements, tail),
        src,
        split,
        (array, cell, found),
    )
}

/// [`split_in`] of what is no cell, which is the empty array and nothing else.
#[inline(never)]
fn split_empty<E: Elements + ?Sized>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    (elements, tail): (&E, &MaybeHit<Reg>),
    v: Value,
    split: Split,
) -> Result<bool, Stop> {
    rest.seq(v)?;
    if !array::fits(0, split.length) {
        return Ok(false);
    }
    if elements.each().len() > 0 {
        let index = split.from as usize;
        return Err(Stop::broken(Broken::NoArrayElement { index }));
    }
    if let Some(tail) = tail.hit() {
        win.hit(*tail, v);
    }
    Ok(true)
}

/// [`split_in`] of a range. Its elements are made, in `found`.
#[inline(always)]
fn split_range<E: Elements + ?Sized>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    (elements, tail): (&E, &MaybeHit<Reg>),
    src: Arg<Reg>,
    split: Split,
    found: &mut [Value],
) -> Result<bool, Stop> {
    let v = win.get(src.reg);
    let range = v.as_cell().and_then(|c| array::range_at(&rest.heap, c));
    let (start, end) = range.ok_or_else(|| not_an_array(v))?;
    let len = array::range_len(start, end);
    if !array::fits(len, split.length) {
        return Ok(false);
    }
    let first = start.wrapping_add(i64::from(split.from));
    rest.run_of_range(first, elements, found)?;
    let left = match tail.hit() {
        Some(tail) => {
            let from = u64::from(split.length.len);
            match array::slice_of_range(&mut rest.heap, start, from, len) {
                Ok(left) => Some((tail, left)),
                Err(why) => return Err(give_back_wanted(rest, elements, found, fault(why))),
            }
        }
        None => None,
    };
    let_go(&mut win, rest, src)?;
    put_split(win, elements, found, left);
    Ok(true)
}

/// [`split_in`] of a short array. One that this takes and nothing else holds hands its
/// elements over.
#[inline(always)]
fn split_flat<const N: usize, E: Elements + ?Sized>(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    elements: &E,
    tail: &MaybeHit<Reg>,
    src: Arg<Reg>,
    (split, flat): (Split, Flat),
) -> Result<bool, Stop> {
    if !array::fits(flat.len() as u64, split.length) {
        return Ok(false);
    }
    let cell = flat.cell();
    let len = elements.each().len();
    let mut room = [Value::from_bits(0); N];
    let mut more = Vec::new();
    let found = match room.get_mut(..len) {
        Some(room) => room,
        None => {
            more.resize(len, Value::NIL);
            more.as_mut_slice()
        }
    };
    let from = split.from as usize;
    let wanted = || elements.each().map(|hit| hit.hit().is_some());
    let taken = src.moved && flat::take_run(&mut rest.heap, cell, from, wanted(), found);
    if !taken {
        flat.read_run(&rest.heap, from, found);
        for (v, wanted) in found.iter().zip(wanted()) {
            if wanted {
                rest.heap.own(*v)?;
            }
        }
    }
    let found = &*found;
    let array = Stored::Flat(flat);
    put_found(
        win,
        rest,
        (elements, tail),
        src,
        split,
        (array, cell, found),
    )
}

/// Put what a split has `found`, with a reference to each, and what is left behind it of the
/// `array` that `cell` is, in their registers.
#[inline(always)]
fn put_found<E: Elements + ?Sized>(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    (elements, tail): (&E, &MaybeHit<Reg>),
    src: Arg<Reg>,
    split: Split,
    (array, cell, found): (Stored, Cell, &[Value]),
) -> Result<bool, Stop> {
    let left = match tail.hit() {
        Some(tail) => {
            take_or_share(&mut win, rest, src, cell)?;
            match array::skip(&mut rest.heap, array, split.length.len as usize) {
                Ok(left) => Some((tail, left)),
                Err(why) => return Err(give_back_wanted(rest, elements, found, fault(why))),
            }
        }
        None => {
            win.handed(src);
            None
        }
    };
    put_split(win, elements, found, left);
    if left.is_none() && src.moved {
        rest.heap.release(cell)?;
    }
    Ok(true)
}

/// Put what a split found, and what is left behind it, in their registers.
#[inline(always)]
fn put_split<E: Elements + ?Sized>(
    mut win: Window<'_>,
    elements: &E,
    found: &[Value],
    left: Option<(&Hit<Reg>, Value)>,
) {
    for (hit, v) in elements.each().zip(found) {
        if let Some(to) = hit.hit() {
            win.hit(*to, *v);
        }
    }
    if let Some((tail, left)) = left {
        win.hit(*tail, left);
    }
}

/// `stop`, where what a split found is given up.
#[cold]
#[inline(never)]
fn give_back_wanted<E: Elements + ?Sized>(
    rest: &mut Rest<'_, '_>,
    elements: &E,
    found: &[Value],
    stop: Stop,
) -> Stop {
    let wanted = elements.each().zip(found);
    let wanted = wanted.filter(|(hit, _)| hit.hit().is_some());
    rest.give_back(wanted.map(|(_, v)| *v), stop)
}

/// The stop for an instruction whose list is not there.
#[cold]
#[inline(never)]
fn no_split() -> BadProgram {
    Broken::NoPlace.into()
}

/// The elements of the array in `src` from the first of `ends` up to the second,
/// into `dst`. Whether the array has them.
#[inline(never)]
fn array_slice(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &MaybeHit<Reg>,
    src: Arg<Reg>,
    ends: [&IntSrc<Reg>; 2],
) -> Result<bool, Stop> {
    let [start, end] = ends.map(|r| win.look_int(r));
    let span = rest.span(win.get(src.reg), start, end)?;
    win.end_rare(&mut rest.heap, &ends, span.is_some())?;
    let Some(span) = span else {
        return Ok(false);
    };
    let Some(to) = dst.hit() else {
        let_go(&mut win, rest, src)?;
        return Ok(true);
    };
    let Span {
        of,
        from,
        to: until,
    } = span;
    let cut = match of {
        Seq::Flat(_) | Seq::Tree(_) if from < until => {
            let array = to_change(&mut win, rest, src, of)?;
            array::slice(&mut rest.heap, array, from, until).map_err(fault)?
        }
        Seq::Empty | Seq::Flat(_) | Seq::Tree(_) => {
            let_go(&mut win, rest, src)?;
            Value::EMPTY_ARRAY
        }
        Seq::Range { start, .. } => {
            let ends = (from as u64, until as u64);
            let cut = array::slice_of_range(&mut rest.heap, start, ends.0, ends.1);
            let cut = cut.map_err(fault)?;
            let_go(&mut win, rest, src)?;
            cut
        }
    };
    win.hit(*to, cut);
    Ok(true)
}

/// Element `index` of `of`, when that is a tree, into `to`. Finds what ends there and is to be freed, whose
/// reference is the caller's, or else `Nil`. Where it finds nothing it has changed nothing.
// There is no call in this, as in [`set_near`].
#[inline(never)]
fn get_far(
    mut win: Window<'_>,
    heap: &mut Heap,
    of: Value,
    index: Value,
    to: AnyHit<Reg>,
) -> array::Near {
    let found = array::far(heap, of, index);
    let array::Near::Found(v) = found else {
        return found;
    };
    if v.as_cell().is_some_and(|cell| !heap.count_up(cell)) {
        return array::Near::Other;
    }
    let old = win.get(to.reg);
    win.set(to.reg, v);
    if let Some(cell) = old.as_cell()
        && to.over
    {
        if !heap.has_others(cell) {
            return array::Near::Found(old);
        }
        heap.count_one_less(cell);
    }
    array::Near::Found(Value::NIL)
}

/// What the `ArrayGet` that `get` is does, where it is not done yet. Whether the array has the element.
#[inline(never)]
fn array_get(mut win: Window<'_>, rest: &mut Rest<'_, '_>, get: &Ins<Reg>) -> Result<bool, Stop> {
    let Ins::ArrayGet {
        ref dst,
        src,
        ref index,
        ..
    } = *get
    else {
        return Err(Stop::broken(Broken::NoPlace));
    };
    let Some(to) = dst.hit() else {
        return Err(Stop::broken(Broken::NoPlace));
    };
    let of = win.look(src);
    let found = rest.index(of, win.look_int(index))?;
    win.end_rare(&mut rest.heap, &[index], found.is_some())?;
    match found {
        Some(v) => {
            win.hit_any(&mut rest.heap, to, v)?;
            Ok(true)
        }
        None => Ok(false),
    }
}

/// Put `x`, with its reference, at `index` of `of`, and that in `dst`, when it is an array that has
/// the index and that nothing else holds. They are what `gives` hands over. Finds what was there,
/// whose reference is the caller's. Where it finds nothing it has changed nothing.
// There is no call in this, so it saves no registers, and what it finds comes back in two.
#[inline(never)]
fn set_near(
    mut win: Window<'_>,
    heap: &mut Heap,
    dst: Hit<Reg>,
    of: Value,
    index: Value,
    x: Value,
    gives: [Arg<Reg>; 2],
) -> array::Near {
    let found = array::set_alone(heap, of, index, x);
    if let array::Near::Found(_) = found {
        for a in gives {
            win.handed(a);
        }
        win.hit(dst, of);
    }
    found
}

/// [`set_near`] of a cell that stays in its register, as [`push_lent`] is.
#[inline(never)]
fn set_lent(win: Window<'_>, heap: &mut Heap, set: &Ins<Reg>) -> array::Near {
    let Ins::ArraySet {
        ref dst,
        src,
        ref index,
        value,
        ..
    } = *set
    else {
        return array::Near::Other;
    };
    let (of, at, x) = (win.get(src.reg), win.look_int(index), win.get(value.reg));
    let Some(cell) = x.as_cell().filter(|cell| heap.share(*cell).is_ok()) else {
        return array::Near::Other;
    };
    let found = set_near(win, heap, *dst, of, at, x, [value, src]);
    match found {
        array::Near::Found(_) => {}
        array::Near::Past | array::Near::Other => heap.count_one_less(cell),
    }
    found
}

/// What the `ArraySet` that `set` is does to a short array that something else holds too, where
/// there is room for the copy in a freed cell.
// Nothing is called here but at the end, so this saves few registers.
#[inline(never)]
fn set_held(mut win: Window<'_>, heap: &mut Heap, set: &Ins<Reg>) -> Tried {
    let Ins::ArraySet {
        ref dst,
        src,
        ref index,
        value,
        ..
    } = *set
    else {
        return Tried::Other;
    };
    let (of, x) = (win.get(src.reg), win.get(value.reg));
    let Some(cell) = of.as_cell() else {
        return Tried::Other;
    };
    if !value.moved && x.as_cell().is_some() {
        return set_held_cells(win, heap, set);
    }
    let at = win.look_int(index);
    let new = match flat::set_twin(heap, cell, to_usize(at.past_zero()), x) {
        flat::Twin::Made(new) => new,
        flat::Twin::Cells => return set_held_cells(win, heap, set),
        flat::Twin::Not => return flat::past(heap, cell, [at]),
    };
    win.handed(value);
    if src.moved {
        heap.count_one_less(cell);
        win.handed(src);
    }
    win.hit(*dst, Value::cell(new));
    Tried::Done
}

/// [`set_held`] where there are cells to add references to.
#[inline(never)]
fn set_held_cells(mut win: Window<'_>, heap: &mut Heap, set: &Ins<Reg>) -> Tried {
    let Ins::ArraySet {
        ref dst,
        src,
        ref index,
        value,
        ..
    } = *set
    else {
        return Tried::Other;
    };
    let (of, x) = (win.get(src.reg), win.get(value.reg));
    let Some(cell) = of.as_cell() else {
        return Tried::Other;
    };
    let lent = x.as_cell().filter(|_| !value.moved);
    if lent.is_some_and(|x| !heap.count_up(x)) {
        return Tried::Other;
    }
    let at = win.look_int(index);
    let Some((new, old)) = flat::set_cells(heap, cell, to_usize(at.past_zero()), x) else {
        if let Some(x) = lent {
            heap.count_one_less(x);
        }
        return flat::past(heap, cell, [at]);
    };
    // The array that was copied has it still.
    if let Some(old) = old.as_cell() {
        heap.count_one_less(old);
    }
    win.handed(value);
    if src.moved {
        heap.count_one_less(cell);
        win.handed(src);
    }
    win.hit(*dst, Value::cell(new));
    Tried::Done
}

/// What the `ArraySet` that `set` is does, where it is not done yet. Whether the array has the index.
/// Where it has not, this has read the registers and changed nothing.
// It is given the instruction. The loop would have to keep its operands over the call of
// `set_near` to give it those.
#[inline(never)]
fn set_apart(mut win: Window<'_>, rest: &mut Rest<'_, '_>, set: &Ins<Reg>) -> Result<bool, Stop> {
    let Ins::ArraySet {
        ref dst,
        src,
        ref index,
        value,
        ..
    } = *set
    else {
        return Err(Stop::broken(Broken::NoPlace));
    };
    let s = rest.seq(win.get(src.reg))?;
    let i = rest.position_in(win.look_int(index))?;
    let i = i.filter(|i| (*i as u64) < s.len(&rest.heap));
    win.end_rare(&mut rest.heap, &[index], i.is_some())?;
    let Some(i) = i else {
        return Ok(false);
    };
    let x = win.pass(&mut rest.heap, value)?;
    let array = match to_change(&mut win, rest, src, s) {
        Ok(array) => array,
        Err(stop) => return Err(rest.give_back([x], stop)),
    };
    let written = array::set(&mut rest.heap, array, i, x).map_err(fault)?;
    win.hit(*dst, written);
    Ok(true)
}

/// Have two elements of `of` change places, and put that in `dst`, when it is an array that nothing else
/// holds. It is what `gives` hands over.
// The one call here is the last thing that it does, as in [`push_near`].
#[inline(never)]
fn swap_near(
    win: Window<'_>,
    heap: &mut Heap,
    dst: Hit<Reg>,
    of: Value,
    at: (Value, Value),
    gives: Arg<Reg>,
) -> Tried {
    let (i, j) = (place(at.0), place(at.1));
    match flat::swap_alone(heap, of, i, j) {
        Tried::Other => swap_in_tree(win, heap, dst, of, at, gives),
        tried @ (Tried::Done | Tried::Past) => swapped(win, tried, (dst, of), at, gives),
    }
}

/// [`swap_near`] of a tree.
#[inline(never)]
fn swap_in_tree(
    win: Window<'_>,
    heap: &mut Heap,
    dst: Hit<Reg>,
    of: Value,
    at: (Value, Value),
    gives: Arg<Reg>,
) -> Tried {
    let (i, j) = (place(at.0), place(at.1));
    let tried = array::swap_alone(heap, of, i, j);
    swapped(win, tried, (dst, of), at, gives)
}

/// Which element an index says. What is no small Int is past the end of every array.
#[inline(always)]
fn place(index: Value) -> usize {
    to_usize(index.past_zero())
}

/// The end of a swap that was tried.
#[inline(always)]
fn swapped(
    mut win: Window<'_>,
    tried: Tried,
    (dst, of): (Hit<Reg>, Value),
    (i, j): (Value, Value),
    gives: Arg<Reg>,
) -> Tried {
    match tried {
        Tried::Done => {
            win.handed(gives);
            win.hit(dst, of);
            Tried::Done
        }
        // A big Int ends here, and what is no Int stops the run.
        Tried::Past if i.small_int().is_none() || j.small_int().is_none() => Tried::Other,
        Tried::Past | Tried::Other => tried,
    }
}

/// What the `ArraySwap` that `swap` is does to a short array that something else holds too, as
/// [`set_held`] does a write.
#[inline(never)]
fn swap_held(mut win: Window<'_>, heap: &mut Heap, swap: &Ins<Reg>) -> Tried {
    let Ins::ArraySwap {
        ref dst,
        src,
        ref first,
        ref second,
        ..
    } = *swap
    else {
        return Tried::Other;
    };
    let (Some(to), Some(cell)) = (dst.hit(), win.get(src.reg).as_cell()) else {
        return Tried::Other;
    };
    let at = (win.look_int(first), win.look_int(second));
    let (i, j) = (place(at.0), place(at.1));
    let new = match flat::swap_twin(heap, cell, i, j) {
        flat::Twin::Made(new) => Some(new),
        flat::Twin::Cells => flat::swap_cells(heap, cell, i, j),
        flat::Twin::Not => None,
    };
    let Some(new) = new else {
        return flat::past(heap, cell, at.into());
    };
    if src.moved {
        heap.count_one_less(cell);
        win.handed(src);
    }
    win.hit(*to, Value::cell(new));
    Tried::Done
}

/// What the `ArraySwap` that `swap` is does, where [`swap_near`] was not asked or did not do it.
/// Whether the array has both elements. Where it has not, this has read the registers and changed
/// nothing.
#[inline(never)]
fn array_swap(mut win: Window<'_>, rest: &mut Rest<'_, '_>, swap: &Ins<Reg>) -> Result<bool, Stop> {
    let Ins::ArraySwap {
        ref dst,
        src,
        ref first,
        ref second,
        ..
    } = *swap
    else {
        return Err(Stop::broken(Broken::NoPlace));
    };
    let of = win.get(src.reg);
    let s = rest.seq(of)?;
    let len = s.len(&rest.heap);
    let (i, j) = (win.look_int(first), win.look_int(second));
    let (i, j) = (rest.position_in(i)?, rest.position_in(j)?);
    let has = |i: Option<usize>| i.filter(|i| (*i as u64) < len);
    let both = has(i).zip(has(j));
    win.end_rare(&mut rest.heap, &[first, second], both.is_some())?;
    let Some((i, j)) = both else {
        return Ok(false);
    };
    let Some(to) = dst.hit() else {
        // An array that ends here gives up the first of the two before its others, and a handle among
        // them is closed in that order.
        let ends = match s {
            Seq::Flat(flat) => src.moved && rest.heap.unique(flat.cell())?,
            Seq::Tree(cell) => src.moved && rest.heap.unique(cell)?,
            Seq::Empty | Seq::Range { .. } => false,
        };
        if ends {
            let array = to_change(&mut win, rest, src, s)?;
            let left = array::half_swapped(&mut rest.heap, array, i, j).map_err(fault)?;
            rest.release(left)?;
        } else {
            let_go(&mut win, rest, src)?;
        }
        return Ok(true);
    };
    let array = to_change(&mut win, rest, src, s)?;
    let written = array::swapped(&mut rest.heap, array, i, j).map_err(fault)?;
    win.hit(*to, written);
    Ok(true)
}

/// The map in `map` with the key in `key` bound to the value in `value`. When the map is
/// taken and nothing else holds it, it is changed in place.
#[inline(never)]
fn map_set(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    map: Arg<Reg>,
    key: Arg<Reg>,
    value: Arg<Reg>,
) -> Result<(), Stop> {
    let m = rest.map(win.get(map.reg))?;
    let (k, v) = entry(&mut win, rest, key, value)?;
    let held = match map.moved.then(|| win.given(Taken(map.reg))) {
        Some(given) => match map::sole(&rest.heap, &given) {
            Some(sole) => {
                let next = sole.set(&mut rest.heap, k, v).map_err(fault)?;
                win.handed(map);
                win.put(*dst, Value::cell(next));
                return Ok(());
            }
            None => Some(given),
        },
        None => None,
    };
    let next = map::set(&mut rest.heap, m, k, v).map_err(fault)?;
    if let Some(given) = held {
        win.drop_given(&mut rest.heap, given)?;
    }
    win.put(*dst, Value::cell(next));
    Ok(())
}

/// [`map_set`], where that is seldom.
#[inline(never)]
fn map_set_apart(win: Window<'_>, rest: &mut Rest<'_, '_>, set: &Ins<Reg>) -> Result<(), Stop> {
    let Ins::MapSet {
        ref dst,
        map,
        key,
        value,
    } = *set
    else {
        return Err(Stop::broken(Broken::NoPlace));
    };
    map_set(win, rest, dst, map, key, value)
}

/// The key and the value that a set puts in a map, with a reference of each.
#[inline(always)]
fn entry(
    win: &mut Window<'_>,
    rest: &mut Rest<'_, '_>,
    key: Arg<Reg>,
    value: Arg<Reg>,
) -> Result<(Value, Value), Stop> {
    let k = win.pass(&mut rest.heap, key)?;
    match win.pass(&mut rest.heap, value) {
        Ok(v) => Ok((k, v)),
        Err(dead) => Err(rest.give_back([k], dead.into())),
    }
}

/// What [`map_get_near`] came to.
enum Got {
    Done,
    /// It is done, but that the register it went to held this, which is to be given up.
    Frees(Cell),
    /// The map has no such key.
    Missing,
    /// Nothing has changed, and it is for [`map_get`] to do.
    Other,
}

/// What [`map_set_near`] came to.
enum Set {
    Done,
    /// It is done, but that the map held this for the key, which is to be given up.
    Frees(Cell),
    /// Nothing has changed, and it is for [`map_set`] to do.
    Other,
    /// The heap has no room, or a cell is not there.
    Refused(Fault),
}

/// [`Ins::MapGet`] of a key that is a small Int, which makes no calls.
#[inline(never)]
fn map_get_near(mut win: Window<'_>, heap: &mut Heap, get: &Ins<Reg>) -> Got {
    let Ins::MapGet {
        ref dst,
        map,
        ref key,
        ..
    } = *get
    else {
        return Got::Other;
    };
    let v = match map::get_near(heap, win.look(map), win.look_int(key)) {
        map::Near::Found(v) => v,
        map::Near::Missing => return Got::Missing,
        map::Near::Other => return Got::Other,
    };
    let Some(to) = dst.hit() else {
        return Got::Done;
    };
    if v.as_cell().is_some_and(|cell| !heap.count_up(cell)) {
        return Got::Other;
    }
    let old = win.get(to.reg);
    win.set(to.reg, v);
    match old.as_cell().filter(|_| to.over) {
        Some(old) => Got::Frees(old),
        None => Got::Done,
    }
}

/// [`Ins::MapSet`] of a key that is a small Int in a map that nothing else holds any of the way to it.
/// It makes no calls, but for one that is the last thing it does.
#[inline(never)]
fn map_set_near(mut win: Window<'_>, heap: &mut Heap, set: &Ins<Reg>) -> Set {
    let Ins::MapSet {
        dst,
        map,
        key,
        value,
    } = *set
    else {
        return Set::Other;
    };
    if !map.moved {
        return Set::Other;
    }
    let given = win.given(Taken(map.reg));
    let own = match map::reach(heap, &given, win.get(key.reg)) {
        Some(map::Reached::Own(own)) => own,
        Some(map::Reached::Free(free)) => return map_fill(win, heap, set, free),
        Some(map::Reached::Crowded(crowded)) => return map_grow(win, heap, set, crowded),
        None => return Set::Other,
    };
    let v = win.get(value.reg);
    if !shares(heap, value, v) {
        return Set::Other;
    }
    let Some(slot) = own.value(heap) else {
        return Set::Refused(Fault::DeadCell);
    };
    let old = Value::from_bits(std::mem::replace(slot, v.bits()));
    win.handed(value);
    win.handed(map);
    win.put(dst, given.value());
    match old.as_cell() {
        Some(old) => Set::Frees(old),
        None => Set::Done,
    }
}

/// Add the reference that handing on `v` needs, which is in `value`, unless the register's own goes.
/// `false` is that it has no count, and nothing has changed.
#[inline(always)]
fn shares(heap: &mut Heap, value: Arg<Reg>, v: Value) -> bool {
    match v.as_cell() {
        Some(cell) if !value.moved => heap.count_up(cell),
        Some(_) | None => true,
    }
}

/// The rest of [`map_set_near`], where the map has no such key.
#[inline(never)]
fn map_fill(mut win: Window<'_>, heap: &mut Heap, set: &Ins<Reg>, slot: map::Free) -> Set {
    let Ins::MapSet {
        dst,
        map,
        key,
        value,
    } = *set
    else {
        return Set::Other;
    };
    let (k, v) = (win.get(key.reg), win.get(value.reg));
    if !shares(heap, value, v) {
        return Set::Other;
    }
    win.handed(value);
    let next = slot.fill(heap, k, v);
    win.handed(map);
    win.put(dst, Value::cell(next));
    Set::Done
}

/// The same, where there is no room for it yet.
#[inline(never)]
fn map_grow(mut win: Window<'_>, heap: &mut Heap, set: &Ins<Reg>, slot: map::Crowded) -> Set {
    let Ins::MapSet {
        dst,
        map,
        key,
        value,
    } = *set
    else {
        return Set::Other;
    };
    let (k, v) = (win.get(key.reg), win.get(value.reg));
    if !shares(heap, value, v) {
        return Set::Other;
    }
    win.handed(value);
    match slot.fill(heap, k, v) {
        Ok(next) => {
            win.handed(map);
            win.put(dst, Value::cell(next));
            Set::Done
        }
        Err(why) => Set::Refused(why),
    }
}

/// [`Ins::MapGet`] of any key. Whether the map has it.
#[inline(never)]
fn map_get(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    get: &Ins<Reg>,
) -> Result<bool, BadProgram> {
    let Ins::MapGet {
        ref dst,
        map,
        ref key,
        ..
    } = *get
    else {
        return Err(Broken::NoPlace.into());
    };
    let m = rest.map(win.look(map))?;
    let k = win.look_int(key);
    if key.ends.is_some() && k.as_cell().is_some() {
        return Ok(get_ending(win, rest, dst, m, key)?);
    }
    let Some(v) = map::get(&rest.heap, m, k) else {
        return Ok(false);
    };
    if let Some(to) = dst.hit() {
        let v = rest.share(v)?;
        win.hit_any(&mut rest.heap, to, v)?;
    }
    Ok(true)
}

/// Put what the map `m` has for `key`, a big Int that ends on some way on from here, in the
/// register of `dst`. Whether it has anything.
#[cold]
#[inline(never)]
fn get_ending(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &MaybeAnyHit<Reg>,
    m: Cell,
    key: &IntSrc<Reg>,
) -> Result<bool, DeadCell> {
    let found = map::get(&rest.heap, m, win.look_int(key));
    let hit = match (found, dst.hit()) {
        (Some(v), Some(to)) => Some((to, rest.share(v)?)),
        (Some(_), None) | (None, _) => None,
    };
    // Its register may be the one that is written.
    win.end_ints(&mut rest.heap, &[key], found.is_some())?;
    if let Some((to, v)) = hit {
        win.hit_any(&mut rest.heap, to, v)?;
    }
    Ok(found.is_some())
}

/// The map in `map` without the key in `key`, as [`map_set`] is with one.
#[inline(never)]
fn map_delete(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    map: Arg<Reg>,
    key: &IntSrc<Reg>,
) -> Result<(), Stop> {
    let k = win.look_int(key);
    let held = match map.moved.then(|| win.given(Taken(map.reg))) {
        Some(given) => match map::sole(&rest.heap, &given) {
            Some(sole) => {
                let next = sole.delete(&mut rest.heap, k).map_err(fault)?;
                win.end_ints(&mut rest.heap, &[key], true)?;
                win.handed(map);
                win.put(*dst, Value::cell(next));
                return Ok(());
            }
            None => Some(given),
        },
        None => None,
    };
    let m = rest.map(win.get(map.reg))?;
    let next = match (map::delete(&mut rest.heap, m, k).map_err(fault)?, held) {
        (Some(next), held) => {
            if let Some(given) = held {
                win.drop_given(&mut rest.heap, given)?;
            }
            next
        }
        (None, Some(_)) => m,
        (None, None) => {
            rest.heap.share(m)?;
            m
        }
    };
    win.end_ints(&mut rest.heap, &[key], true)?;
    win.handed(map);
    win.put(*dst, Value::cell(next));
    Ok(())
}

// What an operator instruction does when it cannot answer in place. Each
// of these is out of line and cold, and writes its answer itself, so that
// the instruction's fast path is a test and a store that nothing else
// joins.

/// `x op y` into `dst`, for an Int instruction with an operand that is no small Int or an answer
/// that is none.
#[cold]
#[inline(never)]
fn int_slow(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    op: Arith,
    (x, y): (Value, Value),
    ints: Ints<'_>,
) -> Result<(), Stop> {
    let v = int::op(&mut rest.heap, op, x, y)?;
    Ok(answer(win, rest, dst, ints, v)?)
}

/// `-x` into `dst`, for an `x` that is no small Int or is the lowest one.
#[cold]
#[inline(never)]
fn int_neg_slow(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    a: &IntSrc<Reg>,
    x: Value,
) -> Result<(), Stop> {
    let v = int::neg(&mut rest.heap, x)?;
    Ok(answer(win, rest, dst, (a, None), v)?)
}

/// Whether `x op y`, for an Int instruction with an operand that is no small Int.
#[cold]
#[inline(never)]
fn int_compare_slow(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    op: Compare,
    (x, y): (Value, Value),
    ints: Ints<'_>,
) -> Result<bool, BadProgram> {
    let holds = int::compare(&rest.heap, op, x, y)?;
    end_ints(&mut win, rest, ints, holds)?;
    Ok(holds)
}

/// Whether what is in `src`, which is no small Int, is `n`.
#[cold]
#[inline(never)]
fn is_big_int(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    src: &IntSrc<Reg>,
    n: IntCase,
) -> Result<bool, DeadCell> {
    let holds = rest.is_big_int(win.look_int(src), n.get());
    win.end_ints(&mut rest.heap, &[src], holds)?;
    Ok(holds)
}

/// The Ints that an instruction looks at.
type Ints<'i> = (&'i IntSrc<Reg>, Option<&'i IntSrc<Reg>>);

/// [`Window::end_ints`] of `ints`.
#[inline(always)]
fn end_ints(
    win: &mut Window<'_>,
    rest: &mut Rest<'_, '_>,
    (a, b): Ints<'_>,
    next: bool,
) -> Result<(), DeadCell> {
    win.end_ints(&mut rest.heap, &[a], next)?;
    b.map_or(Ok(()), |b| win.end_ints(&mut rest.heap, &[b], next))
}

/// Put `v` in `dst`, once those of `ints` that end there are given up.
#[inline(always)]
fn answer(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    ints: Ints<'_>,
    v: Value,
) -> Result<(), DeadCell> {
    end_ints(&mut win, rest, ints, true)?;
    win.put(*dst, v);
    Ok(())
}

/// An operand of a Float instruction. What is out of line reads a register again, so that the loop
/// has what is there only in a machine register for Floats.
#[derive(Clone, Copy)]
enum FloatIn {
    Reg(Src<Reg>),
    K(f64),
}

impl From<Src<Reg>> for FloatIn {
    #[inline(always)]
    fn from(r: Src<Reg>) -> FloatIn {
        FloatIn::Reg(r)
    }
}

impl From<Float> for FloatIn {
    #[inline(always)]
    fn from(k: Float) -> FloatIn {
        FloatIn::K(k.get())
    }
}

impl FloatIn {
    fn read(self, win: &Window<'_>) -> Result<f64, BadProgram> {
        match self {
            FloatIn::Reg(r) => float::read(win.look(r)),
            FloatIn::K(k) => Ok(k),
        }
    }
}

/// `x op y` into `dst`, for a Float instruction whose plain answer is no
/// Float: an operand is none, or the answer is none or too large.
#[cold]
#[inline(never)]
fn float_slow(
    mut win: Window<'_>,
    dst: &Dst<Reg>,
    op: Arith,
    x: FloatIn,
    y: FloatIn,
) -> Result<(), BadProgram> {
    let v = float::op(op, x.read(&win)?, y.read(&win)?);
    win.put(*dst, v);
    Ok(())
}

/// `-x` into `dst`. Minus a Float is always one, so `x` is not.
#[cold]
#[inline(never)]
fn float_neg_slow(mut win: Window<'_>, dst: &Dst<Reg>, x: Src<Reg>) -> Result<(), BadProgram> {
    let v = Value::float(-float::read(win.look(x))?);
    win.put(*dst, v);
    Ok(())
}

/// Whether `x op y` holds, for a comparison with an operand that is no Float.
#[cold]
#[inline(never)]
fn float_compare_slow(
    win: Window<'_>,
    op: Order,
    x: FloatIn,
    y: FloatIn,
) -> Result<bool, BadProgram> {
    Ok(float::compare(op, x.read(&win)?, y.read(&win)?))
}

/// The Float nearest `x`, which is no small Int, into `dst`.
#[cold]
#[inline(never)]
fn float_from_int_slow(
    win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    dst: &Dst<Reg>,
    a: &IntSrc<Reg>,
    x: Value,
) -> Result<(), BadProgram> {
    let v = int::to_float(&rest.heap, x)?;
    Ok(answer(win, rest, dst, (a, None), v)?)
}

/// The stop for a run that went past the code's end at `pc`.
#[cold]
#[inline(never)]
fn ran_past_end(code: &Code, pc: usize) -> BadProgram {
    code.past_end(pc).into()
}

/// The stop for a `!` on `v`, which is no `Bool`.
#[cold]
#[inline(never)]
fn no_bool(v: Value) -> BadProgram {
    Broken::NotOnNonBool(v.view()).into()
}

/// The stop for a branch on `v`, which is no `Bool`.
#[cold]
#[inline(never)]
fn no_branch(v: Value) -> Stop {
    Stop::missing(Missing::Branch(v.view()))
}

/// The stop for a switch that has nowhere to go for its value.
#[cold]
#[inline(never)]
fn no_case() -> BadProgram {
    Broken::NoArm.into()
}

/// What `read` does, which reads a field, for a cell too long for the arena and for a field
/// that is a cell and is not counted. Any other that comes here has no such field.
// The loop would have to load what is in the instruction in front of every read, to hand it over.
#[inline(never)]
fn far_field(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    read: &Ins<Reg>,
) -> Result<(), BadProgram> {
    if let Ins::FieldLent { ref dst, src, at } = *read {
        let v = field_of(&rest.heap, win.look(src), at)?;
        win.put(*dst, v);
        return Ok(());
    }
    if let Ins::Field { ref dst, src, at } = *read {
        let v = field_of(&rest.heap, win.look(src), at)?;
        let v = rest.share(v)?;
        win.put(*dst, v);
        return Ok(());
    }
    let Ins::FieldOver { ref dst, src, at } = *read else {
        return Err(Broken::NoPlace.into());
    };
    let v = field_of(&rest.heap, win.look(src), at)?;
    let v = rest.share(v)?;
    Ok(win.put_over(&mut rest.heap, dst.0, v)?)
}

/// Field `at` of `of`, which gets no reference.
fn field_of(heap: &Heap, of: Value, at: FieldAt) -> Result<Value, BadProgram> {
    let field = of.as_cell();
    let field = field.and_then(|c| heap.field(c, usize::from(at.index())));
    let index = at.index();
    field.ok_or_else(|| BadProgram::from(Broken::NoField { index }))
}

/// [`far_field`], of a capture of the closure the frame runs as, for `read`, the
/// instruction before `pc`.
#[inline(never)]
fn far_capture(
    mut win: Window<'_>,
    rest: &mut Rest<'_, '_>,
    read: &Ins<Reg>,
    pc: usize,
) -> Result<(), BadProgram> {
    let Ins::GetCapture { ref dst, at } = *read else {
        return Err(Broken::NoPlace.into());
    };
    let index = at.index();
    let cell = win.closure().as_cell();
    let capture = cell.and_then(|c| rest.heap.capture(c, index));
    let v = capture.ok_or_else(|| no_capture(rest.code, pc, index))?;
    let v = rest.share(v)?;
    win.put(*dst, v);
    Ok(())
}

/// The stop for a read of capture `index`, by the instruction before `pc`.
#[cold]
#[inline(never)]
fn no_capture(code: &Code, pc: usize, index: u32) -> BadProgram {
    let func = code.name_before(pc);
    Broken::NoCapture { func, index }.into()
}

/// Check the heap against every reference the run holds in front of the instruction that `after`
/// is behind: in the registers that the loader says hold one, in the globals and in `os.env`'s map.
/// What it says is lent to a frame has to be held by something. In the running frame, those that it
/// says are stale are made something that nothing can read.
#[cold]
#[inline(never)]
fn check_running(stack: &mut [Value], rest: &Rest<'_, '_>, after: At) -> Result<(), Stop> {
    // The loop would keep the place in a register of its own if it took the one off.
    let (mut pc, mut base) = (after.pc.wrapping_sub(1), after.base);
    // A tail call puts arguments past the end of the frame that it takes over.
    let mut own = Room::WHOLE;
    let (mut roots, mut lent) = (Vec::new(), Vec::new());
    let map_at = |pc: usize| {
        let map = rest.code.map_at(pc);
        map.ok_or_else(|| Stop::broken(Broken::NoMap { at: pc }))
    };
    let map = map_at(pc)?;
    let mut win = window(stack, base).ok_or_else(lost_window)?;
    win.poison(&map.held.with(&map.plain).with(&map.lent));
    for slot in map.slots.stale() {
        // A frame that has not moved anything to a slot yet may end past the end of the stack.
        if frame::set_slot(stack, base, slot, Value::POISON).is_none() {
            break;
        }
    }
    loop {
        let start = base as usize;
        let frame = stack.get(start..start.saturating_add(own.len()));
        let frame = frame.ok_or_else(lost_window)?;
        let map = map_at(pc)?;
        for (v, r) in frame.iter().zip(0..=u8::MAX) {
            if map.held.has(Reg(r)) {
                roots.push(*v);
            } else if map.lent.has(Reg(r)) {
                lent.push(*v);
            } else if map.plain.has(Reg(r)) && v.as_cell().is_some() {
                return Err(Stop::broken(Broken::HeldApart(v.view())));
            }
        }
        for (slot, has) in map.slots.full() {
            let v = frame::slot(stack, base, slot).ok_or_else(lost_window)?;
            match has {
                Makes::Int | Makes::Any => roots.push(v),
                Makes::Lent => lent.push(v),
                Makes::NoCell if v.as_cell().is_some() => {
                    return Err(Stop::broken(Broken::HeldApart(v.view())));
                }
                Makes::NoCell => {}
            }
        }
        if base == 0 {
            break;
        }
        let caller = frame::caller(stack, base).ok_or_else(lost_window)?;
        (pc, base, own) = (caller.pc, caller.base, caller.own);
    }
    let roots = roots.into_iter().chain(held_outside(rest));
    Ok(rest.heap.audit_lent(roots, lent.into_iter())?)
}

/// Check the heap against every reference that a run which has ended holds: in the globals, in
/// `os.env`'s map and in `last`, its result. No register holds one.
fn check_ended(rest: &Rest<'_, '_>, last: Value) -> Result<(), Stop> {
    let roots = std::iter::once(last).chain(held_outside(rest));
    Ok(rest.heap.audit(roots)?)
}

/// What the run holds in no register.
fn held_outside<'r>(rest: &'r Rest<'_, '_>) -> impl Iterator<Item = Value> + 'r {
    let globals = rest.globals.iter().copied();
    globals.chain(rest.env.map(Value::cell))
}

/// Check that `v` is what `may` says.
#[cold]
#[inline(never)]
fn check_made(heap: &Heap, v: Value, may: Makes) -> Result<(), BadProgram> {
    let cell = v.as_cell();
    let fits = match may {
        Makes::NoCell => cell.is_none(),
        Makes::Int => cell.is_none_or(|c| heap.is(c, Kind::BigInt)),
        Makes::Lent | Makes::Any => true,
    };
    if fits {
        Ok(())
    } else {
        Err(Broken::UnexpectedCell(v.view()).into())
    }
}

/// Where a global is, when it has a place.
fn global(slot: GlobalSlot) -> Option<usize> {
    usize::try_from(slot.0).ok()
}

#[cfg(test)]
mod tests;
