//! The stack of registers, and the frame on it that is running.
//!
//! Every frame's registers are on one stack. A frame starts behind what its
//! caller still needs (`code::kept`), and while it runs the interpreter holds the 256 registers
//! from its start as one array ([`Window`]). A register is named by a byte, so
//! every register an instruction can name is in the window, and the types say
//! so: reaching one tests nothing.
//!
//! | register | holds                                                       |
//! |----------|-------------------------------------------------------------|
//! | 0        | where the frame returns to ([`Link`])                       |
//! | 1        | the closure it runs as, when it reads that or its captures  |
//! | 2 and up | its parameters in order, then everything else               |
//!
//! A function that holds more values than a window has registers for has a frame that goes on
//! past its window. What is there are its slots ([`Slot`]), and no instruction names one but
//! those that move a value between a slot and a register. A slot holds a reference as a register
//! does, and the loader's check is of both.
//!
//! Each register that holds a value holds one reference to it, until the instruction that takes
//! the reference, gives it up, or says that it ends where the register is written over or the
//! frame is left. Every instruction's fields say which of these it does, and the loader checks
//! that they balance before a program runs (`code::verify`). Nothing else is looked at: a write
//! stores and asks nothing of what was there, and a frame that ends leaves its registers as they
//! are. So a register that nothing holds has a stale word, which may look like a cell. What a
//! frame starts with, but for its link, its closure and its parameters, is stale too.
//!
//! A debug build puts [`Value::POISON`] in a register that a cell is taken from, and an audited
//! run in every register that its map says is stale. So what takes a reference to one, gives one
//! up or reads a part of it stops, and a test or a comparison of one goes the wrong way.

use crate::code::{
    AnyDst, AnyHit, Arg, Back, CallArg, Dead, Dst, Gone, Hit, IntSrc, Leaves, Reg, RegSet, Room,
    Slot, Src, Taken, Uncounted,
};
use crate::heap::{DeadCell, Heap};
use crate::value::Value;
use crate::word::{high_u32, low_u32};

/// How many registers an instruction can name.
pub(crate) const WINDOW: usize = 256;

/// The register that holds a frame's [`Link`].
pub(crate) const LINK: Reg = Reg(0);

/// The register that holds the closure a frame runs as.
pub(crate) const CLOSURE: Reg = Reg(1);

/// The register of a frame's first parameter.
pub(crate) const FIRST: Reg = Reg(2);

/// The most values the registers of a frame hold at once.
pub(crate) const MAX_VALUES: usize = WINDOW - FIRST.0 as usize;

/// The most slots a frame has, with its window as many as a [`Link`] has room for.
pub(crate) const MAX_SLOTS: usize = u16::MAX as usize - WINDOW;

/// How many registers and slots the frame of a function with `slots` has, or `None` for more
/// than a frame has.
pub(crate) fn with_slots(slots: usize) -> Option<Room> {
    let all = slots.checked_add(WINDOW)?;
    u16::try_from(all).ok().map(Room)
}

/// How many slots a frame of `own` has.
pub(crate) fn slots(own: Room) -> usize {
    own.len().saturating_sub(WINDOW)
}

/// Where `slot` of the frame at `base` is on the stack.
fn slot_at(base: u32, Slot(slot): Slot) -> usize {
    let window = base as usize;
    window
        .saturating_add(WINDOW)
        .saturating_add(usize::from(slot))
}

/// What `slot` of the frame at `base` holds, when the stack reaches that far.
pub(crate) fn slot(stack: &[Value], base: u32, slot: Slot) -> Option<Value> {
    stack.get(slot_at(base, slot)).copied()
}

/// Put `v` in `slot` of the frame at `base`. `None` when the stack does not reach that far.
pub(crate) fn set_slot(stack: &mut [Value], base: u32, slot: Slot, v: Value) -> Option<()> {
    *stack.get_mut(slot_at(base, slot))? = v;
    Some(())
}

/// Move the value in `src` of the frame at `base` to slot `to`.
pub(crate) fn spill(stack: &mut [Value], base: u32, to: Slot, src: Taken<Reg>) -> Option<()> {
    let v = window(stack, base)?.take(src);
    set_slot(stack, base, to, v)
}

/// Give register `dst` of the frame at `base` what slot `from` holds.
pub(crate) fn unspill(
    stack: &mut [Value],
    base: u32,
    dst: Dst<Reg>,
    from: Slot,
    leaves: Leaves,
) -> Option<()> {
    let v = slot(stack, base, from)?;
    if POISONS && leaves == Leaves::Nothing && v.as_cell().is_some() {
        set_slot(stack, base, from, Value::POISON)?;
    }
    window(stack, base)?.put(dst, v);
    Some(())
}

/// Take what `src` of the frame at `base` holds, for a frame below it. `None` when the stack does
/// not reach that far.
#[inline(always)]
pub(crate) fn take_from(stack: &mut [Value], base: u32, src: Taken<Reg>) -> Option<Value> {
    let at = (base as usize).checked_add(usize::from(src.0.0))?;
    let held = stack.get_mut(at)?;
    let v = *held;
    if POISONS && v.as_cell().is_some() {
        *held = Value::POISON;
    }
    Some(v)
}

/// Put `v` in `dst` of the frame at `base`, as [`Window::put`] does. `None` when the stack does
/// not reach that far.
#[inline(always)]
pub(crate) fn put_in(stack: &mut [Value], base: u32, dst: Dst<Reg>, v: Value) -> Option<()> {
    let at = (base as usize).checked_add(usize::from(dst.0.0))?;
    *stack.get_mut(at)? = v;
    Some(())
}

/// Where the result of a frame that nothing called goes.
pub(crate) const RESULT: Reg = FIRST;

/// Where a frame returns to, in one word: the instruction it goes on at, and the [`Back`] of the
/// call, which is the caller's register for the result and how far below it its caller starts.
///
/// The word is a Float to anything that asks what it holds, because no program has more places
/// than [`Link::PLACES`].
#[derive(Clone, Copy)]
pub(crate) struct Link(u64);

impl Link {
    const PC: u32 = 32;

    /// How many instructions a link can name the place of.
    pub(crate) const PLACES: u32 = 0x7FF0_0000;

    /// The link of a frame that returns to instruction `pc`.
    #[inline(always)]
    pub(crate) fn new(pc: usize, back: Back) -> Link {
        Link((pc as u64) << Link::PC | u64::from(back.bits()))
    }

    /// The instruction the frame returns to.
    #[inline(always)]
    pub(crate) fn pc(self) -> usize {
        high_u32(self.0) as usize
    }

    #[inline(always)]
    fn back(self) -> Back {
        Back::from_bits(low_u32(self.0))
    }

    /// How far below the frame its caller starts, which is 0 for a frame
    /// nothing called.
    #[inline(always)]
    pub(crate) fn below(self) -> u32 {
        self.back().below()
    }

    /// The caller's register for the result.
    #[inline(always)]
    pub(crate) fn dst(self) -> Dst<Reg> {
        self.back().dst()
    }
}

/// The registers of the running frame, and those after them up to as many as
/// an instruction can name.
pub(crate) struct Window<'s>(&'s mut [Value; WINDOW]);

/// The window at `base`, when the stack reaches that far.
#[inline(always)]
pub(crate) fn window(stack: &mut [Value], base: u32) -> Option<Window<'_>> {
    let start = base as usize;
    let end = start.wrapping_add(WINDOW);
    stack.get_mut(start..end)?.first_chunk_mut().map(Window)
}

/// A frame that is paused at a call.
pub(crate) struct Caller {
    /// The call.
    pub(crate) pc: usize,
    pub(crate) base: u32,
    /// How many registers it has.
    pub(crate) own: Room,
}

/// The frame that called the one at `base`. It is `None` for the frame that nothing called, and
/// where the link leads to no frame.
pub(crate) fn caller(stack: &[Value], base: u32) -> Option<Caller> {
    let link = Link(stack.get(base as usize)?.bits());
    let base = base.checked_sub(link.below()).filter(|b| *b < base)?;
    Some(Caller {
        pc: link.pc().checked_sub(1)?,
        base,
        own: link.back().own(),
    })
}

/// How many frames there are, the one at `base` the last. It is `None` when a
/// link on the way leads to no frame. Nothing called the frame at the bottom,
/// and only that one.
pub(crate) fn depth(stack: &[Value], mut base: u32) -> Option<usize> {
    let mut frames = 1usize;
    while base > 0 {
        let below = Link(stack.get(base as usize)?.bits()).below();
        base = base.checked_sub(below).filter(|caller| *caller < base)?;
        frames = frames.saturating_add(1);
    }
    let bottom = Link(stack.first()?.bits());
    (bottom.below() == 0).then_some(frames)
}

/// What a register that the running instruction takes holds. The register has the word until it
/// is written, so a run that stops before has lost nothing.
///
/// Only [`Window::given`] makes one, from an operand that the loader says is taken. So
/// whoever has one knows that the register's reference is the instruction's, and that
/// nothing reads the register again.
pub(crate) struct Given {
    v: Value,
    from: Taken<Reg>,
}

impl Given {
    #[inline(always)]
    pub(crate) fn value(&self) -> Value {
        self.v
    }
}

impl Window<'_> {
    /// The same window, for something to use and give back.
    #[inline(always)]
    pub(crate) fn lend(&mut self) -> Window<'_> {
        Window(self.0)
    }

    pub(crate) fn regs(&self) -> &[Value; WINDOW] {
        self.0
    }

    // How a handler reaches a register. Each takes the operand as its
    // instruction declares it, so what a handler does to a register is what
    // `Ins::operands` says.

    #[inline(always)]
    pub(crate) fn look(&self, r: Src<Reg>) -> Value {
        self.get(r.0)
    }

    #[inline(always)]
    pub(crate) fn look_int(&self, r: &IntSrc<Reg>) -> Value {
        self.get(r.reg)
    }

    /// The value in `r`, whose reference passes to the caller.
    #[inline(always)]
    pub(crate) fn take(&mut self, r: Taken<Reg>) -> Value {
        self.moved(r.0)
    }

    /// The value an argument passes, with the register's reference when the
    /// argument takes it and with one more otherwise.
    #[inline(always)]
    pub(crate) fn pass(&mut self, heap: &mut Heap, a: Arg<Reg>) -> Result<Value, DeadCell> {
        if a.moved {
            Ok(self.moved(a.reg))
        } else {
            heap.own(self.get(a.reg))
        }
    }

    /// What a call passes for `a`.
    #[inline(always)]
    pub(crate) fn pass_to(&mut self, heap: &mut Heap, a: CallArg<Reg>) -> Result<Value, DeadCell> {
        match a.uncounted() {
            Some(a) => Ok(self.pass_uncounted(a)),
            None => heap.own(self.get(a.reg)),
        }
    }

    /// [`Self::pass_to`], where no count changes. The register that is lent from is as it was, and
    /// so is one that is taken from but in a debug build.
    #[inline(always)]
    pub(crate) fn pass_uncounted(&mut self, a: Uncounted<Reg>) -> Value {
        let v = self.get(a.reg);
        if POISONS && !a.lent {
            self.taken(Taken(a.reg));
        }
        v
    }

    // What handing `a` on does, for a handler that has something to ask for in
    // between: the reference first, and the value after.

    /// Add the reference that handing `a` on needs, unless the register's own
    /// goes.
    #[inline(always)]
    pub(crate) fn add(&self, heap: &mut Heap, a: Arg<Reg>) -> Result<(), DeadCell> {
        if !a.moved {
            heap.own(self.get(a.reg))?;
        }
        Ok(())
    }

    /// The value `a` hands on, after [`Self::add`].
    #[inline(always)]
    pub(crate) fn hand(&mut self, a: Arg<Reg>) -> Value {
        let v = self.get(a.reg);
        self.handed(a);
        v
    }

    /// Note that the value of `a` has been handed on.
    #[inline(always)]
    pub(crate) fn handed(&mut self, a: Arg<Reg>) {
        if POISONS && a.moved {
            self.taken(Taken(a.reg));
        }
    }

    /// Note that what `r` held has gone to somewhere else, for a handler that looked at it and
    /// took it later. Only a debug build does anything.
    #[inline(always)]
    pub(crate) fn taken(&mut self, r: Taken<Reg>) {
        if POISONS && self.get(r.0).as_cell().is_some() {
            self.set(r.0, Value::POISON);
        }
    }

    /// Give up what [`Self::add`] added, when `a` is not handed on after all.
    pub(crate) fn take_back(&self, heap: &mut Heap, a: Arg<Reg>) -> Result<(), DeadCell> {
        if a.moved {
            return Ok(());
        }
        give_up(heap, self.get(a.reg))
    }

    /// What is in `r`, for an instruction that may yet leave it there.
    #[inline(always)]
    pub(crate) fn given(&self, r: Taken<Reg>) -> Given {
        Given {
            v: self.get(r.0),
            from: r,
        }
    }

    /// Give up what was given.
    #[inline(always)]
    pub(crate) fn drop_given(&mut self, heap: &mut Heap, given: Given) -> Result<(), DeadCell> {
        self.taken(given.from);
        give_up(heap, given.v)
    }

    /// [`Self::put_any`] of what was given.
    #[inline(always)]
    pub(crate) fn put_given(
        &mut self,
        heap: &mut Heap,
        r: &AnyDst<Reg>,
        given: Given,
    ) -> Result<(), DeadCell> {
        self.taken(given.from);
        self.put_any(heap, r, given.v)
    }

    /// Put `v` in `r`, which holds no reference. `v`'s passes to the register.
    #[inline(always)]
    pub(crate) fn put(&mut self, r: Dst<Reg>, v: Value) {
        self.set(r.0, v);
    }

    /// [`Self::put`], for an instruction that did not jump.
    #[inline(always)]
    pub(crate) fn hit(&mut self, r: Hit<Reg>, v: Value) {
        self.set(r.0, v);
    }

    /// Put `v` in `r`, and give up what it held.
    #[inline(always)]
    pub(crate) fn put_over(&mut self, heap: &mut Heap, r: Reg, v: Value) -> Result<(), DeadCell> {
        let old = self.get(r);
        self.set(r, v);
        give_up(heap, old)
    }

    /// Put `v` in `r`, over what ends there when it says so.
    #[inline(always)]
    pub(crate) fn put_any(
        &mut self,
        heap: &mut Heap,
        r: &AnyDst<Reg>,
        v: Value,
    ) -> Result<(), DeadCell> {
        match r.over {
            true => self.put_over(heap, r.reg, v),
            false => {
                self.set(r.reg, v);
                Ok(())
            }
        }
    }

    /// [`Self::put_any`], for an instruction that did not jump.
    #[inline(always)]
    pub(crate) fn hit_any(
        &mut self,
        heap: &mut Heap,
        r: &AnyHit<Reg>,
        v: Value,
    ) -> Result<(), DeadCell> {
        match r.over {
            true => self.put_over(heap, r.reg, v),
            false => {
                self.set(r.reg, v);
                Ok(())
            }
        }
    }

    /// Give up what is in `r`.
    #[inline(always)]
    pub(crate) fn drop(&mut self, heap: &mut Heap, r: Dead<Reg>) -> Result<(), DeadCell> {
        give_up(heap, self.moved(r.0))
    }

    /// Give up what each of `regs` holds, in order.
    #[inline(always)]
    pub(crate) fn drop_each(&mut self, heap: &mut Heap, regs: &[Reg]) -> Result<(), DeadCell> {
        for r in regs {
            self.drop(heap, Dead(*r))?;
        }
        Ok(())
    }

    /// Give up those of `ints` that end where the instruction goes on, which is by a jump unless
    /// it is `next`. There is no cell in their registers then.
    #[inline(always)]
    pub(crate) fn end_ints(
        &mut self,
        heap: &mut Heap,
        ints: &[&IntSrc<Reg>],
        next: bool,
    ) -> Result<(), DeadCell> {
        for int in ints {
            if int.ends.is_some_and(|on| on.goes(next))
                && let Some(cell) = self.get(int.reg).as_cell()
            {
                self.set(int.reg, Value::NIL);
                heap.release(cell)?;
            }
        }
        Ok(())
    }

    /// [`Self::end_ints`], where a big Int is so rare that nothing is to be ready for it.
    #[inline(always)]
    pub(crate) fn end_rare(
        &mut self,
        heap: &mut Heap,
        ints: &[&IntSrc<Reg>],
        next: bool,
    ) -> Result<(), DeadCell> {
        for int in ints {
            if self.get(int.reg).as_cell().is_some() {
                self.end_big(heap, **int, next)?;
            }
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn end_big(&mut self, heap: &mut Heap, int: IntSrc<Reg>, next: bool) -> Result<(), DeadCell> {
        self.end_ints(heap, &[&int], next)
    }

    // A register's number is less than the window's length, so none of these
    // ever finds its register missing, and the compiler leaves the test out.

    #[inline(always)]
    pub(crate) fn get(&self, r: Reg) -> Value {
        self.0.get(usize::from(r.0)).copied().unwrap_or(Value::NIL)
    }

    #[inline(always)]
    pub(crate) fn set(&mut self, r: Reg, v: Value) {
        if let Some(slot) = self.0.get_mut(usize::from(r.0)) {
            *slot = v;
        }
    }

    /// What is in `r`, whose reference is moved out.
    #[inline(always)]
    fn moved(&mut self, r: Reg) -> Value {
        let v = self.get(r);
        self.taken(Taken(r));
        v
    }

    /// Put [`Value::POISON`] in every register but the link and those in `kept`.
    pub(crate) fn poison(&mut self, kept: &RegSet) {
        for (slot, r) in self.0.iter_mut().zip(0..=u8::MAX).skip(1) {
            if !kept.has(Reg(r)) {
                *slot = Value::POISON;
            }
        }
    }

    // What a call and a return do to a whole frame.

    /// Where the frame returns to.
    #[inline(always)]
    pub(crate) fn link(&self) -> Link {
        Link(self.get(LINK).bits())
    }

    /// Start a frame here that returns where `link` says.
    #[inline(always)]
    pub(crate) fn start(&mut self, link: Link) {
        self.set(LINK, Value::from_bits(link.0));
    }

    /// Put `args` in the parameters of a frame that is starting. There may be more of them than it
    /// has parameters, because nothing reads the registers behind those.
    #[inline(always)]
    pub(crate) fn receive<const N: usize>(&mut self, args: &[Value; N]) {
        let params = self.0.get_mut(usize::from(FIRST.0)..);
        if let Some(params) = params.and_then(|params| params.first_chunk_mut()) {
            *params = *args;
        }
    }

    /// [`Self::receive`] of any number of them.
    pub(crate) fn receive_all(&mut self, args: &[Value]) {
        let params = self.0.get_mut(usize::from(FIRST.0)..);
        for (slot, arg) in params.unwrap_or_default().iter_mut().zip(args) {
            *slot = *arg;
        }
    }

    /// The closure the frame runs as, when it keeps one.
    #[inline(always)]
    pub(crate) fn closure(&self) -> Value {
        self.get(CLOSURE)
    }

    /// Run the frame that is starting here as `closure`.
    #[inline(always)]
    pub(crate) fn run_as(&mut self, closure: Value) {
        self.set(CLOSURE, closure);
    }

    /// Give up what the registers in `gone` hold, from the top down.
    #[inline(always)]
    pub(crate) fn leave(&mut self, heap: &mut Heap, gone: Gone) -> Result<(), DeadCell> {
        for r in gone.regs() {
            self.drop(heap, Dead(r))?;
        }
        Ok(())
    }

    /// Give up what each of `gone` holds, in order, and leave `values` in the parameters and
    /// `closure` as what the frame runs as.
    #[inline(always)]
    pub(crate) fn rewrite<const N: usize>(
        &mut self,
        heap: &mut Heap,
        gone: &[Reg],
        values: &[Value; N],
        closure: Value,
    ) -> Result<(), DeadCell> {
        self.drop_each(heap, gone)?;
        self.receive(values);
        self.run_as(closure);
        Ok(())
    }
}

/// Whether a register that a cell is taken from gets [`Value::POISON`].
pub(crate) const POISONS: bool = cfg!(debug_assertions);

/// Give up the reference `v` is.
#[inline(always)]
fn give_up(heap: &mut Heap, v: Value) -> Result<(), DeadCell> {
    match v.as_cell() {
        Some(cell) => heap.release(cell),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests;
