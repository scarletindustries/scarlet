//! The stack of registers, and the frame on it that is running.
//!
//! Every frame's registers are on one stack. A frame starts where its
//! caller's ends, and while it runs the interpreter holds the 256 registers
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
//! Each register that holds a value holds one reference to it, until the instruction that takes
//! the reference, gives it up, or says that it ends where the register is written over or the
//! frame is left. Every instruction's fields say which of these it does, and the loader checks
//! that they balance before a program runs (`code::verify`). A frame that ends leaves no cell
//! behind, so the registers above the running frame's never hold one, and neither does register
//! 1 of a frame that keeps no closure.
//!
//! What is written over, and what a frame leaves, is looked at for a cell all the same, and one
//! that is found is given up. A run that is counted or audited looks at what the instruction says
//! of it too, and counts those of which nothing is said ([`Heap::end`]). Whether it does is in the
//! [`Window`]'s type, so an ordinary run's loop has none of it.

use crate::code::{Arg, Dead, Dst, Gone, Hit, IntSrc, Last, Reg, ResultReg, Room, Src, Taken};
use crate::heap::{Cell, DeadCell, Heap};
use crate::value::Value;
use crate::word::{low_u16, low_u32};

/// How many registers an instruction can name.
pub(crate) const WINDOW: usize = 256;

/// The register that holds a frame's [`Link`].
pub(crate) const LINK: Reg = Reg(0);

/// The register that holds the closure a frame runs as.
pub(crate) const CLOSURE: Reg = Reg(1);

/// The register of a frame's first parameter.
pub(crate) const FIRST: Reg = Reg(2);

/// The most values a frame holds at once.
pub(crate) const MAX_VALUES: usize = WINDOW - FIRST.0 as usize;

/// Where the result of a frame that nothing called goes.
pub(crate) const RESULT: Reg = FIRST;

/// Where a frame returns to, in one word: the instruction it goes on at, how
/// far below it its caller starts, and the caller's register for the result.
///
/// The word is a Float to anything that asks what it holds, so nothing that
/// gives up a frame's registers mistakes it for a cell.
#[derive(Clone, Copy)]
pub(crate) struct Link(u64);

impl Link {
    const BELOW: u32 = 32;
    const DST: u32 = 48;

    /// The link of a frame that returns to instruction `pc` of a frame that
    /// has `own` registers. The loader gives every instruction a number of 32
    /// bits (`code::emit`), so the three have a part of the word each.
    #[inline(always)]
    pub(crate) fn new(pc: usize, own: Room, dst: ResultReg) -> Link {
        let below = u64::from(own.0) << Link::BELOW;
        let dst = u64::from(dst.bits()) << Link::DST;
        Link(pc as u64 | below | dst)
    }

    /// The instruction the frame returns to.
    #[inline(always)]
    pub(crate) fn pc(self) -> usize {
        low_u32(self.0) as usize
    }

    /// How far below the frame its caller starts, which is 0 for a frame
    /// nothing called.
    #[inline(always)]
    pub(crate) fn below(self) -> u32 {
        u32::from(low_u16(self.0 >> Link::BELOW))
    }

    /// The caller's register for the result.
    #[inline(always)]
    pub(crate) fn dst(self) -> Dst<Reg> {
        ResultReg::from_bits(low_u16(self.0 >> Link::DST)).dst()
    }
}

/// The registers of the running frame, and those after them up to as many as
/// an instruction can name. `CHECKS` is whether what is given up without a `Drop` is held to
/// what the instruction says.
pub(crate) struct Window<'s, const CHECKS: bool>(&'s mut [Value; WINDOW]);

/// The window at `base`, when the stack reaches that far.
#[inline(always)]
pub(crate) fn window<const CHECKS: bool>(
    stack: &mut [Value],
    base: u32,
) -> Option<Window<'_, CHECKS>> {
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
        own: Room(low_u16(link.0 >> Link::BELOW)),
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

/// What a register that the running instruction takes holds. It is in there until
/// [`Window::put_given`] or [`Window::drop_given`] has it, so a run that stops before has
/// lost nothing. A map that an edit has moved is in no register until [`Window::put_for`] puts
/// it there, and that is the next thing done.
///
/// Only [`Window::given`] makes one, from an operand that the loader says is taken. So
/// whoever has one knows that the register's reference is the instruction's, and that
/// nothing reads the register again.
pub(crate) struct Given {
    v: Value,
    from: Reg,
}

impl Given {
    #[inline(always)]
    pub(crate) fn value(&self) -> Value {
        self.v
    }

    /// Whether it is in the register `r`.
    #[inline(always)]
    pub(crate) fn is_in(&self, r: &Dst<Reg>) -> bool {
        self.from == r.reg
    }
}

impl<const CHECKS: bool> Window<'_, CHECKS> {
    /// The same window, for something to use and give back.
    #[inline(always)]
    pub(crate) fn lend(&mut self) -> Window<'_, CHECKS> {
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

    /// The value in `r`, moved out. The register is emptied and gives up
    /// nothing, so its one reference passes to the caller.
    #[inline(always)]
    pub(crate) fn take(&mut self, r: Taken<Reg>) -> Value {
        self.empty(r.0)
    }

    /// The value an argument passes, with the register's reference when the
    /// argument takes it and with one more otherwise.
    #[inline(always)]
    pub(crate) fn pass(&mut self, heap: &mut Heap, a: Arg<Reg>) -> Result<Value, DeadCell> {
        if a.moved {
            Ok(self.empty(a.reg))
        } else {
            heap.own(self.get(a.reg))
        }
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
        if a.moved {
            self.empty(a.reg)
        } else {
            self.get(a.reg)
        }
    }

    /// Give up what [`Self::add`] added, when `a` is not handed on after all.
    pub(crate) fn take_back(&self, heap: &mut Heap, a: Arg<Reg>) -> Result<(), DeadCell> {
        if a.moved {
            return Ok(());
        }
        give_up(heap, self.get(a.reg))
    }

    /// What is in `r`, for an instruction that may yet stop.
    #[inline(always)]
    pub(crate) fn given(&self, r: Taken<Reg>) -> Given {
        let v = self.get(r.0);
        Given { v, from: r.0 }
    }

    /// [`Self::put`] of what [`Self::given`] gave.
    #[inline(always)]
    pub(crate) fn put_given(
        &mut self,
        heap: &mut Heap,
        r: &Dst<Reg>,
        given: Given,
    ) -> Result<(), DeadCell> {
        self.empty(given.from);
        self.put(heap, r, given.v)
    }

    /// [`Self::put`] of `v`, which what [`Self::given`] gave has become.
    #[inline(always)]
    pub(crate) fn put_for(
        &mut self,
        heap: &mut Heap,
        r: &Dst<Reg>,
        given: Given,
        v: Value,
    ) -> Result<(), DeadCell> {
        // It is nearly always the same register.
        if given.is_in(r) {
            self.swap(r.reg, v);
            return Ok(());
        }
        self.empty(given.from);
        self.put(heap, r, v)
    }

    /// Give up what [`Self::given`] gave.
    #[inline(always)]
    pub(crate) fn drop_given(&mut self, heap: &mut Heap, given: Given) -> Result<(), DeadCell> {
        self.empty(given.from);
        give_up(heap, given.v)
    }

    // An instruction's fields are read where they are used, and whether it writes over
    // something is read only where a cell is found.

    /// Put `v` in `r`, which gives up what it held. `v`'s reference passes to the register.
    #[inline(always)]
    pub(crate) fn put(&mut self, heap: &mut Heap, r: &Dst<Reg>, v: Value) -> Result<(), DeadCell> {
        let old = self.swap(r.reg, v);
        self.left_over(heap, || r.over, old)
    }

    /// [`Self::put`], for an instruction that did not jump.
    #[inline(always)]
    pub(crate) fn hit(&mut self, heap: &mut Heap, r: &Hit<Reg>, v: Value) -> Result<(), DeadCell> {
        let old = self.swap(r.reg, v);
        self.left_over(heap, || r.over, old)
    }

    /// Give up `old`, which was in a register when something was written there.
    #[inline(always)]
    fn left_over(
        &self,
        heap: &mut Heap,
        over: impl Fn() -> bool,
        old: Value,
    ) -> Result<(), DeadCell> {
        match old.as_cell() {
            Some(cell) if CHECKS => heap.end(cell, over()),
            Some(cell) => heap.release(cell),
            None => Ok(()),
        }
    }

    /// [`Self::left_over`] of a cell, out of line, for where there is seldom one. Whether it is a
    /// freed one.
    #[inline(always)]
    pub(crate) fn ends_dead(&self, heap: &mut Heap, old: Cell, over: impl Fn() -> bool) -> bool {
        let ended = match CHECKS {
            true => heap.end(old, over()),
            false => heap.release_apart(old),
        };
        ended.is_err()
    }

    #[inline(always)]
    pub(crate) fn drop(&mut self, heap: &mut Heap, r: Dead<Reg>) -> Result<(), DeadCell> {
        give_up(heap, self.empty(r.0))
    }

    /// Give up what each of `regs` holds, in order.
    #[inline(always)]
    pub(crate) fn drop_each(&mut self, heap: &mut Heap, regs: &[Reg]) -> Result<(), DeadCell> {
        for r in regs {
            if let Some(slot) = self.0.get_mut(usize::from(r.0)) {
                empty::<CHECKS>(heap, slot, || true)?;
            }
        }
        Ok(())
    }

    // A register's number is less than the window's length, so none of these
    // ever finds its register missing, and the compiler leaves the test out.

    #[inline(always)]
    pub(crate) fn get(&self, r: Reg) -> Value {
        self.0.get(usize::from(r.0)).copied().unwrap_or(Value::NIL)
    }

    #[inline(always)]
    pub(crate) fn set(&mut self, heap: &mut Heap, r: Reg, v: Value) -> Result<(), DeadCell> {
        let old = self.swap(r, v);
        self.left_over(heap, || false, old)
    }

    /// Put `v` in `r`, and give what was there.
    #[inline(always)]
    pub(crate) fn swap(&mut self, r: Reg, v: Value) -> Value {
        match self.0.get_mut(usize::from(r.0)) {
            Some(slot) => std::mem::replace(slot, v),
            None => v,
        }
    }

    #[inline(always)]
    pub(crate) fn empty(&mut self, r: Reg) -> Value {
        match self.0.get_mut(usize::from(r.0)) {
            Some(slot) => std::mem::replace(slot, Value::NIL),
            None => Value::NIL,
        }
    }

    // What a call and a return do to a whole frame.

    /// Where the frame returns to.
    #[inline(always)]
    pub(crate) fn link(&self) -> Link {
        Link(self.get(LINK).bits())
    }

    /// Start a frame here that returns where `link` says. Register 0 of a
    /// frame that is not running holds no cell, so nothing is given up.
    #[inline(always)]
    pub(crate) fn start(&mut self, link: Link) {
        if let Some(slot) = self.0.first_mut() {
            *slot = Value::from_bits(link.0);
        }
    }

    /// Put `args` in the parameters of a frame that is starting. None of them
    /// holds a cell yet.
    #[inline(always)]
    pub(crate) fn receive(&mut self, args: &[Value]) {
        if let Some(params) = self.0.get_mut(usize::from(FIRST.0)..) {
            for (slot, arg) in params.iter_mut().zip(args) {
                *slot = *arg;
            }
        }
    }

    /// Put `v` in `param`, a parameter of a frame that is starting.
    pub(crate) fn receive_one(&mut self, param: Reg, v: Value) {
        if let Some(slot) = self.0.get_mut(usize::from(param.0)) {
            *slot = v;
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
        if let Some(slot) = self.0.get_mut(usize::from(CLOSURE.0)) {
            *slot = closure;
        }
    }

    /// Give up what the registers in `gone` hold, and what is found besides in those from the
    /// first parameter to `last`, from the top down.
    #[inline(always)]
    pub(crate) fn leave(
        &mut self,
        heap: &mut Heap,
        gone: &Gone,
        last: Last,
    ) -> Result<(), DeadCell> {
        let Last(Reg(mut r)) = last;
        loop {
            if let Some(slot) = self.0.get_mut(usize::from(r)) {
                empty::<CHECKS>(heap, slot, || gone.has(Reg(r)))?;
            }
            if r <= FIRST.0 {
                return Ok(());
            }
            r = r.wrapping_sub(1);
        }
    }

    /// Give up what the registers that `gone` says hold, and what is found besides in a frame of
    /// `own`, from the top down, and leave `values` in its parameters. The closure stays.
    #[inline(always)]
    pub(crate) fn rewrite(
        &mut self,
        heap: &mut Heap,
        own: Room,
        gone: &impl Fn(Reg) -> bool,
        values: &[Value],
    ) -> Result<(), DeadCell> {
        let from = usize::from(FIRST.0);
        let params = from.wrapping_add(values.len());
        if let Some(above) = self.0.get_mut(params..own.len()) {
            for (i, slot) in above.iter_mut().enumerate().rev() {
                empty::<CHECKS>(heap, slot, || is_gone(gone, params.wrapping_add(i)))?;
            }
        }
        if let Some(params) = self.0.get_mut(from..params) {
            for (i, (slot, v)) in params.iter_mut().zip(values).enumerate().rev() {
                let old = std::mem::replace(slot, *v);
                if let Some(cell) = old.as_cell() {
                    match CHECKS {
                        true => heap.end(cell, is_gone(gone, from.wrapping_add(i)))?,
                        false => heap.release(cell)?,
                    }
                }
            }
        }
        Ok(())
    }

    /// Run the frame on as `closure`. It gives up the closure it ran as, when `gone` says so.
    #[inline(always)]
    pub(crate) fn run_on_as(
        &mut self,
        heap: &mut Heap,
        gone: &impl Fn(Reg) -> bool,
        closure: Value,
    ) -> Result<(), DeadCell> {
        let old = self.swap(CLOSURE, closure);
        self.left_over(heap, || gone(CLOSURE), old)
    }
}

fn is_gone(gone: &impl Fn(Reg) -> bool, r: usize) -> bool {
    u8::try_from(r).is_ok_and(|r| gone(Reg(r)))
}

/// Give up the reference `v` is.
#[inline(always)]
fn give_up(heap: &mut Heap, v: Value) -> Result<(), DeadCell> {
    match v.as_cell() {
        Some(cell) => heap.release(cell),
        None => Ok(()),
    }
}

/// Give up what `slot` holds, which ends here when `ends` says so. Only a cell is taken out of it:
/// what else a register held may stay there once its frame has ended.
#[inline(always)]
fn empty<const CHECKS: bool>(
    heap: &mut Heap,
    slot: &mut Value,
    ends: impl Fn() -> bool,
) -> Result<(), DeadCell> {
    match slot.as_cell() {
        Some(cell) => {
            *slot = Value::NIL;
            match CHECKS {
                true => heap.end(cell, ends()),
                false => heap.release(cell),
            }
        }
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests;
