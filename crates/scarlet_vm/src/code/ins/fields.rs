//! What the fields of an instruction are: the registers it names, each by what
//! it does with it, the places in the code it names, and the rest.

use std::fmt;

use scarlet_ir::core_ir::{ConstId, FuncIdx, GlobalSlot};
use scarlet_ir::intrinsic::Intrinsic;

use super::Makes;
use crate::array::End;
use crate::code::RegSet;
use crate::frame::FIRST;
use crate::frozen::Lit;
use crate::heap::{CellWord, Ctor, Layout, ReadyCtor, Unshared};
use crate::ops::NumOp;
use crate::value::{Amount, Float, IntCase, IntWord, SmallInt, Tag, Value};
use crate::word::{low_byte, low_u16};

/// A register, which is a place in the running function's frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Reg(pub(crate) u8);

/// A value the loader has not given a register yet. One per Core IR local.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct VReg(pub(crate) u32);

/// What an instruction names other things by: the registers, and what stands
/// for a place in the code and for a frame's size beside them.
pub(crate) trait Names: Copy + PartialEq + fmt::Debug {
    /// Where a jump goes.
    type To: Part<Self> + fmt::Debug;
    /// The function a call by name runs.
    type Entry: Part<Self> + fmt::Debug;
    /// The running function, where a call to itself runs it again.
    type OwnEntry: Part<Self> + fmt::Debug;
    /// How many registers the running function has.
    type Own: Part<Self> + fmt::Debug;
    /// Where the result of a call goes, with how many registers the running function has.
    type Back: Part<Self> + fmt::Debug;
    /// What a return gives up.
    type Gone: Part<Self> + fmt::Debug;
    /// What a tail call of a function value gives up.
    type GoneList: Part<Self> + fmt::Debug;
    /// What fills a place for an operand that an instruction does not use.
    const UNUSED: Self;
    /// What is no register an instruction writes. The loader gives no value
    /// this number, and no value's register is a frame's link.
    const NONE: Self;
}

impl Names for VReg {
    type To = Label;
    type Entry = Callee;
    type OwnEntry = OwnEntry;
    type Own = OwnRoom;
    type Back = OwnBack;
    type Gone = RetGives;
    type GoneList = TailGives;
    const UNUSED: VReg = VReg(0);
    const NONE: VReg = VReg(u32::MAX);
}

impl Names for Reg {
    type To = Pc;
    type Entry = EntryPc;
    type OwnEntry = EntryPc;
    type Own = Room;
    type Back = Back;
    type Gone = Gone;
    type GoneList = GoneList;
    const UNUSED: Reg = Reg(0);
    const NONE: Reg = Reg(0);
}

/// A place in a function the loader is still making.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Label(pub(crate) u32);

/// An instruction, by where it is in the program's code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Pc(pub(crate) u32);

impl Pc {
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

/// The function a call by name runs, before its code has a place.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Callee(pub(crate) FuncIdx);

/// A function's first instruction.
#[derive(Debug, Clone, Copy)]
pub(crate) struct EntryPc(pub(crate) u32);

impl EntryPc {
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

/// This function's first instruction, before that is known.
#[derive(Debug, Clone, Copy)]
pub(crate) struct OwnEntry;

/// How many registers of this function's frame are its own while the instruction runs, before it
/// is known how many it has. It is all of them where it does not say ([`super::super::kept`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct OwnRoom(pub(crate) Option<Room>);

impl OwnRoom {
    pub(crate) const ALL: OwnRoom = OwnRoom(None);
}

/// The value that a call makes, before it has a register, and how much of the frame the call
/// keeps.
#[derive(Debug, Clone, Copy)]
pub(crate) struct OwnBack(pub(crate) VReg, pub(crate) OwnRoom);

/// How many registers a frame has, the two that are for its link and its
/// closure among them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Room(pub(crate) u16);

impl Room {
    /// As many as there are in a window.
    pub(crate) const WHOLE: Room = Room(256);

    /// How far above a frame of this size its callee's starts.
    #[inline(always)]
    pub(crate) fn below(self) -> u32 {
        u32::from(self.0)
    }

    pub(crate) fn len(self) -> usize {
        usize::from(self.0)
    }
}

/// The register that the result of a call goes to, and how many registers the frame that calls
/// has, as a [`Link`](crate::frame::Link) has them. So all that a call puts in is where it returns
/// to.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Back(u32);

impl Back {
    const OWN: u32 = 16;

    #[inline(always)]
    pub(crate) fn new(own: Room, Dst(dst): Dst<Reg>) -> Back {
        Back(u32::from(own.0) << Back::OWN | u32::from(dst.0))
    }

    #[inline(always)]
    pub(crate) fn dst(self) -> Dst<Reg> {
        Dst(Reg(low_byte(self.0.into())))
    }

    pub(crate) fn own(self) -> Room {
        Room(low_u16(u64::from(self.0 >> Back::OWN)))
    }

    /// [`Room::below`] of the frame.
    #[inline(always)]
    pub(crate) fn below(self) -> u32 {
        self.0 >> Back::OWN
    }

    #[inline(always)]
    pub(crate) fn bits(self) -> u32 {
        self.0
    }

    /// What [`Self::bits`] gave.
    #[inline(always)]
    pub(crate) fn from_bits(bits: u32) -> Back {
        Back(bits)
    }
}

impl fmt::Debug for Back {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (self.own(), self.dst()).fmt(f)
    }
}

/// A place for a value in the running function's frame that is past its registers
/// ([`Ins::Spill`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Slot(pub(crate) u16);

/// What an [`Ins::Unspill`] leaves in its slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Leaves {
    /// Nothing that has a reference. That goes to the register.
    Nothing,
    /// The value. What has a reference is lent to the register until the slot gives it up.
    Value,
}

/// What an instruction does with a register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Role {
    /// Reads it, and leaves it as it was.
    Look,
    /// Reads it, and gives up the reference it holds on some way on from here.
    End(On),
    /// Reads it and adds a reference to what it holds, for somewhere new.
    Share,
    /// Hands what it holds on. When `moved` the reference goes too, and otherwise this is a
    /// [`Role::Share`].
    Pass { moved: bool },
    /// Takes what it holds, with its reference.
    Take,
    /// Gives up the reference it holds.
    Drop,
    /// Writes it. When `over`, what it held ends there and is given up, and
    /// otherwise it held no reference.
    Write { over: bool },
    /// The same, unless the instruction misses. Then it jumps, but for an [`Ins::ArrayNext`].
    WriteOnHit { over: bool },
}

impl Role {
    /// Whether the instruction writes the register.
    pub(crate) fn writes(self) -> bool {
        match self {
            Role::Write { .. } | Role::WriteOnHit { .. } => true,
            Role::Look
            | Role::End(_)
            | Role::Share
            | Role::Pass { .. }
            | Role::Take
            | Role::Drop => false,
        }
    }

    /// Whether the register's reference is another's, or gone, once the run goes on at the
    /// next instruction. What it holds is then stale, but for a value that has no reference.
    pub(crate) fn gives_away(self) -> bool {
        match self {
            Role::End(on) => on.going_on(),
            Role::Pass { moved } => moved,
            Role::Take | Role::Drop => true,
            Role::Look | Role::Share | Role::Write { .. } | Role::WriteOnHit { .. } => false,
        }
    }
}

/// The ways on from an instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum On {
    Every,
    /// At the next instruction.
    Next,
    /// Where it jumps to.
    Jumping,
}

impl On {
    pub(crate) fn going_on(self) -> bool {
        match self {
            On::Every | On::Next => true,
            On::Jumping => false,
        }
    }

    pub(crate) fn jumping(self) -> bool {
        match self {
            On::Every | On::Jumping => true,
            On::Next => false,
        }
    }

    /// The same ways on from an instruction that jumps where the other goes on.
    fn other_way(self) -> On {
        match self {
            On::Every => On::Every,
            On::Next => On::Jumping,
            On::Jumping => On::Next,
        }
    }

    /// Whether the next instruction is one of them, when `next`, or a jump.
    pub(crate) fn goes(self, next: bool) -> bool {
        match next {
            true => self.going_on(),
            false => self.jumping(),
        }
    }
}

/// One field of an instruction.
pub(crate) trait Part<R: Names>: Copy {
    /// Call `f` with each register here, and what the instruction does with it.
    fn operands(self, _: &Lists<R>, _: &mut impl FnMut(R, Role)) {}

    /// Have the write of `r` here give up what is there. `false` when there is none that can.
    fn write_over(&mut self, _: R) -> bool {
        false
    }

    /// Call `f` with each Int here that has a bit for where it ends.
    fn int_sources(&mut self, _: &mut impl FnMut(&mut IntSrc<R>)) {}

    /// Call `f` with each place the instruction may jump to that this says.
    fn targets(self, _: &Lists<R>, _: &mut impl FnMut(R::To)) {}
}

/// A field of an instruction on [`VReg`]s, as it is once the registers, the
/// labels and the functions have their places. Those may be other [`VReg`]s.
pub(crate) trait Place<T: Names> {
    type Placed;
    fn place(self, at: &impl Places<T>) -> Result<Self::Placed, Unplaced>;
}

/// Why an instruction gets no place.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Unplaced {
    /// It names a register, a label, a list or a function that has none.
    NoPlace,
    /// It calls this function by name, which can run only as a closure.
    NeedsClosure(FuncIdx),
}

/// Where everything an instruction names ended up.
pub(crate) trait Places<T: Names> {
    fn reg(&self, r: VReg) -> Result<T, Unplaced>;
    fn label(&self, l: Label) -> Result<T::To, Unplaced>;
    /// Where a call by name to `f` goes.
    fn entry(&self, f: Callee) -> Result<T::Entry, Unplaced>;
    /// Where a function's call to itself goes.
    fn own_entry(&self) -> T::OwnEntry;
    fn own(&self, of: OwnRoom) -> T::Own;
    /// Where the result of a call goes, for one that has it in `dst` and keeps `of` the frame.
    fn back(&self, dst: T, of: OwnRoom) -> T::Back;
    fn ret(&self, gives: RetGives) -> T::Gone;
    /// Where the function's own list `i` is among the program's.
    fn reg_list(&self, i: u32) -> Result<u32, Unplaced>;
    fn arg_list(&self, i: u32) -> Result<u32, Unplaced>;
    fn call_list(&self, i: u32) -> Result<u32, Unplaced>;
    fn dst_list(&self, i: u32) -> Result<u32, Unplaced>;
    fn set_list(&self, i: u32) -> Result<u32, Unplaced>;
    /// Where the function's own table is among the program's.
    fn table(&self, table: Table) -> Result<Table, Unplaced>;
    fn place_list(&self, i: u32) -> Result<u32, Unplaced>;
    fn split_list(&self, i: u32) -> Result<u32, Unplaced>;
    /// What stands for the registers that a tail call gives up.
    fn gone(&self, gives: TailGives) -> Result<T::GoneList, Unplaced>;
}

impl Part<VReg> for Label {
    fn targets(self, _: &Lists<VReg>, f: &mut impl FnMut(Label)) {
        f(self);
    }
}

impl Part<Reg> for Pc {
    fn targets(self, _: &Lists<Reg>, f: &mut impl FnMut(Pc)) {
        f(self);
    }
}

impl Part<VReg> for Callee {}
impl Part<VReg> for OwnEntry {}
impl Part<VReg> for OwnRoom {}
impl Part<Reg> for EntryPc {}
impl Part<Reg> for Room {}

impl Part<VReg> for OwnBack {
    fn operands(self, lists: &Lists<VReg>, f: &mut impl FnMut(VReg, Role)) {
        Dst(self.0).operands(lists, f);
    }
}

impl Part<Reg> for Back {
    fn operands(self, lists: &Lists<Reg>, f: &mut impl FnMut(Reg, Role)) {
        self.dst().operands(lists, f);
    }
}

impl<T: Names> Place<T> for Label {
    type Placed = T::To;
    fn place(self, at: &impl Places<T>) -> Result<T::To, Unplaced> {
        at.label(self)
    }
}

impl<T: Names> Place<T> for Callee {
    type Placed = T::Entry;
    fn place(self, at: &impl Places<T>) -> Result<T::Entry, Unplaced> {
        at.entry(self)
    }
}

impl<T: Names> Place<T> for OwnEntry {
    type Placed = T::OwnEntry;
    fn place(self, at: &impl Places<T>) -> Result<T::OwnEntry, Unplaced> {
        Ok(at.own_entry())
    }
}

impl<T: Names> Place<T> for OwnRoom {
    type Placed = T::Own;
    fn place(self, at: &impl Places<T>) -> Result<T::Own, Unplaced> {
        Ok(at.own(self))
    }
}

impl<T: Names> Place<T> for OwnBack {
    type Placed = T::Back;
    fn place(self, at: &impl Places<T>) -> Result<T::Back, Unplaced> {
        at.reg(self.0).map(|dst| at.back(dst, self.1))
    }
}

/// Declares the field that is one register and has one role.
macro_rules! registers {
    ($($(#[$doc:meta])* $name:ident $role:expr;)*) => {$(
        $(#[$doc])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub(crate) struct $name<R>(pub(crate) R);

        impl<R: Names> Part<R> for $name<R> {
            fn operands(self, _: &Lists<R>, f: &mut impl FnMut(R, Role)) {
                f(self.0, $role);
            }
        }

        impl<T: Names> Place<T> for $name<VReg> {
            type Placed = $name<T>;
            fn place(self, at: &impl Places<T>) -> Result<$name<T>, Unplaced> {
                at.reg(self.0).map($name)
            }
        }
    )*};
}

registers! {
    /// A register the instruction writes. It holds no reference there.
    Dst Role::Write { over: false };
    /// A register the instruction writes, and gives up what it held.
    Over Role::Write { over: true };
    /// A register the instruction writes unless it jumps. It holds no reference there.
    Hit Role::WriteOnHit { over: false };
    /// A register the instruction only looks at.
    Src Role::Look;
    /// A register whose value the instruction shares.
    Shared Role::Share;
    /// A register the instruction takes from.
    Taken Role::Take;
    /// A register given up ([`Ins::Drop`]).
    Dead Role::Drop;
}

/// Declares the field that is one register the instruction writes, with whether it gives up what
/// was there.
macro_rules! written {
    ($($(#[$doc:meta])* $name:ident $role:ident;)*) => {$(
        $(#[$doc])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub(crate) struct $name<R> {
            pub(crate) reg: R,
            /// Whether what the register held ends here, so that this gives it up.
            pub(crate) over: bool,
        }

        impl<R> $name<R> {
            pub(crate) fn fresh(reg: R) -> $name<R> {
                $name { reg, over: false }
            }
        }

        impl<R: Names> Part<R> for $name<R> {
            fn operands(self, _: &Lists<R>, f: &mut impl FnMut(R, Role)) {
                f(self.reg, Role::$role { over: self.over });
            }

            fn write_over(&mut self, r: R) -> bool {
                self.over |= self.reg == r;
                self.reg == r
            }
        }

        impl<T: Names> Place<T> for $name<VReg> {
            type Placed = $name<T>;
            fn place(self, at: &impl Places<T>) -> Result<$name<T>, Unplaced> {
                let reg = at.reg(self.reg)?;
                Ok($name { reg, over: self.over })
            }
        }
    )*};
}

written! {
    /// A register the instruction writes, over what ends there when it says so.
    AnyDst Write;
    /// The same, unless it jumps.
    AnyHit WriteOnHit;
}

/// An Int that the instruction looks at. Where it ends there, the register's reference is given
/// up, which only a big Int has.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct IntSrc<R> {
    pub(crate) reg: R,
    /// The ways on which it ends here.
    pub(crate) ends: Option<On>,
}

impl<R> IntSrc<R> {
    pub(crate) fn kept(reg: R) -> IntSrc<R> {
        IntSrc { reg, ends: None }
    }

    /// The same, for an instruction that jumps where the other goes on.
    pub(crate) fn other_way(self) -> IntSrc<R> {
        let ends = self.ends.map(On::other_way);
        IntSrc { ends, ..self }
    }
}

impl<R: Names> Part<R> for IntSrc<R> {
    fn operands(self, _: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        f(self.reg, self.ends.map_or(Role::Look, Role::End));
    }

    fn int_sources(&mut self, f: &mut impl FnMut(&mut IntSrc<R>)) {
        f(self);
    }
}

impl<T: Names> Place<T> for IntSrc<VReg> {
    type Placed = IntSrc<T>;
    fn place(self, at: &impl Places<T>) -> Result<IntSrc<T>, Unplaced> {
        let reg = at.reg(self.reg)?;
        Ok(IntSrc {
            reg,
            ends: self.ends,
        })
    }
}

/// What a return gives up, before the values that are named have registers. Which registers
/// those are is known once they have ([`super::super::moves`]).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct RetGives(pub(crate) Gone);

/// The same of a tail call of a function value.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct TailGives(pub(crate) RegSet);

impl Part<VReg> for RetGives {}
impl Part<VReg> for TailGives {}

impl<T: Names> Place<T> for RetGives {
    type Placed = T::Gone;
    fn place(self, at: &impl Places<T>) -> Result<T::Gone, Unplaced> {
        Ok(at.ret(self))
    }
}

impl<T: Names> Place<T> for TailGives {
    type Placed = T::GoneList;
    fn place(self, at: &impl Places<T>) -> Result<T::GoneList, Unplaced> {
        at.gone(self)
    }
}

/// The registers from a frame's first parameter on that its return gives up. One further up
/// than there is room for here has a `Drop` in front of the return.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Gone(u64);

impl Gone {
    /// Take out of `regs` all that there is room for.
    pub(crate) fn of(regs: &mut RegSet) -> Gone {
        let mut gone = Gone::default();
        for (bit, r) in (0..u64::BITS).rev().zip(FIRST.0..) {
            if regs.has(Reg(r)) {
                gone.0 |= 1 << bit;
                regs.remove(Reg(r));
            }
        }
        gone
    }

    #[inline(always)]
    pub(crate) fn none(self) -> bool {
        self.0 == 0
    }

    /// Them all, from the highest down. The lowest bit is for the highest register, because the
    /// lowest of them is taken out of the rest without its number.
    #[inline(always)]
    pub(crate) fn regs(self) -> impl Iterator<Item = Reg> {
        let mut left = self;
        std::iter::from_fn(move || {
            let (first, others) = left.first()?;
            left = others;
            Some(first)
        })
    }

    /// The highest of them, and the others.
    #[inline(always)]
    pub(crate) fn first(self) -> Option<(Reg, Gone)> {
        let others = self.0 & self.0.checked_sub(1)?;
        // It is below 64.
        let [above, ..] = self.0.trailing_zeros().to_le_bytes();
        Some((Reg(LAST_GONE.wrapping_sub(above)), Gone(others)))
    }
}

/// The highest register that a [`Gone`] has room for.
const LAST_GONE: u8 = FIRST.0 + 63;

impl Part<Reg> for Gone {
    fn operands(self, _: &Lists<Reg>, f: &mut impl FnMut(Reg, Role)) {
        self.regs().for_each(|r| f(r, Role::Drop));
    }
}

/// The registers that a tail call of a function value gives up, the closure of the frame among
/// them, as their number in [`Lists::gone`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct GoneList(pub(crate) u16);

impl GoneList {
    /// Them all, from the highest down.
    #[inline(always)]
    pub(crate) fn regs(self, lists: &Lists<Reg>) -> &[Reg] {
        let regs = lists.gone.get(usize::from(self.0));
        regs.map_or(&[], |regs| regs)
    }
}

impl Part<Reg> for GoneList {
    fn operands(self, lists: &Lists<Reg>, f: &mut impl FnMut(Reg, Role)) {
        self.regs(lists).iter().for_each(|r| f(*r, Role::Drop));
    }
}

/// Declares the field that is `N` registers with one role.
macro_rules! registers_of_one_role {
    ($($name:ident $role:expr;)*) => {$(
        impl<R: Names, const N: usize> Part<R> for [$name<R>; N] {
            fn operands(self, _: &Lists<R>, f: &mut impl FnMut(R, Role)) {
                self.iter().for_each(|r| f(r.0, $role));
            }
        }

        impl<T: Names, const N: usize> Place<T> for [$name<VReg>; N] {
            type Placed = [$name<T>; N];
            fn place(self, at: &impl Places<T>) -> Result<[$name<T>; N], Unplaced> {
                place_each(self.map(|r| r.0), at).map(|regs| regs.map($name))
            }
        }
    )*};
}

registers_of_one_role! {
    Dst Role::Write { over: false };
    Taken Role::Take;
}

/// Each of `regs` as the register it was given.
fn place_each<T: Names, const N: usize>(
    regs: [VReg; N],
    at: &impl Places<T>,
) -> Result<[T; N], Unplaced> {
    let mut placed = [T::UNUSED; N];
    for (to, from) in placed.iter_mut().zip(regs) {
        *to = at.reg(from)?;
    }
    Ok(placed)
}

/// Declares the field that is one register the instruction writes, or none.
macro_rules! written_or_none {
    ($($(#[$doc:meta])* $name:ident $some:ident $get:ident $fresh:expr, $reg:tt;)*) => {$(
        $(#[$doc])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub(crate) struct $name<R>($some<R>);

        impl<R: Names> $name<R> {
            pub(crate) fn new(reg: Option<R>) -> $name<R> {
                $name($fresh(reg.unwrap_or(R::NONE)))
            }

            #[inline(always)]
            pub(crate) fn $get(&self) -> Option<&$some<R>> {
                (self.0.$reg != R::NONE).then_some(&self.0)
            }
        }

        impl<R: Names> Part<R> for $name<R> {
            fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
                if let Some(reg) = self.$get() {
                    reg.operands(lists, f);
                }
            }

            fn write_over(&mut self, r: R) -> bool {
                self.0.write_over(r)
            }
        }

        impl<T: Names> Place<T> for $name<VReg> {
            type Placed = $name<T>;
            fn place(self, at: &impl Places<T>) -> Result<$name<T>, Unplaced> {
                match self.$get() {
                    Some(reg) => reg.place(at).map($name),
                    None => Ok($name::new(None)),
                }
            }
        }
    )*};
}

written_or_none! {
    /// A [`Dst`], or none, for what the instruction has nowhere to put.
    MaybeDst Dst dst Dst, 0;
    /// A [`Hit`], or none.
    MaybeHit Hit hit Hit, 0;
    /// An [`AnyHit`], or none.
    MaybeAnyHit AnyHit hit AnyHit::fresh, reg;
}

/// The registers that the `N` fields of a cell go to, in order.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Fields<R, const N: usize>([MaybeDst<R>; N]);

impl<R: Names, const N: usize> Fields<R, N> {
    /// `of`, when there are `N` of them.
    pub(crate) fn new(of: &[MaybeDst<R>]) -> Option<Self> {
        of.try_into().ok().map(Fields)
    }

    /// The same, where each has a register.
    pub(crate) fn all(of: &[Dst<R>; N]) -> Self {
        Fields(of.map(|dst| MaybeDst::new(Some(dst.0))))
    }

    /// The register of each, or none.
    #[inline(always)]
    pub(crate) fn dsts(&self) -> &[MaybeDst<R>; N] {
        &self.0
    }
}

impl<R: Names, const N: usize> Part<R> for Fields<R, N> {
    fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        self.0.iter().for_each(|dst| dst.operands(lists, f));
    }
}

impl<T: Names, const N: usize> Place<T> for Fields<VReg, N> {
    type Placed = Fields<T, N>;
    fn place(self, at: &impl Places<T>) -> Result<Fields<T, N>, Unplaced> {
        let mut dsts = [MaybeDst::new(None); N];
        for (to, from) in dsts.iter_mut().zip(self.0) {
            *to = from.place(at)?;
        }
        Ok(Fields(dsts))
    }
}

/// A register whose value the instruction hands on, to a callee, a cell or
/// another register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Arg<R> {
    pub(crate) reg: R,
    /// Whether the reference the register holds goes too, and no count
    /// changes. It does of a value that has none.
    pub(crate) moved: bool,
}

impl<R> Arg<R> {
    pub(crate) fn shared(reg: R) -> Arg<R> {
        Arg { reg, moved: false }
    }

    pub(crate) fn moved(reg: R) -> Arg<R> {
        Arg { reg, moved: true }
    }
}

impl<R: Names> Part<R> for Arg<R> {
    fn operands(self, _: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        f(self.reg, Role::Pass { moved: self.moved });
    }
}

impl<T: Names> Place<T> for Arg<VReg> {
    type Placed = Arg<T>;
    fn place(self, at: &impl Places<T>) -> Result<Arg<T>, Unplaced> {
        Ok(Arg {
            reg: at.reg(self.reg)?,
            moved: self.moved,
        })
    }
}

/// An argument of a call by name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct CallArg<R> {
    pub(crate) reg: R,
    pub(crate) how: How,
}

/// What a call does with the register of an argument.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum How {
    /// The callee gets a reference of its own.
    Shares,
    /// The reference goes to the callee.
    Takes,
    /// The callee gets none, and the register keeps its own.
    Lends,
}

impl<R> CallArg<R> {
    pub(crate) fn takes(reg: R) -> CallArg<R> {
        let how = How::Takes;
        CallArg { reg, how }
    }

    pub(crate) fn shares(reg: R) -> CallArg<R> {
        let how = How::Shares;
        CallArg { reg, how }
    }

    pub(crate) fn lends(reg: R) -> CallArg<R> {
        let how = How::Lends;
        CallArg { reg, how }
    }

    /// The same for a call that has nothing in it to share with, when it is not shared.
    #[inline(always)]
    pub(crate) fn uncounted(self) -> Option<Uncounted<R>> {
        let reg = self.reg;
        match self.how {
            How::Takes => Some(Uncounted { reg, lent: false }),
            How::Lends => Some(Uncounted { reg, lent: true }),
            How::Shares => None,
        }
    }
}

impl<R: Names> Part<R> for CallArg<R> {
    fn operands(self, _: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        let role = match self.how {
            How::Takes => Role::Pass { moved: true },
            How::Shares => Role::Pass { moved: false },
            How::Lends => Role::Look,
        };
        f(self.reg, role);
    }
}

impl<T: Names> Place<T> for CallArg<VReg> {
    type Placed = CallArg<T>;
    fn place(self, at: &impl Places<T>) -> Result<CallArg<T>, Unplaced> {
        let reg = at.reg(self.reg)?;
        let how = self.how;
        Ok(CallArg { reg, how })
    }
}

/// A [`CallArg`] that is taken or lent, so that no count changes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Uncounted<R> {
    pub(crate) reg: R,
    pub(crate) lent: bool,
}

impl<R: Names> Part<R> for Uncounted<R> {
    fn operands(self, _: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        let role = match self.lent {
            true => Role::Look,
            false => Role::Take,
        };
        f(self.reg, role);
    }
}

impl<T: Names> Place<T> for Uncounted<VReg> {
    type Placed = Uncounted<T>;
    fn place(self, at: &impl Places<T>) -> Result<Uncounted<T>, Unplaced> {
        let reg = at.reg(self.reg)?;
        let lent = self.lent;
        Ok(Uncounted { reg, lent })
    }
}

/// Four [`Uncounted`]s, held in the instruction.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Uncounted4<R> {
    regs: [R; 4],
    /// Bit `i` is the `i`th one's [`Uncounted::lent`].
    lent: u8,
}

impl<R: Copy> Uncounted4<R> {
    /// `of`, or `None` when there are not four of them.
    pub(crate) fn new(of: &[Uncounted<R>]) -> Option<Uncounted4<R>> {
        let of: &[Uncounted<R>; 4] = of.try_into().ok()?;
        let lent = of.iter().rev();
        let lent = lent.fold(0, |bits, a| bits << 1 | u8::from(a.lent));
        let regs = of.map(|a| a.reg);
        Some(Uncounted4 { regs, lent })
    }

    #[inline(always)]
    pub(crate) fn each(self) -> [Uncounted<R>; 4] {
        let [a, b, c, d] = self.regs;
        let at = |i: u8, reg| Uncounted {
            reg,
            lent: self.lent >> i & 1 == 1,
        };
        [at(0, a), at(1, b), at(2, c), at(3, d)]
    }
}

impl<R: Names> Part<R> for Uncounted4<R> {
    fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        self.each().iter().for_each(|a| a.operands(lists, f));
    }
}

impl<T: Names> Place<T> for Uncounted4<VReg> {
    type Placed = Uncounted4<T>;
    fn place(self, at: &impl Places<T>) -> Result<Uncounted4<T>, Unplaced> {
        let [a, b, c, d] = self.regs;
        let regs = [at.reg(a)?, at.reg(b)?, at.reg(c)?, at.reg(d)?];
        let lent = self.lent;
        Ok(Uncounted4 { regs, lent })
    }
}

/// Up to six [`CallArg`]s, held in the instruction.
#[derive(Debug, Clone, Copy)]
pub(crate) struct CallArgs<R> {
    /// How many there are, and above that whether each of the first five is lent.
    len: u8,
    regs: [R; MOST_ARGS],
    /// Whether each is taken or lent, and above that whether the sixth is lent.
    uncounted: u8,
}

const MOST_ARGS: usize = 6;

impl<R: Names> CallArgs<R> {
    /// The bits of `len` that say how many there are.
    const LEN: u8 = 7;
    const LENT_AT: usize = 3;

    /// `of`, or `None` when there is no room for it here.
    pub(crate) fn new(of: &[CallArg<R>]) -> Option<CallArgs<R>> {
        let mut regs = [R::UNUSED; MOST_ARGS];
        let (mut uncounted, mut lent) = (0u8, 0u8);
        for (i, a) in of.iter().enumerate() {
            *regs.get_mut(i)? = a.reg;
            uncounted |= u8::from(a.how != How::Shares) << i;
            lent |= u8::from(a.how == How::Lends) << i;
        }
        let len = u8::try_from(of.len()).ok()?;
        Some(CallArgs {
            len: len | lent << Self::LENT_AT,
            regs,
            uncounted: uncounted | lent >> 5 << MOST_ARGS,
        })
    }

    /// Each of them, and one that is lent as if it were taken.
    #[inline(always)]
    pub(crate) fn args(&self) -> impl ExactSizeIterator<Item = Arg<R>> {
        // There are never more than that. With that said, the compiler leaves out the test of
        // whether the slice is there.
        let n = usize::from(self.len & Self::LEN).min(MOST_ARGS);
        each_arg(self.regs.get(..n).unwrap_or_default(), self.uncounted)
    }

    /// Whether the one at `i` is lent.
    #[inline(always)]
    pub(crate) fn lends(&self, i: usize) -> bool {
        let lent = self.len >> Self::LENT_AT | self.uncounted >> MOST_ARGS << 5;
        lent >> i & 1 == 1
    }

    pub(crate) fn iter(&self) -> impl ExactSizeIterator<Item = CallArg<R>> {
        let args = self.args().enumerate();
        args.map(|(i, Arg { reg, moved })| match (moved, self.lends(i)) {
            (false, _) => CallArg::shares(reg),
            (true, true) => CallArg::lends(reg),
            (true, false) => CallArg::takes(reg),
        })
    }
}

impl<R: Names> Part<R> for CallArgs<R> {
    fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        self.iter().for_each(|a| a.operands(lists, f));
    }
}

impl<T: Names> Place<T> for CallArgs<VReg> {
    type Placed = CallArgs<T>;
    fn place(self, at: &impl Places<T>) -> Result<CallArgs<T>, Unplaced> {
        let mut regs = [T::UNUSED; MOST_ARGS];
        for (to, from) in regs.iter_mut().zip(self.args()) {
            *to = at.reg(from.reg)?;
        }
        Ok(CallArgs {
            len: self.len,
            regs,
            uncounted: self.uncounted,
        })
    }
}

/// A list of [`CallArg`]s kept beside the code.
#[derive(Debug, Clone, Copy)]
pub(crate) struct CallList(pub(crate) u32);

impl CallList {
    pub(crate) fn args<R: Names>(self, lists: &Lists<R>) -> &[CallArg<R>] {
        lists.calls.get(self.0 as usize).map_or(&[], |l| l)
    }
}

impl<R: Names> Part<R> for CallList {
    fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        for a in self.args(lists) {
            a.operands(lists, f);
        }
    }
}

impl<T: Names> Place<T> for CallList {
    type Placed = CallList;
    fn place(self, at: &impl Places<T>) -> Result<CallList, Unplaced> {
        at.call_list(self.0).map(CallList)
    }
}

/// Up to `N` registers, held in the instruction.
#[derive(Debug, Clone, Copy)]
struct Few<R, const N: usize> {
    n: u8,
    regs: [R; N],
}

impl<R: Copy, const N: usize> Few<R, N> {
    /// `of`, or `None` when there is no room for it here. `unused` is what the rest is.
    fn new(of: &[R], unused: R) -> Option<Self> {
        let mut regs = [unused; N];
        regs.get_mut(..of.len())?.copy_from_slice(of);
        Some(Few {
            n: u8::try_from(of.len()).ok()?,
            regs,
        })
    }

    /// Each of them in its place.
    fn placed<T: Copy>(
        self,
        unused: T,
        place: impl Fn(R) -> Result<T, Unplaced>,
    ) -> Result<Few<T, N>, Unplaced> {
        let mut regs = [unused; N];
        for (to, from) in regs.iter_mut().zip(self.regs()) {
            *to = place(*from)?;
        }
        Ok(Few { n: self.n, regs })
    }
}

impl<R, const N: usize> Few<R, N> {
    #[inline(always)]
    fn regs(&self) -> &[R] {
        // There are never more than `N`. With that said, the compiler leaves
        // out the test of whether the slice is there.
        let n = usize::from(self.n).min(N);
        self.regs.get(..n).unwrap_or_default()
    }
}

impl<const N: usize> Few<VReg, N> {
    fn place<T: Names>(self, at: &impl Places<T>) -> Result<Few<T, N>, Unplaced> {
        self.placed(T::UNUSED, |r| at.reg(r))
    }
}

/// Declares the field that names a list of registers with one role.
macro_rules! lists {
    ($($(#[$doc:meta])* $list:ident $role:expr;)*) => {$(
        $(#[$doc])*
        #[derive(Debug, Clone, Copy)]
        pub(crate) struct $list(pub(crate) u32);

        impl $list {
            pub(crate) fn regs<R: Names>(self, lists: &Lists<R>) -> &[R] {
                lists.regs(self.0)
            }
        }

        impl<R: Names> Part<R> for $list {
            fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
                self.regs(lists).iter().for_each(|r| f(*r, $role));
            }
        }

        impl<T: Names> Place<T> for $list {
            type Placed = $list;
            fn place(self, at: &impl Places<T>) -> Result<$list, Unplaced> {
                at.reg_list(self.0).map($list)
            }
        }
    )*};
}

lists! {
    /// Registers given up ([`Ins::DropWide`]).
    DeadList Role::Drop;
}

/// Declares the two fields that are several registers with one role: one that
/// holds them, and one that names the list that does.
macro_rules! several {
    ($($(#[$doc:meta])* $few:ident $list:ident $role:expr;)*) => {$(
        $(#[$doc])*
        #[derive(Debug, Clone, Copy)]
        pub(crate) struct $few<R, const N: usize>(Few<R, N>);

        lists! {
            /// The same, in a list of registers kept beside the code.
            $list $role;
        }

        impl<R: Names, const N: usize> $few<R, N> {
            pub(crate) fn new(of: &[R]) -> Option<Self> {
                Few::new(of, R::UNUSED).map($few)
            }
        }

        impl<R, const N: usize> $few<R, N> {
            #[inline(always)]
            pub(crate) fn regs(&self) -> &[R] {
                self.0.regs()
            }
        }

        impl<R: Names, const N: usize> Part<R> for $few<R, N> {
            fn operands(self, _: &Lists<R>, f: &mut impl FnMut(R, Role)) {
                self.regs().iter().for_each(|r| f(*r, $role));
            }
        }

        impl<T: Names, const N: usize> Place<T> for $few<VReg, N> {
            type Placed = $few<T, N>;
            fn place(self, at: &impl Places<T>) -> Result<$few<T, N>, Unplaced> {
                self.0.place(at).map($few)
            }
        }

    )*};
}

several! {
    /// Registers the instruction only looks at.
    Looks LookList Role::Look;
    /// Registers taken from, in order.
    Takens TakenList Role::Take;
}

/// The registers that up to `N` parts go to, in order, each of which may be none
/// ([`Ins::CallParts`]).
#[derive(Debug, Clone, Copy)]
pub(crate) struct Parts<R, const N: usize>(Few<MaybeDst<R>, N>);

impl<R: Names, const N: usize> Parts<R, N> {
    /// `of`, or `None` when there is no room for it here.
    pub(crate) fn new(of: &[MaybeDst<R>]) -> Option<Self> {
        Few::new(of, MaybeDst::new(None)).map(Parts)
    }
}

impl<R, const N: usize> Parts<R, N> {
    #[inline(always)]
    pub(crate) fn dsts(&self) -> &[MaybeDst<R>] {
        self.0.regs()
    }
}

impl<R: Names, const N: usize> Part<R> for Parts<R, N> {
    fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        self.dsts().iter().for_each(|dst| dst.operands(lists, f));
    }
}

impl<T: Names, const N: usize> Place<T> for Parts<VReg, N> {
    type Placed = Parts<T, N>;
    fn place(self, at: &impl Places<T>) -> Result<Parts<T, N>, Unplaced> {
        let placed = self.0.placed(MaybeDst::new(None), |dst| dst.place(at))?;
        Ok(Parts(placed))
    }
}

/// Up to `N` [`Arg`]s, held in the instruction.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Args<R, const N: usize> {
    regs: Few<R, N>,
    /// Bit `i` is the `i`th argument's [`Arg::moved`].
    moved: u8,
}

impl<R: Names, const N: usize> Args<R, N> {
    /// Each bit of `moved` is an argument's, so an instruction that holds
    /// more than eight does not compile.
    const FITS: () = assert!(N <= 8);

    /// `of`, or `None` when there is no room for it here.
    pub(crate) fn new(of: &[Arg<R>]) -> Option<Self> {
        let () = Self::FITS;
        let regs: Vec<R> = of.iter().map(|a| a.reg).collect();
        let regs = Few::new(&regs, R::UNUSED)?;
        // What is not there is as if it were taken, so a count changes where a bit is not set.
        let moved = of.iter().rev();
        let moved = moved.fold(u8::MAX, |bits, a| bits << 1 | u8::from(a.moved));
        Some(Args { regs, moved })
    }
}

impl<R: Copy> Args<R, 2> {
    /// The two registers, with what stands for one that is not there.
    #[inline(always)]
    pub(crate) fn both(&self) -> [R; 2] {
        self.regs.regs
    }

    /// How many of them are there.
    #[inline(always)]
    pub(crate) fn count(&self) -> u8 {
        self.regs.n
    }
}

impl<R: Copy, const N: usize> Args<R, N> {
    /// Whether each is moved.
    #[inline(always)]
    pub(crate) fn all_moved(&self) -> bool {
        self.moved == u8::MAX
    }

    /// The registers, when there are `K` of them and the instruction takes each.
    pub(super) fn taken<const K: usize>(&self) -> Option<[Taken<R>; K]> {
        let regs: &[R; K] = self.regs.regs().try_into().ok()?;
        self.iter().all(|a| a.moved).then(|| regs.map(Taken))
    }

    pub(crate) fn len(&self) -> usize {
        self.regs.regs().len()
    }

    #[inline(always)]
    pub(crate) fn iter(&self) -> impl ExactSizeIterator<Item = Arg<R>> {
        each_arg(self.regs.regs(), self.moved)
    }
}

/// Each of `regs`, the first with the lowest bit of `moved`.
#[inline(always)]
fn each_arg<R: Copy>(regs: &[R], mut moved: u8) -> impl ExactSizeIterator<Item = Arg<R>> {
    regs.iter().map(move |reg| {
        let arg = Arg {
            reg: *reg,
            moved: moved & 1 == 1,
        };
        moved >>= 1;
        arg
    })
}

impl<R: Names, const N: usize> Part<R> for Args<R, N> {
    fn operands(self, _: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        for a in self.iter() {
            f(a.reg, Role::Pass { moved: a.moved });
        }
    }
}

impl<T: Names, const N: usize> Place<T> for Args<VReg, N> {
    type Placed = Args<T, N>;
    fn place(self, at: &impl Places<T>) -> Result<Args<T, N>, Unplaced> {
        Ok(Args {
            regs: self.regs.place(at)?,
            moved: self.moved,
        })
    }
}

/// Up to `N` registers, held in the instruction, which puts them together or reads them. It
/// may hand the first on, and only looks at the others.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Joins<R, const N: usize> {
    regs: Few<R, N>,
    first: First,
}

/// What a join does with its first register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum First {
    Looks,
    Takes,
}

impl<R: Names, const N: usize> Joins<R, N> {
    /// `of`, which it only looks at, or `None` when there is no room for it here.
    pub(crate) fn looking(of: &[R]) -> Option<Self> {
        let regs = Few::new(of, R::UNUSED)?;
        let first = First::Looks;
        Some(Joins { regs, first })
    }

    /// [`Self::looking`], of which it takes the first.
    pub(crate) fn taking(of: &[R]) -> Option<Self> {
        let regs = Few::new(of, R::UNUSED)?;
        let first = First::Takes;
        Some(Joins { regs, first })
    }
}

impl<R: Copy, const N: usize> Joins<R, N> {
    #[inline(always)]
    pub(crate) fn regs(&self) -> &[R] {
        self.regs.regs()
    }

    /// The first, when it takes it.
    #[inline(always)]
    pub(crate) fn taken(&self) -> Option<Taken<R>> {
        match self.first {
            First::Takes => self.regs().first().copied().map(Taken),
            First::Looks => None,
        }
    }
}

impl<R: Names, const N: usize> Part<R> for Joins<R, N> {
    fn operands(self, _: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        let mut role = match self.first {
            First::Looks => Role::Look,
            First::Takes => Role::Take,
        };
        for reg in self.regs() {
            f(*reg, role);
            role = Role::Look;
        }
    }
}

impl<T: Names, const N: usize> Place<T> for Joins<VReg, N> {
    type Placed = Joins<T, N>;
    fn place(self, at: &impl Places<T>) -> Result<Joins<T, N>, Unplaced> {
        Ok(Joins {
            regs: self.regs.place(at)?,
            first: self.first,
        })
    }
}

/// A constructor that an instruction updates, and what `N` of its fields are
/// set to.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Sets<R, const N: usize> {
    base: R,
    /// Bit 0 is the base's [`Arg::moved`], and bit `i + 1` is value `i`'s.
    moved: u8,
    pub(crate) layout: Layout,
    /// Which field each of the values is for, in order.
    pub(crate) at: [u8; N],
    values: [R; N],
}

impl<R: Names, const N: usize> Sets<R, N> {
    /// `sets` of `base`, when there are `N` of them and the instruction can name
    /// their fields.
    pub(crate) fn new(base: Arg<R>, layout: Layout, sets: &[Assign<R>]) -> Option<Self> {
        let () = Self::FITS;
        let sets: &[Assign<R>; N] = sets.try_into().ok()?;
        let (mut at, mut values) = ([0; N], [R::UNUSED; N]);
        let (mut moved, mut bit) = (u8::from(base.moved), 1u8);
        for ((at, value), set) in at.iter_mut().zip(&mut values).zip(sets) {
            *at = u8::try_from(set.field).ok()?;
            *value = set.value.reg;
            bit = bit.wrapping_shl(1);
            if set.value.moved {
                moved |= bit;
            }
        }
        let base = base.reg;
        (!layout.is_long()).then_some(Sets {
            base,
            moved,
            layout,
            at,
            values,
        })
    }

    const FITS: () = assert!(N < 8);
}

impl<R: Copy, const N: usize> Sets<R, N> {
    /// Every operand, when the instruction takes them all.
    #[inline(always)]
    pub(crate) fn taken(&self) -> Option<(Taken<R>, [Taken<R>; N])> {
        let all = (1u8 << N << 1).wrapping_sub(1);
        (self.moved == all).then(|| (Taken(self.base), self.values.map(Taken)))
    }

    #[inline(always)]
    pub(crate) fn base(&self) -> Arg<R> {
        Arg {
            reg: self.base,
            moved: self.moved & 1 == 1,
        }
    }

    /// Each field, with what it is set to.
    #[inline(always)]
    pub(crate) fn each(&self) -> impl Iterator<Item = (u8, Arg<R>)> + Clone {
        let moved = self.moved;
        let fields = self
            .at
            .iter()
            .zip(&self.values)
            .zip([1u8, 2, 3, 4, 5, 6, 7]);
        fields.map(move |((at, reg), bit)| {
            let moved = moved >> bit & 1 == 1;
            (*at, Arg { reg: *reg, moved })
        })
    }

    /// The registers of the values.
    #[inline(always)]
    pub(crate) fn values(&self) -> [R; N] {
        self.values
    }
}

impl<R: Names, const N: usize> Part<R> for Sets<R, N> {
    fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        self.base().operands(lists, f);
        for (_, value) in self.each() {
            value.operands(lists, f);
        }
    }
}

impl<T: Names, const N: usize> Place<T> for Sets<VReg, N> {
    type Placed = Sets<T, N>;
    fn place(self, at: &impl Places<T>) -> Result<Sets<T, N>, Unplaced> {
        Ok(Sets {
            base: at.reg(self.base)?,
            moved: self.moved,
            layout: self.layout,
            at: self.at,
            values: place_each(self.values, at)?,
        })
    }
}

/// The operands an instruction hands to a new cell, in order.
pub(crate) trait Hands {
    fn hands(&self) -> impl ExactSizeIterator<Item = Arg<Reg>>;
}

impl<const N: usize> Hands for [Taken<Reg>; N] {
    #[inline(always)]
    fn hands(&self) -> impl ExactSizeIterator<Item = Arg<Reg>> {
        self.iter().map(|r| Arg {
            reg: r.0,
            moved: true,
        })
    }
}

impl<const N: usize> Hands for Args<Reg, N> {
    #[inline(always)]
    fn hands(&self) -> impl ExactSizeIterator<Item = Arg<Reg>> {
        self.iter()
    }
}

impl Hands for [Arg<Reg>] {
    #[inline(always)]
    fn hands(&self) -> impl ExactSizeIterator<Item = Arg<Reg>> {
        self.iter().copied()
    }
}

/// A list of [`Arg`]s kept beside the code.
#[derive(Debug, Clone, Copy)]
pub(crate) struct ArgList(pub(crate) u32);

impl ArgList {
    pub(crate) fn args<R: Names>(self, lists: &Lists<R>) -> &[Arg<R>] {
        lists.args(self.0)
    }
}

impl<R: Names> Part<R> for ArgList {
    fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        for a in self.args(lists) {
            a.operands(lists, f);
        }
    }
}

impl<T: Names> Place<T> for ArgList {
    type Placed = ArgList;
    fn place(self, at: &impl Places<T>) -> Result<ArgList, Unplaced> {
        at.arg_list(self.0).map(ArgList)
    }
}

/// The registers the fields of a constructor go to, in order, in a list kept
/// beside the code.
#[derive(Debug, Clone, Copy)]
pub(crate) struct DstList(pub(crate) u32);

impl DstList {
    pub(crate) fn dsts<R: Names>(self, lists: &Lists<R>) -> &[MaybeDst<R>] {
        lists.dsts.get(self.0 as usize).map_or(&[], |l| l)
    }
}

impl<R: Names> Part<R> for DstList {
    fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        for dst in self.dsts(lists) {
            dst.operands(lists, f);
        }
    }
}

impl<T: Names> Place<T> for DstList {
    type Placed = DstList;
    fn place(self, at: &impl Places<T>) -> Result<DstList, Unplaced> {
        at.dst_list(self.0).map(DstList)
    }
}

/// The registers that elements of an array go to, up to `N` of them in order, and the one for the
/// array of what is behind them. Each is written unless the instruction jumps, and any may be none.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Hits<R, const N: usize> {
    elements: Few<MaybeHit<R>, N>,
    tail: MaybeHit<R>,
}

impl<R: Names, const N: usize> Hits<R, N> {
    /// `of` and `tail`, or `None` when there is no room for them here.
    pub(crate) fn new(of: &[MaybeHit<R>], tail: MaybeHit<R>) -> Option<Self> {
        let elements = Few::new(of, MaybeHit::new(None))?;
        Some(Hits { elements, tail })
    }

    #[inline(always)]
    pub(crate) fn tail(&self) -> MaybeHit<R> {
        self.tail
    }

    #[inline(always)]
    pub(crate) fn elements(&self) -> impl ExactSizeIterator<Item = MaybeHit<R>> + Clone + '_ {
        self.elements.regs().iter().copied()
    }
}

impl<R: Names, const N: usize> Part<R> for Hits<R, N> {
    fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        let all = self.elements().chain([self.tail]);
        all.for_each(|hit| hit.operands(lists, f));
    }
}

impl<T: Names, const N: usize> Place<T> for Hits<VReg, N> {
    type Placed = Hits<T, N>;
    fn place(self, at: &impl Places<T>) -> Result<Hits<T, N>, Unplaced> {
        Ok(Hits {
            elements: self
                .elements
                .placed(MaybeHit::new(None), |hit| hit.place(at))?,
            tail: self.tail.place(at)?,
        })
    }
}

/// The registers that the elements of an array go to.
pub(crate) trait Elements {
    fn each(&self) -> impl ExactSizeIterator<Item = MaybeHit<Reg>> + Clone + '_;
}

impl Elements for [MaybeHit<Reg>] {
    #[inline(always)]
    fn each(&self) -> impl ExactSizeIterator<Item = MaybeHit<Reg>> + Clone + '_ {
        self.iter().copied()
    }
}

impl<const N: usize> Elements for Hits<Reg, N> {
    #[inline(always)]
    fn each(&self) -> impl ExactSizeIterator<Item = MaybeHit<Reg>> + Clone + '_ {
        self.elements()
    }
}

/// How many elements an array is to have.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Length {
    pub(crate) len: u32,
    /// Whether it may have more.
    pub(crate) more: bool,
}

/// The length that an array is to have, and the first of its elements that an
/// instruction reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Split {
    pub(crate) length: Length,
    pub(crate) from: u32,
}

/// A [`Split`] that an instruction can hold.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Near {
    len: u8,
    more: bool,
    from: u8,
}

impl Near {
    pub(crate) fn new(split: Split) -> Option<Near> {
        Some(Near {
            len: u8::try_from(split.length.len).ok()?,
            more: split.length.more,
            from: u8::try_from(split.from).ok()?,
        })
    }

    #[inline(always)]
    pub(crate) fn split(self) -> Split {
        let length = Length {
            len: u32::from(self.len),
            more: self.more,
        };
        Split {
            length,
            from: u32::from(self.from),
        }
    }
}

/// A [`Split`] and the registers that the elements go to.
#[derive(Debug, Clone)]
pub(crate) struct SplitWide<R> {
    pub(crate) split: Split,
    pub(crate) elements: Box<[MaybeHit<R>]>,
}

/// The same, kept beside the code.
#[derive(Debug, Clone, Copy)]
pub(crate) struct HitList(pub(crate) u32);

impl HitList {
    pub(crate) fn of<R: Names>(self, lists: &Lists<R>) -> Option<&SplitWide<R>> {
        lists.splits.get(self.0 as usize)
    }
}

impl<R: Names> Part<R> for HitList {
    fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        let elements = self.of(lists).into_iter().flat_map(|s| s.elements.iter());
        elements.for_each(|hit| hit.operands(lists, f));
    }
}

impl<T: Names> Place<T> for HitList {
    type Placed = HitList;
    fn place(self, at: &impl Places<T>) -> Result<HitList, Unplaced> {
        at.split_list(self.0).map(HitList)
    }
}

/// A field of a constructor, and what it is set to.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Assign<R> {
    pub(crate) field: u16,
    pub(crate) value: Arg<R>,
}

/// The fields that an instruction sets, in order, in a list kept beside the
/// code.
#[derive(Debug, Clone, Copy)]
pub(crate) struct AssignList(pub(crate) u32);

impl AssignList {
    pub(crate) fn sets<R: Names>(self, lists: &Lists<R>) -> &[Assign<R>] {
        lists.sets.get(self.0 as usize).map_or(&[], |l| l)
    }
}

impl<R: Names> Part<R> for AssignList {
    fn operands(self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
        for set in self.sets(lists) {
            set.value.operands(lists, f);
        }
    }
}

impl<T: Names> Place<T> for AssignList {
    type Placed = AssignList;
    fn place(self, at: &impl Places<T>) -> Result<AssignList, Unplaced> {
        at.set_list(self.0).map(AssignList)
    }
}

/// Where an [`Ins::Switch`] or an [`Ins::SwitchInt`] continues, which is a run of
/// [`Lists::tables`] with at least one entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Table {
    /// The last entry, as how far it is past the first.
    pub(crate) last: u16,
    /// Where in there the first is.
    pub(crate) first: u32,
}

impl Table {
    /// Where entry `i` is in [`Lists::tables`].
    #[inline(always)]
    fn place(self, i: usize) -> usize {
        // Both are far from the end of what a place can be, so the sum is exact.
        (self.first as usize).wrapping_add(i)
    }

    /// Entry `i`, of the program's `tables`.
    #[inline(always)]
    pub(crate) fn at(self, i: u16, tables: &[Pc]) -> Option<Pc> {
        match i <= self.last {
            true => tables.get(self.place(usize::from(i))).copied(),
            false => None,
        }
    }

    pub(crate) fn of<R: Names>(self, lists: &Lists<R>) -> &[R::To] {
        let first = self.first as usize;
        let last = first.saturating_add(usize::from(self.last));
        lists.tables.get(first..=last).unwrap_or_default()
    }
}

impl<R: Names> Part<R> for Table {
    fn targets(self, lists: &Lists<R>, f: &mut impl FnMut(R::To)) {
        self.of(lists).iter().for_each(|to| f(*to));
    }
}

impl<T: Names> Place<T> for Table {
    type Placed = Table;
    fn place(self, at: &impl Places<T>) -> Result<Table, Unplaced> {
        at.table(self)
    }
}

/// A table for the Ints from `first` on. Its last entry is for every other value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct IntTable {
    pub(crate) table: Table,
    pub(crate) first: i32,
}

impl IntTable {
    /// The entry for `n`. What is no small Int has the last one, as it is further from every
    /// `first` than a table is long.
    #[inline(always)]
    pub(crate) fn at(self, n: Value, tables: &[Pc]) -> Option<Pc> {
        let first = i64::from(self.first).cast_unsigned();
        let past = n.past_zero().wrapping_sub(first);
        let i = past.min(u64::from(self.table.last));
        let i = usize::try_from(i).unwrap_or(usize::MAX);
        tables.get(self.table.place(i)).copied()
    }

    /// The last entry.
    pub(crate) fn other(self, tables: &[Pc]) -> Option<Pc> {
        self.table.at(self.table.last, tables)
    }
}

impl<R: Names> Part<R> for IntTable {
    fn targets(self, lists: &Lists<R>, f: &mut impl FnMut(R::To)) {
        self.table.targets(lists, f);
    }
}

impl<T: Names> Place<T> for IntTable {
    type Placed = IntTable;
    fn place(self, at: &impl Places<T>) -> Result<IntTable, Unplaced> {
        let table = at.table(self.table)?;
        Ok(IntTable { table, ..self })
    }
}

/// Where an [`Ins::SwitchIntFar`] continues for each Int that has a place of its own,
/// in order, in a list kept beside the code.
#[derive(Debug, Clone, Copy)]
pub(crate) struct PlaceList(pub(crate) u32);

impl PlaceList {
    pub(crate) fn places<R: Names>(self, lists: &Lists<R>) -> &[(i64, R::To)] {
        lists.places.get(self.0 as usize).map_or(&[], |l| l)
    }
}

impl<R: Names> Part<R> for PlaceList {
    fn targets(self, lists: &Lists<R>, f: &mut impl FnMut(R::To)) {
        self.places(lists).iter().for_each(|(_, to)| f(*to));
    }
}

impl<T: Names> Place<T> for PlaceList {
    type Placed = PlaceList;
    fn place(self, at: &impl Places<T>) -> Result<PlaceList, Unplaced> {
        at.place_list(self.0).map(PlaceList)
    }
}

/// Some Ints, from the least to the greatest, and where each goes.
type PlacesByInt<To> = Box<[(i64, To)]>;

/// The operands of the instructions that have too many to hold. An instruction
/// is given its place only when the list it names is here ([`super::emit`]).
#[derive(Debug)]
pub(crate) struct Lists<R: Names> {
    pub(crate) regs: Vec<Box<[R]>>,
    pub(crate) args: Vec<Box<[Arg<R>]>>,
    pub(crate) calls: Vec<Box<[CallArg<R>]>>,
    pub(crate) dsts: Vec<Box<[MaybeDst<R>]>>,
    pub(crate) sets: Vec<Box<[Assign<R>]>>,
    /// Every [`Table`], one after another.
    pub(crate) tables: Vec<R::To>,
    pub(crate) places: Vec<PlacesByInt<R::To>>,
    pub(crate) splits: Vec<SplitWide<R>>,
    /// The sets of registers that tail calls of function values give up, each once. They have
    /// none before the values have registers.
    pub(crate) gone: Vec<Box<[Reg]>>,
}

impl<R: Names> Default for Lists<R> {
    fn default() -> Self {
        Lists {
            regs: Vec::new(),
            args: Vec::new(),
            calls: Vec::new(),
            dsts: Vec::new(),
            sets: Vec::new(),
            tables: Vec::new(),
            places: Vec::new(),
            splits: Vec::new(),
            gone: Vec::new(),
        }
    }
}

impl<R: Names> Lists<R> {
    fn regs(&self, i: u32) -> &[R] {
        self.regs.get(i as usize).map_or(&[], |l| l)
    }

    fn args(&self, i: u32) -> &[Arg<R>] {
        self.args.get(i as usize).map_or(&[], |l| l)
    }
}

/// Whether a newline is printed too.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Newline(pub(crate) bool);

/// Why an [`Ins::Bad`] stops the run, by its number in `Code::whys`.
#[derive(Debug, Clone, Copy)]
pub(crate) struct WhyId(pub(crate) u32);

/// A block a counted run counts, by its number in `Counted::blocks`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct BlockId(pub(crate) u32);

/// A binary operation, one per Core IR binary `PrimOp` and [`BitsOp::Append`], with its
/// arguments in the `PrimOp`'s order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BitsOp {
    /// `<<v:size(b)>>` of an Int, which is its low `b` bits.
    FromInt,
    /// `<<v:size(b)>>` of a binary, which is its first `b` bits.
    Take,
    /// `<<s:utf8>>`, which is a string's bytes.
    FromString,
    /// A literal's segments, joined.
    Concat,
    /// The same of two, or of more that takes its first. It is the only one that may, and then
    /// the others go behind that in its cell if nothing else holds it and there is room. One of
    /// too many for [`Joins`] takes nothing.
    Append,
    /// A binary with an Int's low bits behind it, as many as the third says. It may take the binary, as
    /// [`BitsOp::Append`] may.
    AppendInt,
    BitSize,
    /// `len` bits from bit `at`, shared, for a pattern.
    View,
    /// Whether the binary holds a prefix at bit `at`, for a pattern.
    MatchPrefix,
    /// The code point at bit `at` and how many bits it took, for a pattern.
    ReadUtf8,
    /// `width` bits from bit `at` as an unsigned Int, for a pattern.
    ReadInt,
}

/// Which field of a constructor, or element of a tuple, is read: its number, and the word that it
/// is in, for the quick way to it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct FieldAt {
    word: CellWord,
    index: u16,
}

impl FieldAt {
    pub(crate) fn new(index: u16) -> FieldAt {
        let word = CellWord::of_value(index.into());
        FieldAt { word, index }
    }

    #[inline(always)]
    pub(crate) fn word(&self) -> CellWord {
        self.word
    }

    pub(crate) fn index(self) -> u16 {
        self.index
    }
}

/// The same of a closure's captures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct CaptureAt {
    word: CellWord,
    index: u32,
}

impl CaptureAt {
    pub(crate) fn new(index: u32) -> CaptureAt {
        let word = CellWord::of_capture(index);
        CaptureAt { word, index }
    }

    #[inline(always)]
    pub(crate) fn word(&self) -> CellWord {
        self.word
    }

    pub(crate) fn index(self) -> u32 {
        self.index
    }
}

/// The fields that name no register and no place in the code.
macro_rules! plain {
    ($($ty:ty),* $(,)?) => {$(
        impl<R: Names> Part<R> for $ty {}

        impl<T: Names> Place<T> for $ty {
            type Placed = $ty;
            fn place(self, _: &impl Places<T>) -> Result<$ty, Unplaced> {
                Ok(self)
            }
        }
    )*};
}

plain! {
    Newline, u16, u32, i64, f64, Value, SmallInt, IntWord, IntCase, Amount, Float, Tag, Ctor, Layout, ReadyCtor, Unshared, Lit, WhyId,
    BlockId, BitsOp, End, Length, Near, Makes, NumOp, Intrinsic, FuncIdx, ConstId, GlobalSlot,
    Slot, Leaves, FieldAt, CaptureAt,
}
