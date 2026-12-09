//! The instruction the loader makes and the interpreter runs.
//!
//! There is one enum, [`Ins`], for both. The loader works on `Ins<VReg>`, in
//! which a register is a value's own number, a jump names a label and a call
//! names a function. The interpreter runs `Ins<Reg>`, in which a register is a
//! place in the frame, and a jump and a call name an instruction. Giving the
//! values registers turns one into the other ([`Place`]).
//!
//! Each field's type says what the instruction does with it. A [`Dst`] is
//! written, a [`Src`] is only looked at, and a [`Taken`] is taken from. Where a value ends
//! at an instruction that has no other use for it, the field says so: an
//! [`IntSrc`] that ends where it is looked at, and an [`Over`] or an [`AnyDst`] that is written
//! over what ends there. So there
//! is one list of the registers an instruction names and of what happens to
//! each, which is the fields themselves ([`Ins::operands`]). Liveness, register
//! allocation and the listing all read it. The interpreter has a method for
//! each of these types (`exec.rs`). A handler that looks at a register before
//! it takes or shares it reads the number inside.
//!
//! An instruction is 16 bytes. Operands sit in it, and the few forms whose
//! operands may not fit have a second instruction with `Wide` at the end of
//! its name, whose operands are a list kept beside the code ([`Lists`]).

use scarlet_ir::core_ir::{ConstId, FuncIdx, GlobalSlot};
use scarlet_ir::intrinsic::Intrinsic;

use super::regset::RegSet;
use crate::array::End;
use crate::frozen::Lit;
use crate::heap::{Ctor, Layout, ReadyCtor, Unshared};
use crate::ops::NumOp;
use crate::value::{Amount, Float, IntCase, IntWord, SmallInt, Tag, Value};

mod fields;

pub(crate) use fields::{
    AnyDst, AnyHit, Arg, ArgList, Args, Assign, AssignList, Back, BitsOp, BlockId, CallArg,
    CallArgs, CallList, CaptureAt, Dead, DeadList, Dst, DstList, Elements, EntryPc, FieldAt,
    Fields, Gone, GoneList, Hands, Hit, HitList, Hits, How, IntSrc, IntTable, Joins, Leaves,
    Length, Lists, LookList, Looks, MaybeAnyHit, MaybeDst, MaybeHit, Names, Near, Newline, On,
    Over, Part, Parts, Pc, Place, PlaceList, Places, Reg, Role, Room, Sets, Shared, Slot, Split,
    SplitWide, Src, Table, Taken, TakenList, Takens, Uncounted, Uncounted4, Unplaced, VReg, WhyId,
};
pub(super) use fields::{Callee, Label, OwnBack, OwnEntry, OwnRoom, RetGives, TailGives};

/// Declares [`Ins`] and everything that is one case for each of its kinds. An
/// instruction is added to [`each_instruction`] and to the interpreter's `match`, and nowhere
/// else. One marked `ends` is never followed by the instruction after it.
macro_rules! instructions {
    (@falls) => { true };
    (@falls ends) => { false };
    ($(
        $(#[$doc:meta])* $name:ident $({ $($field:ident: $ty:ty),* $(,)? })? $(=> $end:ident)?
    ),* $(,)?) => {
        /// One instruction. Its fields are in the order its handler reads
        /// them, after the registers it writes.
        #[derive(Debug, Clone, Copy)]
        pub(crate) enum Ins<R: Names> {
            $($(#[$doc])* $name $({ $($field: $ty),* })?),*
        }

        /// Which kind of instruction an [`Ins`] is, without its operands. The
        /// listing names an instruction by it and a counted run counts by it,
        /// so the two use the same words.
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub(crate) enum Op {
            $($name),*
        }

        impl Op {
            /// Every kind, in the order they are declared, which is also each
            /// one's number.
            pub(crate) const ALL: &[Op] = &[$(Op::$name),*];

            pub(crate) fn name(self) -> &'static str {
                match self {
                    $(Op::$name => stringify!($name)),*
                }
            }
        }

        impl<R: Names> Ins<R> {
            pub(crate) fn op(&self) -> Op {
                match self {
                    $(Ins::$name { .. } => Op::$name),*
                }
            }

            /// Whether the next instruction may run after this one.
            pub(crate) fn falls_through(&self) -> bool {
                match self {
                    $(Ins::$name { .. } => instructions!(@falls $($end)?)),*
                }
            }

            /// Call `f` with every register the instruction names and what it
            /// does with it. The registers it reads come in the order it
            /// reads them, after the ones it writes.
            pub(crate) fn operands(&self, lists: &Lists<R>, f: &mut impl FnMut(R, Role)) {
                match *self {
                    $(Ins::$name $({ $($field),* })? => {
                        $($($field.operands(lists, f);)*)?
                    })*
                }
            }

            /// Have its write of `r` give up what is there. `false` when there is none that can.
            fn write_over(&mut self, r: R) -> bool {
                match self {
                    $(Ins::$name $({ $($field),* })? => {
                        false $($(| Part::<R>::write_over($field, r))*)?
                    })*
                }
            }

            /// Call `f` with each Int it looks at that has a bit for where it ends.
            pub(super) fn int_sources(&mut self, f: &mut impl FnMut(&mut IntSrc<R>)) {
                match self {
                    $(Ins::$name $({ $($field),* })? => {
                        $($(Part::<R>::int_sources($field, f);)*)?
                    })*
                }
            }

            /// Call `f` with each place the instruction may continue at instead of
            /// at the next one, as often as it is named.
            pub(crate) fn targets(&self, lists: &Lists<R>, f: &mut impl FnMut(R::To)) {
                match *self {
                    $(Ins::$name $({ $($field),* })? => {
                        $($(Part::<R>::targets($field, lists, f);)*)?
                    })*
                }
            }
        }

        impl Ins<VReg> {
            /// The instruction with everything it names in its place.
            pub(crate) fn place<T: Names>(&self, at: &impl Places<T>) -> Result<Ins<T>, Unplaced> {
                Ok(match *self {
                    $(Ins::$name $({ $($field),* })? => {
                        Ins::$name $({ $($field: $field.place(at)?),* })?
                    })*
                })
            }
        }

        impl Ins<Reg> {
            /// Add each field to `line`, for the listing.
            pub(crate) fn show(&self, line: &mut crate::listing::Line<'_>) {
                use crate::listing::Show;
                match *self {
                    $(Ins::$name $({ $($field),* })? => {
                        $($($field.show(line);)*)?
                    })*
                }
            }
        }
    };
}

// The one list of the instructions. `each_instruction!(then)` hands it to the macro `then`, which
// is the one above, and the tests', which reach into every field.
macro_rules! each_instruction {($then:ident) => {$then! {
    /// The end of a run, and no function's. The first frame returns here, and
    /// the run's result is in `src`.
    Halt { src: Taken<R> } => ends,
    /// Count one more run of basic block `block`. Only a counted load has
    /// these, one at the head of each block ([`super::emit`]).
    Count { block: BlockId },
    /// Check the whole heap ([`Heap::audit`](crate::heap::Heap::audit)). Only
    /// an audited load has these, one in front of every instruction.
    Audit,
    /// Check that what `src` holds is what `may` says it may be. Only an
    /// audited load has these, after an instruction that writes a value whose
    /// type says something of it, and where a function starts.
    AuditMade { src: Src<R>, may: Makes },
    /// A value that is no cell of the heap, as the program's strings and binaries
    /// are not ([`crate::frozen`]).
    Const { dst: Dst<R>, value: Value },
    /// The same over what ends there.
    ConstOver { dst: Over<R>, value: Value },
    /// A binary operation ([`BitsOp`]).
    Bits { dst: AnyDst<R>, op: BitsOp, args: Joins<R, 8> },
    BitsWide { dst: AnyDst<R>, op: BitsOp, args: LookList },
    /// The big int `n`, for a constant past a small Int's range. Its cell is
    /// made the first time the constant is asked for and kept.
    BigInt { dst: Dst<R>, n: i64, id: ConstId },
    /// `dst` gets what `src` holds.
    Move { dst: Dst<R>, src: Arg<R> },
    /// The same over what ends there.
    MoveOver { dst: Over<R>, src: Arg<R> },
    /// Each of `dsts` gets what its `srcs` held before any of them is written.
    /// So a register may be among both, and two that trade places are one
    /// `Move2`. Only the moves of a tail call are these ([`super::moves`]).
    Move2 { dsts: [Dst<R>; 2], srcs: [Taken<R>; 2] },
    Move3 { dsts: [Dst<R>; 3], srcs: [Taken<R>; 3] },
    GetGlobal { dst: Dst<R>, slot: GlobalSlot },
    SetGlobal { slot: GlobalSlot, src: Arg<R> },
    // Each operator on two Ints is an instruction of its own, and so is each
    // on two Floats but `==` and `!=`, which are the ones for any two values
    // ([`Ins::Equal`]). So the one jump that finds an instruction finds its
    // operator too. A name with a `K` at its end holds the second operand,
    // for a constant the program spells there, and one with an `R` before the
    // operator holds the first. Not every operator has one of each. `>` and
    // `>=` of two registers are `<` and `<=` with the registers swapped. A
    // comparison gives a Bool.
    IntAdd { dst: Dst<R>, a: IntSrc<R>, b: IntSrc<R> },
    IntSub { dst: Dst<R>, a: IntSrc<R>, b: IntSrc<R> },
    IntMul { dst: Dst<R>, a: IntSrc<R>, b: IntSrc<R> },
    IntDiv { dst: Dst<R>, a: IntSrc<R>, b: IntSrc<R> },
    IntRem { dst: Dst<R>, a: IntSrc<R>, b: IntSrc<R> },
    IntAddK { dst: Dst<R>, a: IntSrc<R>, k: Amount },
    IntSubK { dst: Dst<R>, a: IntSrc<R>, k: Amount },
    IntMulK { dst: Dst<R>, a: IntSrc<R>, k: SmallInt },
    IntDivK { dst: Dst<R>, a: IntSrc<R>, k: SmallInt },
    IntRemK { dst: Dst<R>, a: IntSrc<R>, k: SmallInt },
    IntRSubK { dst: Dst<R>, k: SmallInt, a: IntSrc<R> },
    IntEq { dst: Dst<R>, a: IntSrc<R>, b: IntSrc<R> },
    IntNe { dst: Dst<R>, a: IntSrc<R>, b: IntSrc<R> },
    IntLt { dst: Dst<R>, a: IntSrc<R>, b: IntSrc<R> },
    IntLe { dst: Dst<R>, a: IntSrc<R>, b: IntSrc<R> },
    IntEqK { dst: Dst<R>, a: IntSrc<R>, k: IntWord },
    IntNeK { dst: Dst<R>, a: IntSrc<R>, k: IntWord },
    IntLtK { dst: Dst<R>, a: IntSrc<R>, k: IntWord },
    IntLeK { dst: Dst<R>, a: IntSrc<R>, k: IntWord },
    IntGtK { dst: Dst<R>, a: IntSrc<R>, k: IntWord },
    IntGeK { dst: Dst<R>, a: IntSrc<R>, k: IntWord },
    IntNeg { dst: Dst<R>, a: IntSrc<R> },
    FloatAdd { dst: Dst<R>, a: Src<R>, b: Src<R> },
    FloatSub { dst: Dst<R>, a: Src<R>, b: Src<R> },
    FloatMul { dst: Dst<R>, a: Src<R>, b: Src<R> },
    FloatDiv { dst: Dst<R>, a: Src<R>, b: Src<R> },
    FloatRem { dst: Dst<R>, a: Src<R>, b: Src<R> },
    FloatAddK { dst: Dst<R>, a: Src<R>, k: Float },
    FloatSubK { dst: Dst<R>, a: Src<R>, k: Float },
    FloatMulK { dst: Dst<R>, a: Src<R>, k: Float },
    FloatDivK { dst: Dst<R>, a: Src<R>, k: Float },
    FloatRSubK { dst: Dst<R>, k: Float, a: Src<R> },
    FloatRDivK { dst: Dst<R>, k: Float, a: Src<R> },
    FloatLt { dst: Dst<R>, a: Src<R>, b: Src<R> },
    FloatLe { dst: Dst<R>, a: Src<R>, b: Src<R> },
    FloatLtK { dst: Dst<R>, a: Src<R>, k: Float },
    FloatLeK { dst: Dst<R>, a: Src<R>, k: Float },
    FloatGtK { dst: Dst<R>, a: Src<R>, k: Float },
    FloatGeK { dst: Dst<R>, a: Src<R>, k: Float },
    FloatNeg { dst: Dst<R>, a: Src<R> },
    /// The Float nearest the Int in `a`.
    FloatFromInt { dst: Dst<R>, a: IntSrc<R> },
    /// An operator whose operands were only known to be "a number" when the
    /// program compiled. It does Int or Float arithmetic, picked when it
    /// runs, and `+` of two strings.
    Num { dst: AnyDst<R>, op: NumOp, a: Src<R>, b: Src<R> },
    Neg { dst: AnyDst<R>, a: Src<R> },
    /// Write what `a` shows to the output, and a newline after it if
    /// `newline`.
    Print { dst: AnyDst<R>, a: Src<R>, newline: Newline },
    /// The text `${a}` shows. A string shows as itself.
    ToString { dst: AnyDst<R>, a: Shared<R> },
    /// Every string in `parts`, joined in order. When it takes the first of two, the other
    /// goes behind it in its cell if nothing else holds that and it has room there.
    Concat { dst: AnyDst<R>, parts: Joins<R, 8> },
    ConcatWide { dst: AnyDst<R>, parts: LookList },
    /// A new cell for constructor `ctor`, holding `fields`. A constructor with
    /// no fields needs no cell, so it is an [`Ins::Const`] instead. One with a
    /// number at its end has that many fields and takes each of them, so it has
    /// nothing to share ([`Ins::taking`]).
    Ctor1 { dst: Dst<R>, ctor: ReadyCtor, fields: [Taken<R>; 1] },
    Ctor2 { dst: Dst<R>, ctor: ReadyCtor, fields: [Taken<R>; 2] },
    Ctor3 { dst: Dst<R>, ctor: ReadyCtor, fields: [Taken<R>; 3] },
    Ctor4 { dst: Dst<R>, ctor: ReadyCtor, fields: [Taken<R>; 4] },
    Ctor5 { dst: Dst<R>, ctor: ReadyCtor, fields: [Taken<R>; 5] },
    Ctor6 { dst: Dst<R>, ctor: ReadyCtor, fields: [Taken<R>; 6] },
    Ctor7 { dst: Dst<R>, ctor: Ctor, fields: [Taken<R>; 7] },
    Ctor8 { dst: Dst<R>, ctor: Ctor, fields: [Taken<R>; 8] },
    /// The same, for a constructor that shares a field.
    Ctor { dst: Dst<R>, ctor: Ctor, fields: Args<R, 8> },
    CtorWide { dst: Dst<R>, ctor: Ctor, fields: ArgList },
    /// A constructor with other values at some of its fields, as `sets` says.
    /// When it is taken and nothing else holds its cell, the values are written
    /// there. One with a number at its end sets that many fields.
    Update1 { dst: Dst<R>, sets: Sets<R, 1> },
    Update2 { dst: Dst<R>, sets: Sets<R, 2> },
    Update3 { dst: Dst<R>, sets: Sets<R, 3> },
    /// The same, of the constructor in `base`, laid out as `layout` says, for
    /// more fields and for a long constructor.
    UpdateWide { dst: Dst<R>, base: Arg<R>, layout: Layout, sets: AssignList },
    /// Take the constructor or the tuple in `src` apart. `src` gives up its reference to the
    /// cell, and each field goes to its register with a reference of its own.
    /// When `src` held the only one, the fields' references move and the cell
    /// is freed. It is as `like` says, as the test in front found or its type says.
    /// One with a number at its end has that many fields.
    Open1 { dsts: [Dst<R>; 1], src: Taken<R>, like: Unshared },
    Open2 { dsts: [Dst<R>; 2], src: Taken<R>, like: Unshared },
    Open3 { dsts: [Dst<R>; 3], src: Taken<R>, like: Unshared },
    Open4 { dsts: [Dst<R>; 4], src: Taken<R>, like: Unshared },
    Open5 { dsts: [Dst<R>; 5], src: Taken<R>, like: Unshared },
    Open6 { dsts: [Dst<R>; 6], src: Taken<R>, like: Unshared },
    Open7 { dsts: [Dst<R>; 7], src: Taken<R>, like: Layout },
    Open8 { dsts: [Dst<R>; 8], src: Taken<R>, like: Layout },
    /// The same of one with fields that nothing reads. They have no register, and where the
    /// others' references move theirs are given up.
    OpenSome2 { dsts: Fields<R, 2>, src: Taken<R>, like: Unshared },
    OpenSome3 { dsts: Fields<R, 3>, src: Taken<R>, like: Unshared },
    OpenSome4 { dsts: Fields<R, 4>, src: Taken<R>, like: Unshared },
    OpenSome5 { dsts: Fields<R, 5>, src: Taken<R>, like: Unshared },
    OpenSome6 { dsts: Fields<R, 6>, src: Taken<R>, like: Unshared },
    OpenSome7 { dsts: Fields<R, 7>, src: Taken<R>, like: Layout },
    OpenSome8 { dsts: Fields<R, 8>, src: Taken<R>, like: Layout },
    OpenWide { dsts: DstList, src: Taken<R>, like: Layout },
    /// Gives up the reference in `reg` now, where the compiler says that it ends.
    Drop { reg: Dead<R> },
    /// The same for each of `regs`, which a tail call does not pass
    /// ([`super::moves`]).
    DropWide { regs: DeadList },
    /// A call to the function at `to`. `own` is this frame's size, which is
    /// how far above it the callee's frame starts. One with a number at its
    /// end has that many arguments and takes or lends each of them, so it has
    /// nothing to share ([`Ins::taking`]). In those `back` is `dst` and `own`.
    Call0 { back: R::Back, to: R::Entry },
    Call1 { back: R::Back, to: R::Entry, a: Uncounted<R> },
    Call2 { back: R::Back, to: R::Entry, a: Uncounted<R>, b: Uncounted<R> },
    Call3 {
        back: R::Back, to: R::Entry, a: Uncounted<R>, b: Uncounted<R>, c: Uncounted<R>,
    },
    /// The same, for a call that shares an argument.
    Call1Share { back: R::Back, to: R::Entry, a: CallArg<R> },
    Call2Share { back: R::Back, to: R::Entry, a: CallArg<R>, b: CallArg<R> },
    Call3Share {
        back: R::Back, to: R::Entry, a: CallArg<R>, b: CallArg<R>, c: CallArg<R>,
    },
    Call { dst: Dst<R>, own: R::Own, to: R::Entry, args: CallArgs<R> },
    CallWide { dst: Dst<R>, own: R::Own, to: R::Entry, args: CallList },
    /// A call by name to a function that gives back the parts of a tuple, each to its one of
    /// `dsts`. A part that has none there is given up ([`Ins::RetParts`]).
    CallParts { dsts: Parts<R, 4>, own: R::Own, to: R::Entry, args: CallList },
    CallPartsWide { dsts: DstList, own: R::Own, to: R::Entry, args: CallList },
    /// A call to the function running now, as the same closure. One that keeps
    /// no closure is called by name.
    CallSelf { dst: Dst<R>, own: R::Own, to: R::OwnEntry, args: Args<R, 6> },
    CallSelfWide { dst: Dst<R>, own: R::Own, to: R::OwnEntry, args: ArgList },
    /// A call to the function value in `callee`, with or without captures.
    CallValue { dst: Dst<R>, callee: Arg<R>, own: R::Own, args: Args<R, 6> },
    CallValueWide { dst: Dst<R>, callee: Arg<R>, own: R::Own, args: ArgList },
    TailCallValue { callee: Arg<R>, args: Args<R, 6>, gone: R::GoneList } => ends,
    TailCallValueWide { callee: Arg<R>, args: ArgList, gone: R::GoneList } => ends,
    /// A new closure cell running `func` over `captures`. A function with no
    /// captures needs no cell, so it is an [`Ins::Const`] instead.
    Closure { dst: Dst<R>, func: FuncIdx, captures: Args<R, 8> },
    ClosureWide { dst: Dst<R>, func: FuncIdx, captures: ArgList },
    /// Capture `at` of the closure running now.
    GetCapture { dst: Dst<R>, at: CaptureAt },
    /// The closure running now, as a value.
    GetSelf { dst: Dst<R> },
    /// The value in `src`, for the caller.
    Ret { src: Taken<R> } => ends,
    /// The same, with the registers in `gone` given up first.
    RetDrop { src: Taken<R>, gone: R::Gone } => ends,
    /// [`Ins::RetDrop`], for a function that keeps the closure it runs as, which is
    /// given up after the rest.
    RetClosure { src: Taken<R>, gone: R::Gone } => ends,
    /// The values in `srcs`, for the [`Ins::CallParts`] in front of the instruction that the frame
    /// returns to, which says where each goes. The registers in `gone` are given up first.
    RetParts { srcs: Takens<R, 4>, gone: R::Gone } => ends,
    RetPartsWide { srcs: TakenList, gone: R::Gone } => ends,
    Jump { to: R::To } => ends,
    /// Go on as the function at `to`, in this frame. Its arguments are in its
    /// parameters, and no other register holds a reference. It is how a tail call to
    /// another function ends ([`super::moves`]).
    Enter { to: R::Entry } => ends,
    /// Continue at `to` when `cond` is `False`, else at the next instruction.
    JumpIfFalse { cond: Src<R>, to: R::To },
    // Continue at `to` unless a comparison holds, for an `if` on a comparison
    // nothing else reads. Each is the comparison above with its name.
    JumpUnlessIntEq { a: IntSrc<R>, b: IntSrc<R>, to: R::To },
    JumpUnlessIntNe { a: IntSrc<R>, b: IntSrc<R>, to: R::To },
    JumpUnlessIntLt { a: IntSrc<R>, b: IntSrc<R>, to: R::To },
    JumpUnlessIntLe { a: IntSrc<R>, b: IntSrc<R>, to: R::To },
    JumpUnlessIntEqK { a: IntSrc<R>, k: IntWord, to: R::To },
    JumpUnlessIntNeK { a: IntSrc<R>, k: IntWord, to: R::To },
    JumpUnlessIntLtK { a: IntSrc<R>, k: IntWord, to: R::To },
    JumpUnlessIntLeK { a: IntSrc<R>, k: IntWord, to: R::To },
    JumpUnlessIntGtK { a: IntSrc<R>, k: IntWord, to: R::To },
    JumpUnlessIntGeK { a: IntSrc<R>, k: IntWord, to: R::To },
    JumpUnlessFloatLt { a: Src<R>, b: Src<R>, to: R::To },
    JumpUnlessFloatLe { a: Src<R>, b: Src<R>, to: R::To },
    JumpUnlessFloatLtK { a: Src<R>, k: Float, to: R::To },
    JumpUnlessFloatLeK { a: Src<R>, k: Float, to: R::To },
    JumpUnlessFloatGtK { a: Src<R>, k: Float, to: R::To },
    JumpUnlessFloatGeK { a: Src<R>, k: Float, to: R::To },
    /// The map in `map` with `key` bound to `value`. When it takes the map and nothing
    /// else holds it, the map is changed in place.
    MapSet { dst: Dst<R>, map: Arg<R>, key: Arg<R>, value: Arg<R> },
    /// What the map in `map` has for `key`. When it has nothing the run continues at
    /// `miss`.
    MapGet { dst: MaybeAnyHit<R>, map: Src<R>, key: IntSrc<R>, miss: R::To },
    /// The map in `map` without `key`, as [`Ins::MapSet`] is with one.
    MapDelete { dst: Dst<R>, map: Arg<R>, key: IntSrc<R> },
    /// Continue at `to` unless the top half of the word in `src` is `tag`,
    /// which says which variant of its type the value is. No cell is looked at.
    JumpUnlessTag { src: Src<R>, tag: Tag, to: R::To },
    /// Continue at `to` when it is. Only a loop ends in one ([`super::turn`]).
    JumpIfTag { src: Src<R>, tag: Tag, to: R::To },
    /// Continue where `table` says for the variant of its type that `src` is. No
    /// cell is looked at.
    Switch { src: Src<R>, table: Table } => ends,
    /// Continue where `table` says for the Int in `src`.
    SwitchInt { src: Src<R>, table: IntTable } => ends,
    /// Continue where `places` says for the Int in `src`, or at `to` for one that is
    /// not there.
    SwitchIntFar { src: Src<R>, places: PlaceList, to: R::To } => ends,
    /// Continue at `to` unless `src` is the Int `n`.
    JumpUnlessInt { src: IntSrc<R>, n: IntCase, to: R::To },
    /// Continue at `to` unless `src` is the Float `x`, compared as `==` does,
    /// so the two zeros match each other.
    JumpUnlessFloat { src: Src<R>, x: f64, to: R::To },
    /// Continue at `to` unless `src` is the string `text`.
    JumpUnlessStr { src: Src<R>, text: Lit, to: R::To },
    /// A new tuple holding `elements`. One with a number at its end has that
    /// many and takes each of them ([`Ins::taking`]).
    Tuple2 { dst: Dst<R>, elements: [Taken<R>; 2] },
    Tuple3 { dst: Dst<R>, elements: [Taken<R>; 3] },
    /// The same, for a tuple that shares an element.
    Tuple { dst: Dst<R>, elements: Args<R, 8> },
    TupleWide { dst: Dst<R>, elements: ArgList },
    /// A call to a `@vm` built-in the VM runs ([`super::built`]).
    Builtin { dst: AnyDst<R>, intrinsic: Intrinsic, args: Looks<R, 3> },
    /// Byte `index` of the binary in `bin`, or -1 when it has no such whole byte.
    ByteAt { dst: AnyDst<R>, bin: Src<R>, index: IntSrc<R> },
    /// How many frames there are. A tail call reuses its frame, so a million
    /// of them still count one.
    StackDepth { dst: Dst<R> },
    /// `a == b`, structurally ([`crate::eq`]).
    Equal { dst: AnyDst<R>, a: Src<R>, b: Src<R> },
    /// `a != b`.
    NotEqual { dst: AnyDst<R>, a: Src<R>, b: Src<R> },
    /// `!a`, on a Bool.
    Not { dst: Dst<R>, a: Src<R> },
    /// `start..end`, a range of Ints that stores only its two ends.
    Range { dst: Dst<R>, start: IntSrc<R>, end: IntSrc<R> },
    /// A new array of `elements`.
    Array { dst: Dst<R>, elements: Args<R, 8> },
    ArrayWide { dst: Dst<R>, elements: ArgList },
    /// How many elements the array in `src` has.
    ArrayLen { dst: AnyDst<R>, src: Src<R> },
    /// `[x, ..xs]` or `[..xs, x]`, which is the array in `src` with `item` at `end`.
    /// When it takes `src` it may change the array in place.
    ArrayPush { dst: Dst<R>, src: Arg<R>, item: Arg<R>, end: End },
    /// The same with each of `items`, in their order.
    ArrayExtend { dst: Dst<R>, src: Arg<R>, items: ArgList, end: End },
    /// The first element of the array in `src` and the array of the others. When the
    /// array has no element the run continues at `miss`, and nothing is written and
    /// nothing is taken. When it takes `src` it may change the array in place.
    ArrayUncons { head: MaybeHit<R>, tail: Hit<R>, src: Arg<R>, miss: R::To },
    /// Continue at `to` unless the array in `src` has the `length`.
    JumpUnlessLength { src: Src<R>, length: Length, to: R::To },
    /// Some elements of the array in `src`, which has the length that `split` says, and
    /// the array of what is behind those that it counts. An array of another length is
    /// a miss, as for [`Ins::ArrayUncons`].
    ArraySplit { to: Hits<R, 4>, src: Arg<R>, split: Near, miss: R::To },
    ArraySplitWide { elements: HitList, tail: MaybeHit<R>, src: Arg<R>, miss: R::To },
    /// `[..a, ..b]`. It runs again for as long as there is more to join than one step does,
    /// with what is left in `a` and `b`. Either may change in place.
    ArrayJoin { dst: Dst<R>, a: Taken<R>, b: Taken<R> },
    /// Element `index` of the array in `src`. When the array has no such index the run
    /// continues at `miss`.
    ArrayGet { dst: MaybeAnyHit<R>, src: Src<R>, index: IntSrc<R>, miss: R::To },
    /// The elements of the array in `src` from `start` up to `end`. When that range is
    /// not inside it the run continues at `miss`, and nothing is taken. When it takes `src`
    /// it may change the array in place.
    ArraySlice { dst: MaybeHit<R>, src: Arg<R>, start: IntSrc<R>, end: IntSrc<R>, miss: R::To },
    /// The array in `src` with `value` at `index`. When the array has no such
    /// index, nothing is written and nothing is taken, and the run continues at
    /// `miss`. When it takes `src` the write may change the array in place.
    ArraySet { dst: Hit<R>, src: Arg<R>, index: IntSrc<R>, value: Arg<R>, miss: R::To },
    /// The array in `src` with the elements at `first` and `second` changed over. When the
    /// array does not have both, nothing is taken and the run continues at `miss`. When it takes
    /// `src` it may change the array in place. With no `dst` it gives up what it takes, the element
    /// at `first` before the others.
    ArraySwap { dst: MaybeHit<R>, src: Arg<R>, first: IntSrc<R>, second: IntSrc<R>, miss: R::To },
    /// Field `at` of the constructor in `src`, or element `at` of the tuple
    /// there.
    Field { dst: Dst<R>, src: Src<R>, at: FieldAt },
    /// The same over what ends there, which is most often `src`.
    FieldOver { dst: Over<R>, src: Src<R>, at: FieldAt },
    // Where an instruction is in this list says where the compiler puts its handler, and that says
    // which of the handlers ends in one jump more. Beside the other calls these three cost `Call3`,
    // `FieldLent` and `JumpUnlessInt` one.
    /// [`Ins::Call3`] with four arguments.
    Call4 { back: R::Back, to: R::Entry, args: Uncounted4<R> },
    /// [`Ins::CallValue`] with no more than two arguments.
    CallValueFew { back: R::Back, callee: Arg<R>, args: Args<R, 2> },
    /// [`Ins::TailCallValue`] with no more than two.
    TailCallValueFew { callee: Arg<R>, args: Args<R, 2>, gone: R::GoneList } => ends,
    /// The string in `first` with the one in `more` behind it, which is most often short. It goes
    /// behind `first` in its cell if nothing else holds that and it has room there.
    Append { dst: AnyDst<R>, first: Taken<R>, more: Src<R> },
    /// [`Ins::ArrayUncons`] that continues at `hit` when the array has an element, and at the next
    /// instruction when it has none. Only a loop ends in one ([`super::turn`]).
    ArrayNext { head: MaybeHit<R>, tail: Hit<R>, src: Arg<R>, hit: R::To },
    /// [`Ins::Field`] of what is lent to the frame. The field is lent with it and gets no
    /// reference.
    FieldLent { dst: Dst<R>, src: Src<R>, at: FieldAt },
    /// [`Ins::GetGlobal`] for a frame that only looks at it. A global is there until the run ends, so
    /// it is lent to the frame and gets no reference.
    GetGlobalLent { dst: Dst<R>, slot: GlobalSlot },
    /// Put the value in `src` in slot `to` of the frame. Only a function that holds more than a window does has these ([`super::spill`]).
    Spill { own: R::Own, to: Slot, src: Taken<R> },
    /// `dst` gets the value in slot `from`.
    Unspill { dst: Dst<R>, own: R::Own, from: Slot, leaves: Leaves },
    /// Stop the run, because the program broke a promise the compiler makes,
    /// or reached something the VM does not run yet. `why` says which. A
    /// function that needs something not built is one of these and nothing
    /// else.
    Bad { why: WhyId } => ends,
}}}

each_instruction!(instructions);

const _: () = assert!(size_of::<Ins<Reg>>() == 16);

impl<R: Names> Ins<R> {
    /// The call, the constructor or the tuple that does the same as this one and
    /// has nothing in it to share with, when this one has few operands to hand on
    /// and shares none.
    pub(super) fn taking(&self) -> Option<Ins<R>> {
        if let Ins::Tuple { dst, elements } = *self {
            let two = elements
                .taken()
                .map(|elements| Ins::Tuple2 { dst, elements });
            let three = || {
                elements
                    .taken()
                    .map(|elements| Ins::Tuple3 { dst, elements })
            };
            return two.or_else(three);
        }
        if let Ins::Ctor { dst, ctor, fields } = *self {
            // The one of these with as many fields.
            macro_rules! one_of {
                ($ctor:expr; $($name:ident)*) => {
                    None$(.or_else(|| {
                        let fields = fields.taken()?;
                        let ctor = $ctor(fields.len());
                        Some(Ins::$name { dst, ctor, fields })
                    }))*
                };
            }
            let ready = |n| ReadyCtor::new(ctor, n);
            let few = one_of!(ready; Ctor1 Ctor2 Ctor3 Ctor4 Ctor5 Ctor6);
            return few.or_else(|| one_of!(|_| ctor; Ctor7 Ctor8));
        }
        if let Ins::Call1Share { back, to, a } = *self {
            let a = a.uncounted()?;
            return Some(Ins::Call1 { back, to, a });
        }
        if let Ins::Call2Share { back, to, a, b } = *self {
            let (a, b) = (a.uncounted()?, b.uncounted()?);
            return Some(Ins::Call2 { back, to, a, b });
        }
        if let Ins::Call3Share { back, to, a, b, c } = *self {
            let (a, b, c) = (a.uncounted()?, b.uncounted()?, c.uncounted()?);
            return Some(Ins::Call3 { back, to, a, b, c });
        }
        None
    }
}

impl Ins<VReg> {
    /// Have its write of `v` give up what is in the register. `false`, and nothing is
    /// changed, when it has no form that does.
    pub(super) fn over(&mut self, v: VReg) -> bool {
        if let Ins::Const { dst, value } = *self
            && dst.0 == v
        {
            let dst = Over(v);
            *self = Ins::ConstOver { dst, value };
            return true;
        }
        if let Ins::Move { dst, src } = *self
            && dst.0 == v
        {
            let dst = Over(v);
            *self = Ins::MoveOver { dst, src };
            return true;
        }
        if let Ins::Field { dst, src, at } = *self
            && dst.0 == v
        {
            let dst = Over(v);
            *self = Ins::FieldOver { dst, src, at };
            return true;
        }
        self.write_over(v)
    }

    /// Say that the Int in `v` ends at this instruction on the ways that `on` says, where it
    /// looks at it. `false` when it has no bit for that, or reads it again behind that.
    pub(super) fn end_int(&mut self, v: VReg, lists: &Lists<VReg>, on: On) -> bool {
        let mut last = None;
        self.operands(lists, &mut |r, role| {
            if r == v && !role.writes() {
                last = Some(role);
            }
        });
        let mut left = 0u32;
        self.int_sources(&mut |int| left = left.saturating_add(u32::from(int.reg == v)));
        let looks = left > 0 && matches!(last, Some(Role::Look | Role::End(_)));
        if !looks {
            return false;
        }
        // The last that names it, because the others are still to be read.
        self.int_sources(&mut |int| {
            if int.reg == v {
                left = left.saturating_sub(1);
                if left == 0 {
                    int.ends = Some(match int.ends {
                        None => on,
                        Some(has) if has == on => on,
                        Some(_) => On::Every,
                    });
                }
            }
        });
        true
    }
}

/// The function that an instruction runs, when it names one.
#[derive(Debug, Clone, Copy)]
pub(super) enum Calls {
    /// This one, and it goes on when that is done.
    Named(EntryPc),
    /// Its own, as the same closure, and then it goes on.
    Own(EntryPc),
    /// This one, in its own place.
    Enters(EntryPc),
}

impl Ins<VReg> {
    /// The registers that it gives up as it leaves the frame. No value is named for them.
    pub(super) fn gives_up(&self) -> RegSet {
        let mut gone = RegSet::default();
        if let Ins::RetDrop { gone: of, .. }
        | Ins::RetClosure { gone: of, .. }
        | Ins::RetParts { gone: of, .. }
        | Ins::RetPartsWide { gone: of, .. } = self
        {
            of.0.regs().for_each(|r| gone.add(r));
        }
        if let Ins::TailCallValueFew { gone: of, .. }
        | Ins::TailCallValue { gone: of, .. }
        | Ins::TailCallValueWide { gone: of, .. } = self
        {
            gone = of.0;
        }
        gone
    }

    /// Keep no more of the frame than `room` while the callee runs, where it may keep less.
    pub(super) fn keep(&mut self, room: Room) {
        let room = OwnRoom(Some(room));
        if let Ins::Call0 { back, .. }
        | Ins::Call1 { back, .. }
        | Ins::Call2 { back, .. }
        | Ins::Call3 { back, .. }
        | Ins::Call4 { back, .. }
        | Ins::Call1Share { back, .. }
        | Ins::Call2Share { back, .. }
        | Ins::Call3Share { back, .. }
        | Ins::CallValueFew { back, .. } = self
        {
            back.1 = room;
        }
        if let Ins::Call { own, .. } | Ins::CallSelf { own, .. } | Ins::CallValue { own, .. } = self
        {
            *own = room;
        }
    }
}

impl Ins<Reg> {
    pub(super) fn callee(&self) -> Option<Calls> {
        if let Ins::Call0 { to, .. }
        | Ins::Call1 { to, .. }
        | Ins::Call2 { to, .. }
        | Ins::Call3 { to, .. }
        | Ins::Call4 { to, .. }
        | Ins::Call1Share { to, .. }
        | Ins::Call2Share { to, .. }
        | Ins::Call3Share { to, .. }
        | Ins::Call { to, .. }
        | Ins::CallWide { to, .. }
        | Ins::CallParts { to, .. }
        | Ins::CallPartsWide { to, .. } = *self
        {
            return Some(Calls::Named(to));
        }
        if let Ins::CallSelf { to, .. } | Ins::CallSelfWide { to, .. } = *self {
            return Some(Calls::Own(to));
        }
        if let Ins::Enter { to } = *self {
            return Some(Calls::Enters(to));
        }
        None
    }

    /// The size that it has of its frame.
    pub(super) fn own(&self) -> Option<Room> {
        if let Ins::Call0 { back, .. }
        | Ins::Call1 { back, .. }
        | Ins::Call2 { back, .. }
        | Ins::Call3 { back, .. }
        | Ins::Call4 { back, .. }
        | Ins::Call1Share { back, .. }
        | Ins::Call2Share { back, .. }
        | Ins::Call3Share { back, .. }
        | Ins::CallValueFew { back, .. } = *self
        {
            return Some(back.own());
        }
        if let Ins::Call { own, .. }
        | Ins::CallWide { own, .. }
        | Ins::CallParts { own, .. }
        | Ins::CallPartsWide { own, .. }
        | Ins::CallSelf { own, .. }
        | Ins::CallSelfWide { own, .. }
        | Ins::CallValue { own, .. }
        | Ins::CallValueWide { own, .. }
        | Ins::Spill { own, .. }
        | Ins::Unspill { own, .. } = *self
        {
            return Some(own);
        }
        None
    }
}

/// What the registers an instruction writes may then hold, and what a value may
/// be by its type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Makes {
    /// Nothing that has a count.
    NoCell,
    /// What is lent to the frame, which holds no reference to it.
    Lent,
    /// A number, which is a cell when it is a big Int.
    Int,
    Any,
}

impl Makes {
    /// The same of what is handed on from there. What is lent gets a reference when it is not
    /// `moved`.
    pub(super) fn handed_on(self, moved: bool) -> Makes {
        match self {
            Makes::Lent if !moved => Makes::Any,
            Makes::NoCell | Makes::Lent | Makes::Int | Makes::Any => self,
        }
    }
}

// The operator instructions by family, each beside the operator it does. This
// is the one list of them. `int_arith!(then)` hands the list to the macro
// `then`, in which the loader finds the instruction for an operator
// (`instr_for!`) and the tests every instruction there is. The interpreter
// needs an arm for each, so it names each with its operator again, and the
// tests hold it to this list. A comparison comes with a second name, the jump
// it becomes.
macro_rules! families {
    ($d:tt $($family:ident { $($row:tt)* })*) => {$(
        macro_rules! $family {
            ($d then:ident $d($d with:tt)*) => {
                $d then! { [$d($d with)*] $($row)* }
            };
        }
    )*};
}

families! { $
    int_arith {
        IntAdd Arith::Add, IntSub Arith::Sub, IntMul Arith::Mul, IntDiv Arith::Div,
        IntRem Arith::Rem
    }
    int_step { IntAddK Arith::Add, IntSubK Arith::Sub }
    int_arith_k {
        IntMulK Arith::Mul, IntDivK Arith::Div,
        IntRemK Arith::Rem
    }
    int_arith_k_first { IntRSubK Arith::Sub }
    int_compare {
        IntEq JumpUnlessIntEq Compare::Eq, IntNe JumpUnlessIntNe Compare::Ne,
        IntLt JumpUnlessIntLt Compare::LT, IntLe JumpUnlessIntLe Compare::LE
    }
    int_compare_k {
        IntEqK JumpUnlessIntEqK Compare::Eq, IntNeK JumpUnlessIntNeK Compare::Ne,
        IntLtK JumpUnlessIntLtK Compare::LT, IntLeK JumpUnlessIntLeK Compare::LE,
        IntGtK JumpUnlessIntGtK Compare::GT, IntGeK JumpUnlessIntGeK Compare::GE
    }
    float_arith {
        FloatAdd Arith::Add, FloatSub Arith::Sub, FloatMul Arith::Mul, FloatDiv Arith::Div,
        FloatRem Arith::Rem
    }
    float_arith_k {
        FloatAddK Arith::Add, FloatSubK Arith::Sub, FloatMulK Arith::Mul, FloatDivK Arith::Div
    }
    float_arith_k_first { FloatRSubK Arith::Sub, FloatRDivK Arith::Div }
    float_compare {
        FloatLt JumpUnlessFloatLt Order::Lt, FloatLe JumpUnlessFloatLe Order::Le
    }
    float_compare_k {
        FloatLtK JumpUnlessFloatLtK Order::Lt, FloatLeK JumpUnlessFloatLeK Order::Le,
        FloatGtK JumpUnlessFloatGtK Order::Gt, FloatGeK JumpUnlessFloatGeK Order::Ge
    }
}

impl<R: Names> Ins<R> {
    /// What the instruction makes, or [`Makes::Any`] when it does not say. A
    /// `Move` makes what its source holds, so it says nothing.
    pub(super) fn makes(&self) -> Makes {
        // A remainder is nearer 0 than what divides. `x % 0` is `x`.
        if let Ins::IntRemK { k, .. } = self
            && k.get() != 0
        {
            return Makes::NoCell;
        }
        macro_rules! any_of {
            ([] $($name:ident $op:path),*) => { $(Ins::$name { .. })|* };
            ([] $($name:ident $jump:ident $op:path),*) => { $(Ins::$name { .. })|* };
        }
        if matches!(
            self,
            int_compare!(any_of)
                | int_compare_k!(any_of)
                | float_arith!(any_of)
                | float_arith_k!(any_of)
                | float_arith_k_first!(any_of)
                | float_compare!(any_of)
                | float_compare_k!(any_of)
                | Ins::Const { .. }
                | Ins::ConstOver { .. }
                | Ins::FloatNeg { .. }
                | Ins::FloatFromInt { .. }
                | Ins::ByteAt { .. }
                | Ins::Print { .. }
                | Ins::Equal { .. }
                | Ins::NotEqual { .. }
                | Ins::Not { .. }
        ) {
            Makes::NoCell
        } else if matches!(
            self,
            int_arith!(any_of)
                | int_step!(any_of)
                | int_arith_k!(any_of)
                | int_arith_k_first!(any_of)
                | Ins::IntNeg { .. }
                | Ins::BigInt { .. }
                | Ins::ArrayLen { .. }
                | Ins::StackDepth { .. }
        ) {
            Makes::Int
        } else if matches!(
            self,
            Ins::FieldLent { .. }
                | Ins::GetGlobalLent { .. }
                | Ins::Unspill {
                    leaves: Leaves::Value,
                    ..
                }
        ) {
            Makes::Lent
        } else {
            Makes::Any
        }
    }

    /// Whether the instruction ends the frame, or makes it another function's, and says
    /// itself which registers it gives up.
    pub(super) fn leaves_frame(&self) -> bool {
        matches!(
            self,
            Ins::Ret { .. }
                | Ins::RetDrop { .. }
                | Ins::RetClosure { .. }
                | Ins::RetParts { .. }
                | Ins::RetPartsWide { .. }
                | Ins::TailCallValueFew { .. }
                | Ins::TailCallValue { .. }
                | Ins::TailCallValueWide { .. }
        )
    }

    /// Whether the instruction puts something behind a string or a binary where that is, when
    /// nothing else holds it.
    pub(super) fn appends(&self) -> bool {
        matches!(
            self,
            Ins::Append { .. }
                | Ins::Concat { .. }
                | Ins::ConcatWide { .. }
                | Ins::Bits { .. }
                | Ins::BitsWide { .. }
        )
    }

    /// Whether the instruction calls a function and goes on behind that.
    pub(super) fn calls(&self) -> bool {
        matches!(
            self,
            Ins::Call0 { .. }
                | Ins::Call1 { .. }
                | Ins::Call2 { .. }
                | Ins::Call3 { .. }
                | Ins::Call4 { .. }
                | Ins::Call1Share { .. }
                | Ins::Call2Share { .. }
                | Ins::Call3Share { .. }
                | Ins::CallValueFew { .. }
                | Ins::Call { .. }
                | Ins::CallWide { .. }
                | Ins::CallParts { .. }
                | Ins::CallPartsWide { .. }
                | Ins::CallSelf { .. }
                | Ins::CallSelfWide { .. }
                | Ins::CallValue { .. }
                | Ins::CallValueWide { .. }
        )
    }

    /// Whether the call may keep less than the whole frame. One that writes an argument before it
    /// has read them all, or that takes back more than one value, may not.
    pub(super) fn keeps_less(&self) -> bool {
        matches!(
            self,
            Ins::Call0 { .. }
                | Ins::Call1 { .. }
                | Ins::Call2 { .. }
                | Ins::Call3 { .. }
                | Ins::Call4 { .. }
                | Ins::Call1Share { .. }
                | Ins::Call2Share { .. }
                | Ins::Call3Share { .. }
                | Ins::CallValueFew { .. }
                | Ins::Call { .. }
                | Ins::CallSelf { .. }
                | Ins::CallValue { .. }
        )
    }

    /// How many arguments it lends.
    pub(super) fn lends(&self, lists: &Lists<R>) -> u64 {
        let mut lent = 0u64;
        if let Ins::Call1 { .. }
        | Ins::Call2 { .. }
        | Ins::Call3 { .. }
        | Ins::Call4 { .. }
        | Ins::Call1Share { .. }
        | Ins::Call2Share { .. }
        | Ins::Call3Share { .. }
        | Ins::Call { .. }
        | Ins::CallWide { .. }
        | Ins::CallParts { .. }
        | Ins::CallPartsWide { .. } = self
        {
            self.operands(lists, &mut |_, role| {
                lent = lent.saturating_add(u64::from(role == Role::Look));
            });
        }
        lent
    }

    /// Whether the instruction may wait long for something outside the program. A `Print` waits
    /// no longer than its reader, and is in front of every other return.
    pub(super) fn waits(&self) -> bool {
        matches!(self, Ins::Builtin { intrinsic, .. } if intrinsic.waits())
    }

    /// Whether what the instruction writes, to a register or a slot, is what it reads.
    pub(super) fn moves(&self) -> bool {
        matches!(
            self,
            Ins::Move { .. }
                | Ins::MoveOver { .. }
                | Ins::Move2 { .. }
                | Ins::Move3 { .. }
                | Ins::Spill { .. }
        )
    }

    /// Whether the instruction takes a cell apart.
    pub(super) fn opens(&self) -> bool {
        matches!(
            self,
            Ins::Open1 { .. }
                | Ins::Open2 { .. }
                | Ins::Open3 { .. }
                | Ins::Open4 { .. }
                | Ins::Open5 { .. }
                | Ins::Open6 { .. }
                | Ins::Open7 { .. }
                | Ins::Open8 { .. }
                | Ins::OpenSome2 { .. }
                | Ins::OpenSome3 { .. }
                | Ins::OpenSome4 { .. }
                | Ins::OpenSome5 { .. }
                | Ins::OpenSome6 { .. }
                | Ins::OpenSome7 { .. }
                | Ins::OpenSome8 { .. }
                | Ins::OpenWide { .. }
        )
    }

    /// The register that can hold no cell where the instruction does not jump, for a test that
    /// nothing else passes.
    pub(super) fn no_cell_next(&self) -> Option<R> {
        if let Ins::JumpUnlessTag { src, tag, .. } = self
            && !tag.is_cell()
        {
            return Some(src.0);
        }
        // A constant is a small Int where it fits one.
        if let Ins::JumpUnlessInt { src, n, .. } = self
            && n.is_small()
        {
            return Some(src.reg);
        }
        None
    }

    /// Where the instruction continues when it has found something, for one that jumps then.
    pub(super) fn hit(&self) -> Option<R::To> {
        if let Ins::ArrayNext { hit, .. } = self {
            return Some(*hit);
        }
        None
    }

    /// The register of the value whose constructor says where the instruction goes.
    pub(super) fn tag_of(&self) -> Option<R> {
        if let Ins::JumpUnlessTag { src, .. } | Ins::Switch { src, .. } = self {
            return Some(src.0);
        }
        None
    }

    /// The register that a switch on an Int goes by. `f` is called with each place it goes to, and
    /// whether that is the place of one Int that is small, which is no cell.
    pub(super) fn int_cases(&self, lists: &Lists<R>, f: &mut impl FnMut(R::To, bool)) -> Option<R> {
        if let Ins::SwitchInt { src, table } = self {
            let (other, cases) = table.table.of(lists).split_last()?;
            cases.iter().for_each(|to| f(*to, true));
            f(*other, false);
            return Some(src.0);
        }
        if let Ins::SwitchIntFar { src, places, to } = self {
            for (n, to) in places.places(lists) {
                f(*to, Value::int(*n).is_some());
            }
            f(*to, false);
            return Some(src.0);
        }
        None
    }

    /// The value the instruction reads something out of that the value goes on
    /// holding.
    pub(super) fn reads_part_of(&self) -> Option<Src<R>> {
        if let Ins::Field { src, .. }
        | Ins::FieldOver { src, .. }
        | Ins::FieldLent { src, .. }
        | Ins::ArrayGet { src, .. }
        | Ins::MapGet { map: src, .. } = *self
        {
            return Some(src);
        }
        if let Ins::ArrayUncons { src, .. }
        | Ins::ArraySplit { src, .. }
        | Ins::ArraySplitWide { src, .. } = *self
        {
            return Some(Src(src.reg));
        }
        None
    }

    /// Whether the instruction makes no cell and runs nothing but itself. So a
    /// value given up after a few of these, and not before them, is gone before
    /// anything could see that it is or have its place.
    pub(super) fn brief(&self) -> bool {
        macro_rules! any_of {
            ([] $($name:ident $op:path),*) => { $(Ins::$name { .. })|* };
            ([] $($name:ident $jump:ident $op:path),*) => {
                $(Ins::$name { .. } | Ins::$jump { .. })|*
            };
        }
        self.opens()
            || matches!(
                self,
                int_compare!(any_of)
                    | int_compare_k!(any_of)
                    | float_arith!(any_of)
                    | float_arith_k!(any_of)
                    | float_arith_k_first!(any_of)
                    | float_compare!(any_of)
                    | float_compare_k!(any_of)
                    | Ins::Const { .. }
                    | Ins::ConstOver { .. }
                    | Ins::Move { .. }
                    | Ins::MoveOver { .. }
                    | Ins::FloatNeg { .. }
                    | Ins::Not { .. }
                    | Ins::Field { .. }
                    | Ins::FieldOver { .. }
                    | Ins::FieldLent { .. }
                    | Ins::Jump { .. }
                    | Ins::JumpIfFalse { .. }
                    | Ins::JumpUnlessTag { .. }
                    | Ins::Switch { .. }
            )
    }
}

#[cfg(test)]
mod tests;
