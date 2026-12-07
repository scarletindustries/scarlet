//! The marks of an instruction, for a test to change: what it does to each register it hands on,
//! what it writes over, and where an Int ends.

use super::*;

/// A field with marks that a test may change. What it says of none it leaves as they are.
trait Marked<R: Names> {
    /// Make each register handed on one that is taken, or one that is shared, as `moved` says of
    /// it and of which of the two it was.
    fn passes(&mut self, _: &mut Lists<R>, _: &mut impl FnMut(R, bool) -> bool) {}

    /// Make each register written here, of those that may be written over, one that is, or not.
    fn overs(&mut self, _: &mut impl FnMut(R, bool) -> bool) {}
}

macro_rules! unmarked {
    ($([$($bound:tt)*] $names:ty => $ty:ty),* $(,)?) => {
        $(impl<$($bound)*> Marked<$names> for $ty {})*
    };
}

unmarked! {
    [R: Names] R => Dst<R>, [R: Names] R => Over<R>, [R: Names] R => Hit<R>,
    [R: Names] R => Src<R>, [R: Names] R => Shared<R>, [R: Names] R => Taken<R>,
    [R: Names] R => Dead<R>, [R: Names] R => IntSrc<R>, [R: Names] R => Uncounted<R>,
    [R: Names] R => Uncounted4<R>,
    [R: Names, const N: usize] R => [Dst<R>; N], [R: Names, const N: usize] R => [Taken<R>; N],
    [R: Names, const N: usize] R => Fields<R, N>, [R: Names, const N: usize] R => Looks<R, N>,
    [R: Names, const N: usize] R => Joins<R, N>, [R: Names, const N: usize] R => Hits<R, N>,
    [R: Names] R => MaybeHit<R>, [R: Names] R => DstList, [R: Names] R => DeadList,
    [R: Names] R => LookList, [R: Names] R => HitList, [R: Names] R => PlaceList,
    [R: Names, const N: usize] R => Parts<R, N>, [R: Names, const N: usize] R => Takens<R, N>,
    [R: Names] R => TakenList, [R: Names] R => FieldAt, [R: Names] R => CaptureAt,
    [R: Names] R => Table, [R: Names] R => IntTable,
    [] VReg => Label, [] VReg => Callee, [] VReg => OwnEntry, [] VReg => OwnRoom, [] VReg => OwnBack,
    [] VReg => RetGives, [] VReg => TailGives,
    [] Reg => Pc, [] Reg => EntryPc, [] Reg => Room, [] Reg => Back, [] Reg => Gone, [] Reg => GoneList,
    [R: Names] R => Newline, [R: Names] R => u16, [R: Names] R => u32, [R: Names] R => i64,
    [R: Names] R => f64, [R: Names] R => Value, [R: Names] R => SmallInt, [R: Names] R => Float,
    [R: Names] R => Amount, [R: Names] R => IntWord, [R: Names] R => IntCase,
    [R: Names] R => Tag, [R: Names] R => Ctor, [R: Names] R => ReadyCtor, [R: Names] R => Unshared, [R: Names] R => Layout, [R: Names] R => Lit,
    [R: Names] R => WhyId, [R: Names] R => BlockId, [R: Names] R => BitsOp, [R: Names] R => End,
    [R: Names] R => Length, [R: Names] R => Near, [R: Names] R => Makes, [R: Names] R => NumOp,
    [R: Names] R => Intrinsic, [R: Names] R => FuncIdx, [R: Names] R => ConstId,
    [R: Names] R => GlobalSlot,
    [R: Names] R => Slot,
    [R: Names] R => Leaves,
}

impl<R: Names> Marked<R> for Arg<R> {
    fn passes(&mut self, _: &mut Lists<R>, moved: &mut impl FnMut(R, bool) -> bool) {
        self.moved = moved(self.reg, self.moved);
    }
}

impl<R: Names, const N: usize> Marked<R> for Args<R, N> {
    fn passes(&mut self, lists: &mut Lists<R>, moved: &mut impl FnMut(R, bool) -> bool) {
        let mut all: Vec<Arg<R>> = self.iter().collect();
        all.iter_mut().for_each(|a| a.passes(lists, moved));
        *self = Args::new(&all).expect("it fitted");
    }
}

impl<R: Names, const N: usize> Marked<R> for Sets<R, N> {
    fn passes(&mut self, lists: &mut Lists<R>, moved: &mut impl FnMut(R, bool) -> bool) {
        let mut base = self.base();
        base.passes(lists, moved);
        let all = self.each().map(|(field, value)| Assign {
            field: u16::from(field),
            value,
        });
        let mut all: Vec<Assign<R>> = all.collect();
        all.iter_mut().for_each(|a| a.value.passes(lists, moved));
        *self = Sets::new(base, self.layout, &all).expect("it fitted");
    }
}

impl<R: Names> Marked<R> for ArgList {
    fn passes(&mut self, lists: &mut Lists<R>, moved: &mut impl FnMut(R, bool) -> bool) {
        for a in lists.args[self.0 as usize].iter_mut() {
            a.moved = moved(a.reg, a.moved);
        }
    }
}

impl<R: Names> Marked<R> for CallArg<R> {
    fn passes(&mut self, _: &mut Lists<R>, moved: &mut impl FnMut(R, bool) -> bool) {
        let was = match self.how {
            How::Takes => true,
            How::Shares => false,
            // It is not handed on.
            How::Lends => return,
        };
        *self = match moved(self.reg, was) {
            true => CallArg::takes(self.reg),
            false => CallArg::shares(self.reg),
        };
    }
}

impl<R: Names> Marked<R> for CallArgs<R> {
    fn passes(&mut self, lists: &mut Lists<R>, moved: &mut impl FnMut(R, bool) -> bool) {
        let mut all: Vec<CallArg<R>> = self.iter().collect();
        all.iter_mut().for_each(|a| a.passes(lists, moved));
        *self = CallArgs::new(&all).expect("it fitted");
    }
}

impl<R: Names> Marked<R> for CallList {
    fn passes(&mut self, lists: &mut Lists<R>, moved: &mut impl FnMut(R, bool) -> bool) {
        let mut all = std::mem::take(&mut lists.calls[self.0 as usize]);
        all.iter_mut().for_each(|a| a.passes(lists, moved));
        lists.calls[self.0 as usize] = all;
    }
}

impl<R: Names> Marked<R> for AssignList {
    fn passes(&mut self, lists: &mut Lists<R>, moved: &mut impl FnMut(R, bool) -> bool) {
        for set in lists.sets[self.0 as usize].iter_mut() {
            set.value.moved = moved(set.value.reg, set.value.moved);
        }
    }
}

impl<R: Names> Marked<R> for AnyDst<R> {
    fn overs(&mut self, over: &mut impl FnMut(R, bool) -> bool) {
        self.over = over(self.reg, self.over);
    }
}

impl<R: Names> Marked<R> for MaybeAnyHit<R> {
    fn overs(&mut self, over: &mut impl FnMut(R, bool) -> bool) {
        if let Some(hit) = self.hit().copied() {
            let mut now = MaybeAnyHit::new(Some(hit.reg));
            if over(hit.reg, hit.over) {
                now.write_over(hit.reg);
            }
            *self = now;
        }
    }
}

macro_rules! marks {
    ($(
        $(#[$doc:meta])* $name:ident $({ $($field:ident: $ty:ty),* $(,)? })? $(=> $end:ident)?
    ),* $(,)?) => {
        marks!(@of VReg $($name $({ $($field),* })?)*);
        marks!(@of Reg $($name $({ $($field),* })?)*);
        marks!(@over $($name $({ $($field),* })?)*);
    };
    (@over $($name:ident $({ $($field:ident),* })?)*) => {
        impl Ins<Reg> {
            /// Make each register that it writes and may write over one that it does, or not, as
            /// `over` says of it and of which of the two it was.
            pub(crate) fn say_over(&mut self, over: &mut impl FnMut(Reg, bool) -> bool) {
                match self {
                    $(Ins::$name $({ $($field),* })? => {
                        $($(Marked::<Reg>::overs($field, over);)*)?
                    })*
                }
                // Three kinds have a form for each.
                match *self {
                    Ins::Const { dst: Dst(dst), value } if over(dst, false) => {
                        let dst = Over(dst);
                        *self = Ins::ConstOver { dst, value };
                    }
                    Ins::ConstOver { dst: Over(dst), value } if !over(dst, true) => {
                        let dst = Dst(dst);
                        *self = Ins::Const { dst, value };
                    }
                    Ins::Move { dst: Dst(dst), src } if over(dst, false) => {
                        let dst = Over(dst);
                        *self = Ins::MoveOver { dst, src };
                    }
                    Ins::MoveOver { dst: Over(dst), src } if !over(dst, true) => {
                        let dst = Dst(dst);
                        *self = Ins::Move { dst, src };
                    }
                    Ins::Field { dst: Dst(dst), src, at } if over(dst, false) => {
                        let dst = Over(dst);
                        *self = Ins::FieldOver { dst, src, at };
                    }
                    Ins::FieldOver { dst: Over(dst), src, at } if !over(dst, true) => {
                        let dst = Dst(dst);
                        *self = Ins::Field { dst, src, at };
                    }
                    _ => {}
                }
            }
        }
    };
    (@of $names:ident $($name:ident $({ $($field:ident),* })?)*) => {
        impl Ins<$names> {
            /// Make each register that it hands on one it takes, or one it shares, as `moved`
            /// says of it and of which of the two it was.
            pub(crate) fn hand_over(
                &mut self,
                lists: &mut Lists<$names>,
                moved: &mut impl FnMut($names, bool) -> bool,
            ) {
                match self {
                    $(Ins::$name $({ $($field),* })? => {
                        $($(Marked::<$names>::passes($field, lists, moved);)*)?
                    })*
                }
            }

            /// The same of each register that it hands on, whatever it was.
            pub(crate) fn decide(
                &mut self,
                lists: &mut Lists<$names>,
                moved: &mut impl FnMut($names) -> bool,
            ) {
                self.hand_over(lists, &mut |r, _| moved(r));
            }
        }
    };
}

each_instruction!(marks);
