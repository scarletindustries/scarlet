//! How the loop finds the instruction that is next.

use crate::code::{Ins, Reg, SHORT};
use crate::word::low_u16;

/// The instructions of a program, one for each place in it.
pub(super) trait Fetch<'c>: Copy {
    /// The one at `pc`, when there is one.
    fn fetch(self, pc: usize) -> Option<&'c Ins<Reg>>;
}

/// There is an instruction at every place that 16 bits name, so the compiler leaves the test out.
/// [`steps`](super::steps) sees that the last is a stop, so no run goes on behind it.
impl<'c> Fetch<'c> for &'c [Ins<Reg>; SHORT] {
    #[inline(always)]
    fn fetch(self, pc: usize) -> Option<&'c Ins<Reg>> {
        self.get(usize::from(low_u16(pc as u64)))
    }
}

/// A program that has more than that.
impl<'c> Fetch<'c> for &'c [Ins<Reg>] {
    #[inline(always)]
    fn fetch(self, pc: usize) -> Option<&'c Ins<Reg>> {
        self.get(pc)
    }
}
