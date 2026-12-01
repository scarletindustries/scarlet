//! A body before its counts are stated and after, and how an operand is passed.

use std::convert::Infallible;
use std::fmt;

use super::{LocalId, Takes};

/// Which side of the pass that states every count a body is on.
pub trait Stage: Copy + Eq + fmt::Debug {
    /// A local that a node reads.
    type Use: Operand;
    /// What a node holds that is only in a counted body. There is none to make a raw one of.
    type Rc: Copy + Eq + fmt::Debug;
}

/// A body that says which value each operand is, and not what becomes of its reference.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Raw {}

impl Stage for Raw {
    type Use = LocalId;
    type Rc = Infallible;
}

/// A body in which every reference that the frame holds is given up by what says so.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Counted {}

impl Stage for Counted {
    type Use = Use;
    type Rc = ();
}

/// What a node reads.
pub trait Operand: Copy + Eq + fmt::Debug {
    fn local(self) -> LocalId;

    /// What becomes of it, where a place that `takes` it says anything else of most.
    fn mark(self, takes: Takes) -> &'static str;
}

impl Operand for LocalId {
    fn local(self) -> LocalId {
        self
    }

    fn mark(self, _: Takes) -> &'static str {
        ""
    }
}

/// What is looked at is mostly lent, and what is kept is mostly given.
impl Operand for Use {
    fn local(self) -> LocalId {
        self.local
    }

    fn mark(self, takes: Takes) -> &'static str {
        match (takes, self.pass) {
            (Takes::Looks | Takes::Shares, Pass::Lend) | (Takes::Keeps, Pass::Give) => "",
            (Takes::Looks | Takes::Shares, Pass::Give) => "give ",
            (_, Pass::Copy) => "copy ",
            (_, Pass::Part) => "part ",
            (Takes::Keeps, Pass::Lend) => "lend ",
        }
    }
}

/// An operand of a counted body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Use {
    pub local: LocalId,
    pub pass: Pass,
}

impl Use {
    pub fn new(local: LocalId, pass: Pass) -> Use {
        Use { local, pass }
    }

    /// The frame's reference ends here.
    pub fn give(local: LocalId) -> Use {
        Use::new(local, Pass::Give)
    }

    pub fn lend(local: LocalId) -> Use {
        Use::new(local, Pass::Lend)
    }

    pub fn copy(local: LocalId) -> Use {
        Use::new(local, Pass::Copy)
    }

    pub fn part(local: LocalId) -> Use {
        Use::new(local, Pass::Part)
    }
}

/// What becomes of the frame's reference to an operand.
///
/// The operands of a node are passed in the order the node reads them. So of those that are
/// one local only the last can be given, and what a node does with its operands it does
/// before it gives any of them up.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Pass {
    /// It is looked at, and the frame holds it as before.
    Lend,
    /// It ends here. Where the place keeps the value, that takes the reference over, and
    /// where the place only looks at it, the reference is given up after.
    Give,
    /// The place keeps the value and gets a reference of its own. The frame holds it as
    /// before.
    Copy,
    /// A part is read out of it and gets no reference. What lends the value lends the part
    /// with it, so the frame may look at both and holds neither.
    Part,
}
