//! What the compiler's simplifier did to a function. The passes that do it are in
//! `scarlet_lower`.

use std::collections::BTreeMap;
use std::fmt;

/// One rule of the simplifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Rule {
    /// A local that was only another name for one was replaced by that one.
    Copy,
    /// A part of a value was replaced by what the value had been made of.
    KnownPart,
    /// What had been worked out before was not worked out again.
    Common,
    /// An Int that had been worked out before was not worked out again.
    Sum,
    /// A `Switch` whose outcome was known was taken out.
    KnownVariant,
    /// So was a pattern on an array that is written out here.
    KnownArray,
    /// A Bool that was known, or an `If` on one.
    KnownBool,
    /// An `If` on a `!` of a Bool became one on the Bool.
    Flipped,
    /// A jump passes the parts of a value and not the value.
    Flattened,
    /// What is behind a join was put on each way to it, which knows what that asks.
    Told,
    /// A jump goes past the `Switch`, the `If` or the `Jump` that it went to.
    Threaded,
    /// A join went into the body of the one behind it, which branches on what it gives.
    Moved,
    /// A value was made of all the parts of another, and is now that one.
    Rebuilt,
    /// What nothing read, or nothing jumped to, was taken out.
    Dead,
    /// A negative constant was worked out.
    Negated,
    /// An operation on two constant Ints was done.
    Folded,
    /// A record that only an update of it read was never made.
    Merged,
    /// A join that one jump went to was put where the jump was.
    OneJump,
    /// A part of a binary that is the same each time was made a constant.
    Bits,
    /// A call of a small function became what the function does.
    Small,
    /// So did the one call of a function.
    OneCall,
    /// So did a call that passes a lambda that is made here.
    Handed,
    /// So did a call of a lambda that is made here.
    Lambda,
    /// So did the one call of a lambda that is made in one place.
    OnceLambda,
    /// A call of a function that calls itself became that function's tests.
    Tests,
    /// A call between functions that call each other became the body of the one called.
    Ring,
    /// A call that a function makes of itself became its body, one level deep.
    Itself,
    /// A call of a loop over an array that is written out here became one turn of the loop.
    Unrolled,
    /// A call of a function that is made a value here became one by its name.
    ByName,
    /// A call that passes a lambda that is made here became one of a copy of the function,
    /// which has the lambda in it.
    Clone,
}

impl Rule {
    fn name(self) -> &'static str {
        match self {
            Rule::Copy => "copy",
            Rule::KnownPart => "known part",
            Rule::Common => "common",
            Rule::Sum => "sum",
            Rule::KnownVariant => "known variant",
            Rule::KnownArray => "known array",
            Rule::KnownBool => "known bool",
            Rule::Flipped => "flipped",
            Rule::Flattened => "flattened",
            Rule::Told => "told",
            Rule::Threaded => "threaded",
            Rule::Moved => "moved",
            Rule::Rebuilt => "rebuilt",
            Rule::Dead => "dead",
            Rule::Negated => "negated",
            Rule::Folded => "folded",
            Rule::Merged => "merged",
            Rule::OneJump => "one jump",
            Rule::Bits => "bits",
            Rule::Small => "inlined small",
            Rule::OneCall => "inlined one call",
            Rule::Handed => "inlined handed a lambda",
            Rule::Lambda => "inlined lambda",
            Rule::OnceLambda => "inlined lambda made once",
            Rule::Tests => "inlined tests",
            Rule::Ring => "inlined in a ring",
            Rule::Itself => "inlined itself",
            Rule::Unrolled => "unrolled",
            Rule::ByName => "called by name",
            Rule::Clone => "called a clone",
        }
    }
}

/// How often each rule was used.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Simplified(BTreeMap<Rule, u32>);

impl Simplified {
    /// Count one use of `rule`.
    pub fn count(&mut self, rule: Rule) {
        let n = self.0.entry(rule).or_default();
        *n = n.saturating_add(1);
    }

    /// How often `rule` was used.
    pub fn times(&self, rule: Rule) -> u32 {
        self.0.get(&rule).copied().unwrap_or(0)
    }

    /// Count the uses in `other` too.
    pub fn add(&mut self, other: &Simplified) {
        for (rule, n) in &other.0 {
            let all = self.0.entry(*rule).or_default();
            *all = all.saturating_add(*n);
        }
    }
}

/// `copy 2, dead 1`, or `nothing`.
impl fmt::Display for Simplified {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return f.write_str("nothing");
        }
        for (i, (rule, n)) in self.0.iter().enumerate() {
            let comma = if i > 0 { ", " } else { "" };
            write!(f, "{comma}{} {n}", rule.name())?;
        }
        Ok(())
    }
}
