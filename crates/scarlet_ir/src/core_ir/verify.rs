//! The checker of counted Core IR. It proves that each value a frame holds ends exactly
//! once on every way through the function, and is read by nothing after.
//!
//! A function is gone over once, forward, with a state for each local. What a branch or the
//! body of a join changes is written down and undone behind it, so nothing is copied, and
//! what is left to walk is a list, so no nesting costs stack. A jump is held against the
//! first one to its join by how many values it gives up, and by name for what that one gave
//! up. So the walk takes as long as the function is, and as long again for each of what ends
//! inside a join in front of its branches, of which a frame holds no more than it has registers.
//! Where joins are in the bodies of joins, each end adds up a number for each that it is in.
//!
//! The closure that a frame runs as is no local. It is the frame's until that ends, and a
//! capture is read with a reference of its own.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use super::{
    Arms, Atom, Borrows, Callee, Cases, CoreBind, CoreExpr, CoreFn, Counted, FuncIdx, GlobalSlot,
    JoinId, Lent, Load, LocalId, LoweredFn, MAX_PARTS, Pass, PrimOp, ProbeOp, Program, Results,
    Takes, Use, VariantRef, Whole,
};
use crate::TypeId;
use crate::rty::{ForeignRTy, RTy, Repr};

/// A program whose counts balance. [`verify`] is all that makes one.
#[derive(Debug, Clone, Copy)]
pub struct Verified<'p>(&'p Program);

impl<'p> Verified<'p> {
    pub fn program(self) -> &'p Program {
        self.0
    }

    /// Check `core`, which is to run in the place of `f`, where it is a function or a
    /// toplevel of the program.
    pub fn in_place_of(
        self,
        f: &LoweredFn,
        body: Body,
        core: &CoreFn<Counted>,
    ) -> Result<(), OwnershipError> {
        Checker::new(self.0).function(f, core, body)
    }
}

/// A function whose counts do not balance, or that is not well made.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OwnershipError {
    /// Its module and its name.
    module: String,
    name: String,
    pub wrong: Wrong,
}

/// What is wrong with a function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Wrong {
    /// A local is bound in two places.
    BoundTwice(LocalId),
    /// It is named where nothing has bound it.
    OutOfScope(LocalId),
    /// It is named after it has ended.
    Ended(LocalId),
    /// A place that only looks at it is to keep it, or the other way round.
    Marked(Use, Takes),
    /// It is dropped or taken apart, and the frame holds no reference to it.
    NotOwned(LocalId),
    /// The frame still holds it where the function ends or goes on elsewhere.
    Left(LocalId),
    /// Two jumps to the join do not leave the same values.
    JumpsDiffer(JoinId),
    /// It is jumped to where it is not in scope.
    NoJoin(JoinId),
    JoinTwice(JoinId),
    /// A jump to it has other arguments than it takes.
    JumpArgs(JoinId),
    /// It is taken apart as what no case and not its type says it is, or into fields it has not.
    Opened(LocalId, Whole),
    /// It has no such part.
    NoPart(LocalId, u16),
    /// The cases of a switch on it are not its type's, or some are there twice or not at all.
    Cases(LocalId),
    /// A probe has not the operands it takes or not the places for what it finds.
    Probe(ProbeOp),
    /// There is no such function, or it takes another number of arguments.
    Call(Callee<Counted>),
    /// A call of it takes back other values than it gives: one where it gives the parts of a
    /// tuple, or parts of other kinds or another number of them.
    Results(Callee<Counted>),
    /// A return gives back other values than the function does.
    Returns,
    /// A closure is of a function that gives back parts, which only a call by name takes.
    Worker(FuncIdx),
    /// A closure is of no function.
    NoFunction(FuncIdx),
    /// A closure is of a function that something is lent to.
    LentTo(FuncIdx),
    /// A part is read without a reference of what is not lent to the frame.
    NotLent(LocalId),
    /// A tail call lends it for two parameters. It moves what it lends, which it can do once.
    LentTwice(LocalId),
    /// What a function with lent parameters is a version of has other parameters, or is none.
    Version(FuncIdx),
    /// A function with lent parameters reads the closure that it runs as, and it runs as none.
    NoClosure,
    /// A global is set in a function, or set again.
    Global(GlobalSlot),
    /// A type is of another pool.
    Foreign(ForeignRTy),
}

impl From<ForeignRTy> for Wrong {
    fn from(of: ForeignRTy) -> Wrong {
        Wrong::Foreign(of)
    }
}

impl fmt::Display for OwnershipError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}: {}", self.module, self.name, self.wrong)
    }
}

impl fmt::Display for Wrong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Wrong::BoundTwice(l) => write!(f, "{l} is bound twice"),
            Wrong::OutOfScope(l) => write!(f, "{l} is not in scope"),
            Wrong::Ended(l) => write!(f, "{l} is named after it has ended"),
            Wrong::Marked(x, takes) => {
                let is = match x.pass {
                    Pass::Lend => "lent",
                    Pass::Give => "given",
                    Pass::Copy => "copied",
                    Pass::Part => "read in part",
                };
                let place = match takes {
                    Takes::Looks | Takes::Shares => "looks at it",
                    Takes::Keeps => "keeps it",
                };
                write!(f, "{} is {is} to a place that {place}", x.local)
            }
            Wrong::NotOwned(l) => write!(f, "{l} is given up and is not owned"),
            Wrong::Left(l) => write!(f, "{l} is never given up on a way to an end"),
            Wrong::JumpsDiffer(id) => write!(f, "the jumps to {id} leave different values"),
            Wrong::NoJoin(id) => write!(f, "{id} is not in scope"),
            Wrong::JoinTwice(id) => write!(f, "{id} is declared twice"),
            Wrong::JumpArgs(id) => write!(f, "{id} is given other arguments than it takes"),
            Wrong::Opened(l, whole) => write!(f, "{l} is taken apart as {whole}"),
            Wrong::NoPart(l, i) => write!(f, "{l} has no part {i}"),
            Wrong::Cases(l) => write!(f, "a switch on {l} has the wrong cases"),
            Wrong::Probe(op) => write!(f, "a probe {op:?} is of other operands"),
            Wrong::Call(callee) => write!(f, "a call of {callee} cannot be right"),
            Wrong::Results(callee) => {
                write!(
                    f,
                    "a call of {callee} takes back other values than it gives"
                )
            }
            Wrong::Returns => f.write_str("it gives back other values than it says"),
            Wrong::Worker(func) => write!(f, "{func} gives back parts, and is made a closure"),
            Wrong::NoFunction(func) => write!(f, "there is no {func}"),
            Wrong::LentTo(func) => write!(f, "{func} can only be called by name"),
            Wrong::NotLent(l) => write!(f, "{l} is not lent, and a part of it is"),
            Wrong::LentTwice(l) => write!(f, "{l} is lent twice in one tail call"),
            Wrong::Version(of) => write!(f, "it is no version of {of}"),
            Wrong::NoClosure => f.write_str("it reads the closure that it does not run as"),
            Wrong::Global(slot) => write!(f, "global {} is set again or in a function", slot.0),
            Wrong::Foreign(of) => write!(f, "{of}"),
        }
    }
}

/// Check every function of `program`.
pub fn verify(program: &Program) -> Result<Verified<'_>, OwnershipError> {
    let mut checker = Checker::new(program);
    for f in &program.fns {
        checker.function(f, &f.core, Body::Function)?;
    }
    for f in program.inits.iter().chain([&program.toplevel]) {
        checker.function(f, &f.core, Body::Toplevel)?;
    }
    Ok(Verified(program))
}

/// Whether a function may set globals.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Body {
    Function,
    Toplevel,
}

/// What is true of a local at a point of a function.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
enum Is {
    /// Nothing has bound it here.
    #[default]
    Unbound,
    /// The frame holds a reference to it.
    Owned,
    /// It is a constructor with no fields in the case that this is, so nothing is counted
    /// of it there.
    Plain,
    /// Its type has no cells, so nothing is counted of it.
    Word,
    /// It is lent to the frame, which holds no reference to it.
    Lent,
    /// It has ended.
    Gone,
}

#[derive(Clone, Copy, Default)]
struct Local {
    is: Is,
    /// Whether some place binds it.
    bound: bool,
    /// How many bodies of joins it is bound in.
    level: usize,
    /// The last of [`Checker::facts`] about it, and one past it.
    fact: usize,
    ty: Option<RTy>,
}

/// What a case says of the value it is for.
#[derive(Clone, Copy)]
struct Fact<'p> {
    says: Says<'p>,
    /// What the case around says, as [`Local::fact`].
    around: usize,
}

#[derive(Clone, Copy)]
enum Says<'p> {
    /// It is one of these variants of the type.
    OneOf(TypeId, &'p [u16]),
    /// It is one that none of these are for.
    NoneOf(TypeId, &'p Arms<u16, CoreExpr<Counted>>),
}

impl Says<'_> {
    /// Whether the value may be this variant.
    fn leaves(self, v: u16) -> bool {
        match self {
            Says::OneOf(_, variants) => variants.contains(&v),
            Says::NoneOf(_, arms) => !arms.iter().any(|(variants, _)| variants.contains(&v)),
        }
    }
}

/// How a local was before it was changed.
#[derive(Clone, Copy)]
struct Was {
    local: LocalId,
    is: Is,
    fact: usize,
}

struct Join<'p> {
    params: &'p [CoreBind],
    /// How many bodies of joins its own is in, itself among them, or none once that is left.
    level: Option<usize>,
    /// Where [`Checker::trail`] ended in front of it.
    mark: usize,
    /// How many locals had ended in front of it.
    gone: usize,
    /// What the jumps to it have made of what was bound in front of it.
    left: Option<Left>,
}

/// What the jumps to a join leave of the locals around it.
struct Left {
    /// Those that have ended, in order.
    gone: Vec<LocalId>,
    /// Those that are plain by every jump so far, and were owned in front of the join.
    plain: Vec<LocalId>,
}

/// What is still to be walked.
enum Todo<'p> {
    /// This, from where the trail ended at `mark`, `level` joins deep.
    Arm {
        mark: usize,
        level: usize,
        e: &'p CoreExpr<Counted>,
        enter: Enter<'p>,
    },
    /// The continuation of a join whose body has been walked.
    Cont {
        id: JoinId,
        cont: &'p CoreExpr<Counted>,
    },
}

/// What is true on entry to a branch and not in front of it.
enum Enter<'p> {
    Nothing,
    /// The scrutinee is what a case says.
    Case(LocalId, Says<'p>),
    /// A probe found what it asked for.
    Hit {
        op: ProbeOp,
        args: &'p [Use],
        binds: &'p [Option<CoreBind>],
    },
}

/// What a function gives back, as the frame that takes it holds it.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Gives {
    One,
    /// A part of each of these kinds.
    Parts(Vec<Repr>),
}

/// How many variants of a type there are, and how many of those have fields.
#[derive(Clone, Copy)]
struct Sizes {
    all: usize,
    with_fields: usize,
}

struct Checker<'p> {
    program: &'p Program,
    sizes: BTreeMap<TypeId, Sizes>,
    slots: BTreeSet<GlobalSlot>,
    // What follows is of one function.
    locals: Vec<Local>,
    /// Every local that some place binds.
    named: Vec<LocalId>,
    facts: Vec<Fact<'p>>,
    trail: Vec<Was>,
    joins: BTreeMap<JoinId, Join<'p>>,
    /// How many bodies of joins the point that is reached is in.
    level: usize,
    /// How many locals are owned and how many have ended, by the level they are bound at.
    owned: Vec<usize>,
    gone: Vec<usize>,
    todo: Vec<Todo<'p>>,
    /// How many parameters the function has, when it may call itself.
    own_params: Option<usize>,
    /// What it gives back.
    own_results: Gives,
    /// The parameters that are lent to it.
    lent: Lent,
    body: Body,
}

type R<T> = Result<T, Wrong>;

impl<'p> Checker<'p> {
    fn new(program: &'p Program) -> Checker<'p> {
        let sizes = program.types.iter().map(|(ty, names)| {
            let with_fields = names.variants.iter().filter(|v| !v.fields.is_empty());
            let sizes = Sizes {
                all: names.variants.len(),
                with_fields: with_fields.count(),
            };
            (*ty, sizes)
        });
        Checker {
            program,
            sizes: sizes.collect(),
            slots: BTreeSet::new(),
            locals: Vec::new(),
            named: Vec::new(),
            facts: Vec::new(),
            trail: Vec::new(),
            joins: BTreeMap::new(),
            level: 0,
            owned: Vec::new(),
            gone: Vec::new(),
            todo: Vec::new(),
            own_params: None,
            own_results: Gives::One,
            lent: Lent::NONE,
            body: Body::Function,
        }
    }

    /// Check `core`, which runs as `f`.
    fn function(
        &mut self,
        f: &LoweredFn,
        core: &'p CoreFn<Counted>,
        body: Body,
    ) -> Result<(), OwnershipError> {
        self.body = body;
        self.own_params = match body {
            Body::Function => Some(f.core.params.len()),
            Body::Toplevel => None,
        };
        self.lent = f.lent();
        let checked = self.results(f, core).and_then(|()| self.version(f));
        let checked = checked.and_then(|()| self.core(core));
        checked.map_err(|wrong| OwnershipError {
            module: f.module.clone(),
            name: f.name.clone(),
            wrong,
        })
    }

    /// Whether `core`, which runs as `f`, gives back what `f` does, and parts only of a tuple that
    /// has as many and of no more than there may be.
    fn results(&mut self, f: &LoweredFn, core: &CoreFn<Counted>) -> R<()> {
        let pool = &self.program.pool;
        self.own_results = self.gives(&core.results)?;
        let elems = pool.tuple_elems(core.ret_ty)?.unwrap_or_default();
        let fits = match &core.results {
            Results::One => true,
            Results::Parts(parts) => {
                let mut same = parts.len() == elems.len();
                for (part, elem) in parts.iter().zip(elems) {
                    same &= pool.repr(*part)? == pool.repr(*elem)?;
                }
                same && (2..=MAX_PARTS).contains(&parts.len()) && self.body == Body::Function
            }
        };
        match fits && core.results == f.core.results {
            true => Ok(()),
            false => Err(Wrong::Returns),
        }
    }

    /// What a function that gives back `results` gives.
    fn gives(&self, results: &Results) -> R<Gives> {
        Ok(match results {
            Results::One => Gives::One,
            Results::Parts(parts) => {
                let mut reprs = Vec::with_capacity(parts.len());
                for part in parts {
                    reprs.push(self.program.pool.repr(*part)?);
                }
                Gives::Parts(reprs)
            }
        })
    }

    /// Whether what `f` is a version of, if it is one, can be called in its place.
    fn version(&self, f: &LoweredFn) -> R<()> {
        let Some(Borrows { of, lent }) = f.borrows else {
            return Ok(());
        };
        let params = f.core.params.len();
        let there = self.program.fns.get(of);
        let fits = there.is_some_and(|of| {
            of.borrows.is_none()
                && of.core.params.len() == params
                && of.core.results == f.core.results
        });
        let all = (0..params).fold(Lent::NONE, Lent::with);
        match fits && !lent.none() && lent.within(all) {
            true => Ok(()),
            false => Err(Wrong::Version(of)),
        }
    }

    fn core(&mut self, f: &'p CoreFn<Counted>) -> R<()> {
        for l in self.named.drain(..) {
            if let Some(local) = self.locals.get_mut(index(l)) {
                *local = Local::default();
            }
        }
        self.facts.clear();
        self.trail.clear();
        self.joins.clear();
        self.todo.clear();
        self.level = 0;
        (self.owned, self.gone) = (vec![0], vec![0]);
        for (i, p) in f.params.iter().enumerate() {
            match self.lent.has(i) {
                true => self.bind_lent(p)?,
                false => self.bind(p)?,
            }
        }
        self.walk(&f.body)?;
        while let Some(todo) = self.todo.pop() {
            match todo {
                Todo::Arm {
                    mark,
                    level,
                    e,
                    enter,
                } => {
                    self.undo(mark);
                    self.level = level;
                    if self.enter(enter)? {
                        self.walk(e)?;
                    }
                }
                Todo::Cont { id, cont } => {
                    if self.enter_cont(id)? {
                        self.walk(cont)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn local(&self, l: LocalId) -> Local {
        self.locals.get(index(l)).copied().unwrap_or_default()
    }

    /// Make `l` be `is` from here on, and undo that where the branch that this is in ends.
    fn set(&mut self, l: LocalId, is: Is) {
        let Local { is: was, fact, .. } = self.local(l);
        self.trail.push(Was {
            local: l,
            is: was,
            fact,
        });
        self.put(l, is);
    }

    fn put(&mut self, l: LocalId, is: Is) {
        let Some(local) = self.locals.get_mut(index(l)) else {
            return;
        };
        let was = std::mem::replace(&mut local.is, is);
        let level = local.level;
        for (counts, of) in [(&mut self.owned, Is::Owned), (&mut self.gone, Is::Gone)] {
            if counts.len() <= level {
                counts.resize(level.saturating_add(1), 0);
            }
            if let Some(n) = counts.get_mut(level) {
                *n = n.saturating_sub(usize::from(was == of));
                *n = n.saturating_add(usize::from(is == of));
            }
        }
    }

    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark
            && let Some(Was { local, is, fact }) = self.trail.pop()
        {
            self.put(local, is);
            if let Some(local) = self.locals.get_mut(index(local)) {
                local.fact = fact;
            }
        }
    }

    /// Bind what the frame holds.
    fn bind(&mut self, b: &CoreBind) -> R<()> {
        self.bind_as(b, Is::Owned)
    }

    /// Bind what something else holds for as long as the frame is there.
    fn bind_lent(&mut self, b: &CoreBind) -> R<()> {
        self.bind_as(b, Is::Lent)
    }

    fn bind_as(&mut self, b: &CoreBind, counted: Is) -> R<()> {
        let at = index(b.id);
        if self.locals.len() <= at {
            self.locals.resize(at.saturating_add(1), Local::default());
        }
        let level = self.level;
        if let Some(local) = self.locals.get_mut(at) {
            if std::mem::replace(&mut local.bound, true) {
                return Err(Wrong::BoundTwice(b.id));
            }
            local.level = level;
            local.ty = Some(b.ty);
        }
        self.named.push(b.id);
        let is = match self.program.pool.repr(b.ty)? {
            Repr::Word => Is::Word,
            Repr::Counted => counted,
        };
        self.set(b.id, is);
        Ok(())
    }

    /// Whether `l` can be read here.
    fn read(&self, l: LocalId) -> R<()> {
        match self.local(l).is {
            Is::Owned | Is::Plain | Is::Word | Is::Lent => Ok(()),
            Is::Unbound => Err(Wrong::OutOfScope(l)),
            Is::Gone => Err(Wrong::Ended(l)),
        }
    }

    /// Pass `x` to a place that does this with it.
    fn pass(&mut self, x: Use, takes: Takes) -> R<()> {
        self.read(x.local)?;
        match (takes, x.pass) {
            (Takes::Looks | Takes::Shares, Pass::Lend) | (Takes::Keeps, Pass::Copy) => {}
            (Takes::Looks | Takes::Shares | Takes::Keeps, Pass::Give) => {
                match self.local(x.local).is {
                    Is::Owned => self.set(x.local, Is::Gone),
                    Is::Lent => return Err(Wrong::NotOwned(x.local)),
                    Is::Plain | Is::Word | Is::Unbound | Is::Gone => {}
                }
            }
            (Takes::Looks | Takes::Shares, Pass::Copy)
            | (Takes::Keeps, Pass::Lend)
            | (Takes::Looks | Takes::Shares | Takes::Keeps, Pass::Part) => {
                return Err(Wrong::Marked(x, takes));
            }
        }
        Ok(())
    }

    /// Pass `args` to a function that `lent` of them are lent to. Those are still there when it
    /// returns.
    fn pass_all(&mut self, args: &[Use], lent: Lent) -> R<()> {
        for (i, x) in args.iter().enumerate() {
            match lent.has(i) {
                true => self.look(*x)?,
                false => self.pass(*x, Takes::Keeps)?,
            }
        }
        let mut lent = args.iter().enumerate().filter(|(i, _)| lent.has(*i));
        lent.try_for_each(|(_, x)| self.read(x.local))
    }

    /// Pass `x` to what only looks at it and goes on in one of several ways. Each of these
    /// gives it up for itself.
    fn look(&self, x: Use) -> R<()> {
        self.read(x.local)?;
        match x.pass {
            Pass::Lend => Ok(()),
            Pass::Give | Pass::Copy | Pass::Part => Err(Wrong::Marked(x, Takes::Looks)),
        }
    }

    /// End `l`, which the frame holds.
    fn end(&mut self, l: LocalId) -> R<()> {
        match self.local(l).is {
            Is::Owned => self.set(l, Is::Gone),
            Is::Plain => {}
            Is::Unbound | Is::Word | Is::Lent | Is::Gone => return Err(Wrong::NotOwned(l)),
        }
        Ok(())
    }

    /// Walk the spine `e`, and leave its branches and continuations in [`Self::todo`].
    fn walk(&mut self, mut e: &'p CoreExpr<Counted>) -> R<()> {
        loop {
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    match part_of(rhs) {
                        Some(x) => {
                            self.lent_part(x, bind, rhs)?;
                            self.bind_lent(bind)?;
                        }
                        None => {
                            self.atom(rhs)?;
                            self.bind(bind)?;
                        }
                    }
                    e = body;
                }
                CoreExpr::LetParts {
                    binds,
                    callee,
                    args,
                    body,
                } => {
                    let lent = self.callee(*callee, args.len())?;
                    let mut reprs = Vec::with_capacity(binds.len());
                    for b in binds {
                        reprs.push(self.program.pool.repr(b.ty)?);
                    }
                    if self.results_of(*callee)? != Gives::Parts(reprs) {
                        return Err(Wrong::Results(*callee));
                    }
                    self.pass_all(args, lent)?;
                    binds.iter().try_for_each(|b| self.bind(b))?;
                    e = body;
                }
                CoreExpr::SetGlobal { slot, value, body } => {
                    if self.body != Body::Toplevel || !self.slots.insert(*slot) {
                        return Err(Wrong::Global(*slot));
                    }
                    self.pass(*value, Takes::Keeps)?;
                    e = body;
                }
                CoreExpr::Join {
                    id,
                    params,
                    cont,
                    body,
                } => {
                    let level = self.level.saturating_add(1);
                    let join = Join {
                        params,
                        level: Some(level),
                        mark: self.trail.len(),
                        gone: self.gone.iter().sum(),
                        left: None,
                    };
                    if self.joins.insert(*id, join).is_some() {
                        return Err(Wrong::JoinTwice(*id));
                    }
                    self.todo.push(Todo::Cont { id: *id, cont });
                    self.level = level;
                    e = body;
                }
                CoreExpr::Drop { locals, body, .. } => {
                    locals.iter().try_for_each(|l| self.end(*l))?;
                    e = body;
                }
                CoreExpr::Open {
                    cell,
                    whole,
                    fields,
                    body,
                    ..
                } => {
                    self.open(*cell, *whole, fields)?;
                    e = body;
                }
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default,
                } => {
                    self.look(*scrut)?;
                    return self.switch(scrut.local, cases, default.as_deref());
                }
                CoreExpr::NoArm => return Ok(()),
                CoreExpr::If { cond, then, els } => {
                    self.look(*cond)?;
                    self.arm(els, Enter::Nothing);
                    self.arm(then, Enter::Nothing);
                    return Ok(());
                }
                CoreExpr::Probe {
                    op,
                    args,
                    binds,
                    hit,
                    miss,
                } => {
                    if !probe_fits(*op, args.len(), binds.len()) {
                        return Err(Wrong::Probe(*op));
                    }
                    for (i, x) in args.iter().enumerate() {
                        match op.takes(i) {
                            Takes::Looks | Takes::Shares => self.look(*x)?,
                            Takes::Keeps => self.read(x.local)?,
                        }
                    }
                    self.arm(miss, Enter::Nothing);
                    let op = *op;
                    self.arm(hit, Enter::Hit { op, args, binds });
                    return Ok(());
                }
                CoreExpr::Ret(x) => {
                    if self.own_results != Gives::One {
                        return Err(Wrong::Returns);
                    }
                    self.pass(*x, Takes::Keeps)?;
                    return self.nothing_left(0);
                }
                CoreExpr::RetParts(xs) => {
                    let Gives::Parts(reprs) = &self.own_results else {
                        return Err(Wrong::Returns);
                    };
                    if reprs.len() != xs.len() {
                        return Err(Wrong::Returns);
                    }
                    // Each part is held as the kind that a caller takes it back as.
                    for (x, repr) in xs.iter().zip(reprs) {
                        let local = self.locals.get(index(x.local));
                        let ty = local.and_then(|l| l.ty).ok_or(Wrong::OutOfScope(x.local))?;
                        if self.program.pool.repr(ty)? != *repr {
                            return Err(Wrong::Returns);
                        }
                    }
                    xs.iter().try_for_each(|x| self.pass(*x, Takes::Keeps))?;
                    return self.nothing_left(0);
                }
                CoreExpr::TailCall { callee, args } => {
                    let lent = self.callee(*callee, args.len())?;
                    if self.results_of(*callee)? != self.own_results {
                        return Err(Wrong::Results(*callee));
                    }
                    if let Some(f) = callee.operand() {
                        self.pass(f, Takes::Keeps)?;
                    }
                    self.pass_all(args, lent)?;
                    lent_once(args, lent)?;
                    return self.nothing_left(0);
                }
                CoreExpr::Jump { to, args } => return self.jump(*to, args),
            }
        }
    }

    fn arm(&mut self, e: &'p CoreExpr<Counted>, enter: Enter<'p>) {
        let (mark, level) = (self.trail.len(), self.level);
        self.todo.push(Todo::Arm {
            mark,
            level,
            e,
            enter,
        });
    }

    fn atom(&mut self, rhs: &Atom<Counted>) -> R<()> {
        match rhs {
            Atom::Call { callee, args } => {
                let lent = self.callee(*callee, args.len())?;
                if self.results_of(*callee)? != Gives::One {
                    return Err(Wrong::Results(*callee));
                }
                if let Some(f) = callee.operand() {
                    self.pass(f, Takes::Keeps)?;
                }
                return self.pass_all(args, lent);
            }
            Atom::Closure { func_idx, .. } => {
                let there = self.program.fns.get(*func_idx);
                let there = there.ok_or(Wrong::NoFunction(*func_idx))?;
                if !there.lent().none() {
                    return Err(Wrong::LentTo(*func_idx));
                }
                if there.core.results != Results::One {
                    return Err(Wrong::Worker(*func_idx));
                }
            }
            Atom::PrimOp { op, args } => self.part(*op, args)?,
            Atom::Load(Load::Capture(_) | Load::SelfClosure) if !self.lent.none() => {
                return Err(Wrong::NoClosure);
            }
            Atom::Local(_)
            | Atom::Const(_)
            | Atom::Load(_)
            | Atom::Nil
            | Atom::Bool(_)
            | Atom::Ctor { .. }
            | Atom::Update { .. }
            | Atom::Intrinsic { .. } => {}
        }
        let mut passed = Ok(());
        rhs.for_each_use(|x, takes| {
            if passed.is_ok() {
                passed = self.pass(x, takes);
            }
        });
        passed
    }

    /// Read the part `bind` without a reference, as `x` is that it is read of.
    fn lent_part(&self, x: Use, bind: &CoreBind, rhs: &Atom<Counted>) -> R<()> {
        self.read(x.local)?;
        if self.program.pool.repr(bind.ty)? == Repr::Word {
            return Err(Wrong::Marked(x, Takes::Looks));
        }
        if let Atom::PrimOp { op, args } = rhs {
            self.part(*op, args)?;
        }
        match self.local(x.local).is {
            Is::Lent => Ok(()),
            Is::Owned | Is::Plain | Is::Word | Is::Unbound | Is::Gone => {
                Err(Wrong::NotLent(x.local))
            }
        }
    }

    /// Whether what `op` reads a part of has that part, where a case or its type says what it
    /// is. The simplifier may know it of a value that no case is of.
    fn part(&self, op: PrimOp, args: &[Use]) -> R<()> {
        let [x] = args else {
            return Ok(());
        };
        if let PrimOp::Field(i) = op
            && let Some(v) = self.known(x.local)
            && usize::from(i) >= self.fields(v).unwrap_or(0)
        {
            return Err(Wrong::NoPart(x.local, i));
        }
        if let PrimOp::TupleField(i) = op
            && let Some(ty) = self.local(x.local).ty
            && let Some(len) = self.program.pool.tuple_len(ty)?
            && usize::from(i) >= len
        {
            return Err(Wrong::NoPart(x.local, i));
        }
        Ok(())
    }

    /// Whether `callee` can be called with so many arguments. Gives those that are lent to it.
    fn callee(&self, callee: Callee<Counted>, args: usize) -> R<Lent> {
        let (want, lent) = match callee {
            Callee::Known(f) => match self.program.fns.get(f) {
                Some(f) => (Some(f.core.params.len()), f.lent()),
                None => (None, Lent::NONE),
            },
            Callee::Self_ => (self.own_params, self.lent),
            Callee::Local(_) => (Some(args), Lent::NONE),
        };
        if want == Some(args) {
            Ok(lent)
        } else {
            Err(Wrong::Call(callee))
        }
    }

    /// What `callee` gives back. A function value gives one value.
    fn results_of(&self, callee: Callee<Counted>) -> R<Gives> {
        match callee {
            Callee::Known(f) => match self.program.fns.get(f) {
                Some(f) => self.gives(&f.core.results),
                None => Err(Wrong::Call(callee)),
            },
            Callee::Self_ => Ok(self.own_results.clone()),
            Callee::Local(_) => Ok(Gives::One),
        }
    }

    fn open(&mut self, cell: LocalId, whole: Whole, fields: &[(u16, CoreBind)]) -> R<()> {
        let is = match self.known(cell) {
            Some(said) => Some(Whole::Ctor(said)),
            None => self.only(cell)?,
        };
        let in_order = fields.is_sorted_by(|(a, _), (b, _)| a < b);
        let last = fields.last().map(|(field, _)| usize::from(*field));
        let all = match whole {
            Whole::Ctor(variant) => self.fields(variant),
            Whole::Tuple(len) => Some(len),
        };
        if is != Some(whole) || !in_order || last.is_none() || last >= all {
            return Err(Wrong::Opened(cell, whole));
        }
        self.end(cell)?;
        fields.iter().try_for_each(|(_, b)| self.bind(b))
    }

    /// How many fields `v` has.
    fn fields(&self, v: VariantRef) -> Option<usize> {
        let names = self.program.types.get(&v.type_id)?;
        let names = names.variants.get(usize::from(v.variant_idx))?;
        Some(names.fields.len())
    }

    fn fact(&self, at: usize) -> Option<Fact<'p>> {
        at.checked_sub(1).and_then(|i| self.facts.get(i)).copied()
    }

    /// What the cases around say of `l`, the innermost first.
    fn said(&self, l: LocalId) -> impl Iterator<Item = Says<'p>> {
        let mut at = self.local(l).fact;
        std::iter::from_fn(move || {
            let fact = self.fact(at)?;
            at = fact.around;
            Some(fact.says)
        })
    }

    /// The constructor that `l` is, when a case is for that alone.
    fn known(&self, l: LocalId) -> Option<VariantRef> {
        self.said(l).find_map(|says| match says {
            Says::OneOf(type_id, [v]) => Some(VariantRef {
                type_id,
                variant_idx: *v,
            }),
            Says::OneOf(..) | Says::NoneOf(..) => None,
        })
    }

    /// What `l` is, when its type says it: a tuple, or the one constructor that there is.
    fn only(&self, l: LocalId) -> R<Option<Whole>> {
        let Some(ty) = self.local(l).ty else {
            return Ok(None);
        };
        if let Some(len) = self.program.pool.tuple_len(ty)? {
            return Ok(Some(Whole::Tuple(len)));
        }
        let of = self.program.pool.con_id(ty)?;
        let only = of.filter(|id| self.sizes.get(id).is_some_and(|sizes| sizes.all == 1));
        Ok(only.map(|type_id| {
            Whole::Ctor(VariantRef {
                type_id,
                variant_idx: 0,
            })
        }))
    }

    fn switch(
        &mut self,
        scrut: LocalId,
        cases: &'p Cases<CoreExpr<Counted>>,
        default: Option<&'p CoreExpr<Counted>>,
    ) -> R<()> {
        let wrong = Wrong::Cases(scrut);
        let Cases::Variant { ty, arms } = cases else {
            let once = match cases {
                Cases::Variant { .. } => true,
                Cases::Int(arms) => once_each(arms).is_some(),
                Cases::Float(arms) => once_each(arms).is_some(),
                Cases::Text(arms) => once_each(arms).is_some(),
            };
            if !once || default.is_none() {
                return Err(wrong);
            }
            for e in default.into_iter().chain(cases.arms().into_iter().rev()) {
                self.arm(e, Enter::Nothing);
            }
            return Ok(());
        };
        // One with no cases says nothing, and may be on a type that the program does not list.
        if let (true, Some(e)) = (arms.is_empty(), default) {
            self.arm(e, Enter::Nothing);
            return Ok(());
        }
        let sizes = self.sizes.get(ty).copied().ok_or(wrong.clone())?;
        let named = once_each(arms).ok_or(wrong.clone())?;
        let last = named.last().map(|v| usize::from(*v));
        if last >= Some(sizes.all) || default.is_none() && named.len() < sizes.all {
            return Err(wrong);
        }
        // What every variant is named for has no other.
        if let Some(e) = default.filter(|_| named.len() < sizes.all) {
            self.arm(e, Enter::Case(scrut, Says::NoneOf(*ty, arms)));
        }
        for (variants, e) in arms.iter().rev() {
            self.arm(e, Enter::Case(scrut, Says::OneOf(*ty, variants)));
        }
        Ok(())
    }

    /// Come into a branch. Gives whether anything can.
    fn enter(&mut self, enter: Enter<'p>) -> R<bool> {
        match enter {
            Enter::Nothing => {}
            Enter::Case(scrut, says) => {
                if !self.can_be(scrut, says) {
                    return Ok(false);
                }
                let Local { is, fact, .. } = self.local(scrut);
                let local = scrut;
                self.trail.push(Was { local, is, fact });
                self.facts.push(Fact { says, around: fact });
                let at = self.facts.len();
                if let Some(local) = self.locals.get_mut(index(scrut)) {
                    local.fact = at;
                }
                if is == Is::Owned && self.is_plain(says) {
                    self.put(scrut, Is::Plain);
                }
            }
            Enter::Hit { op, args, binds } => {
                for (i, x) in args.iter().enumerate() {
                    match op.takes(i) {
                        Takes::Looks | Takes::Shares => self.read(x.local)?,
                        Takes::Keeps => self.pass(*x, Takes::Keeps)?,
                    }
                }
                binds.iter().flatten().try_for_each(|b| self.bind(b))?;
            }
        }
        Ok(true)
    }

    /// Whether a value of which `says` says what it is can be a constructor that the cases
    /// around leave it.
    fn can_be(&self, scrut: LocalId, says: Says<'p>) -> bool {
        let around: Vec<Says<'p>> = self.said(scrut).collect();
        if around.is_empty() {
            return true;
        }
        let all_leave = |v: &u16| around.iter().chain([&says]).all(|says| says.leaves(*v));
        let named = around.iter().chain([&says]).find_map(|says| match says {
            Says::OneOf(_, variants) => Some(*variants),
            Says::NoneOf(..) => None,
        });
        match named {
            Some(variants) => variants.iter().any(all_leave),
            // There are cases for some others. Whether there is one more is not asked.
            None => true,
        }
    }

    /// Whether each variant that `says` leaves has no fields.
    fn is_plain(&self, says: Says<'p>) -> bool {
        let fields = |type_id, variant_idx| {
            let v = VariantRef {
                type_id,
                variant_idx,
            };
            self.fields(v).unwrap_or(0)
        };
        match says {
            Says::OneOf(ty, variants) => variants.iter().all(|v| fields(ty, *v) == 0),
            Says::NoneOf(ty, arms) => {
                let named = arms.iter().flat_map(|(variants, _)| variants);
                let with_fields = named.filter(|v| fields(ty, **v) > 0).count();
                let sizes = self.sizes.get(&ty);
                sizes.is_some_and(|sizes| sizes.with_fields == with_fields)
            }
        }
    }

    /// Whether the frame holds nothing that was bound in `level` bodies of joins or more.
    fn nothing_left(&self, level: usize) -> R<()> {
        let held = self.owned.get(level..).unwrap_or_default();
        if held.iter().all(|n| *n == 0) {
            return Ok(());
        }
        let left = self.named.iter().find(|l| {
            let local = self.local(**l);
            local.is == Is::Owned && local.level >= level
        });
        left.map_or(Ok(()), |l| Err(Wrong::Left(*l)))
    }

    /// Go on with the join `to`. Nothing that was bound in its body is left, and of what was
    /// bound in front of it the same as by any other jump there. What is plain by one may
    /// have ended by another.
    fn jump(&mut self, to: JoinId, args: &'p [Use]) -> R<()> {
        let join = self.joins.get(&to).ok_or(Wrong::NoJoin(to))?;
        let level = join.level.ok_or(Wrong::NoJoin(to))?;
        if join.params.len() != args.len() {
            return Err(Wrong::JumpArgs(to));
        }
        for x in args {
            self.pass(*x, Takes::Keeps)?;
        }
        self.nothing_left(level)?;
        let Some(join) = self.joins.get_mut(&to) else {
            return Err(Wrong::NoJoin(to));
        };
        let locals = &self.locals;
        let is = |l: &LocalId| locals.get(index(*l)).map_or(Is::Unbound, |of| of.is);
        let Some(left) = &mut join.left else {
            let changed = self.trail.get(join.mark..).unwrap_or_default();
            let around = changed.iter().map(|was| was.local).filter(|l| {
                let local = locals.get(index(*l));
                local.is_some_and(|local| local.level < level)
            });
            let mut around: Vec<LocalId> = around.collect();
            around.sort_unstable();
            around.dedup();
            let of = |want| {
                let all = around.iter().copied();
                all.filter(|l| is(l) == want).collect()
            };
            join.left = Some(Left {
                gone: of(Is::Gone),
                plain: of(Is::Plain),
            });
            return Ok(());
        };
        // One that was plain by every jump so far has ended by them when it has by this.
        for l in std::mem::take(&mut left.plain) {
            match is(&l) {
                Is::Plain => left.plain.push(l),
                Is::Gone => left.gone.push(l),
                Is::Owned | Is::Unbound | Is::Word | Is::Lent => {}
            }
        }
        let mut ended = 0usize;
        for l in &left.gone {
            match is(l) {
                Is::Gone => ended = ended.saturating_add(1),
                Is::Plain => {}
                Is::Owned | Is::Unbound | Is::Word | Is::Lent => {
                    return Err(Wrong::JumpsDiffer(to));
                }
            }
        }
        let all: usize = self.gone.iter().take(level).sum();
        if all.checked_sub(join.gone) == Some(ended) {
            Ok(())
        } else {
            Err(Wrong::JumpsDiffer(to))
        }
    }

    /// Come to the continuation of `id`, as the jumps there leave it. Gives whether any does.
    fn enter_cont(&mut self, id: JoinId) -> R<bool> {
        let Some(join) = self.joins.get_mut(&id) else {
            return Err(Wrong::NoJoin(id));
        };
        let level = join.level.take().unwrap_or(0);
        let (mark, params, left) = (join.mark, join.params, join.left.take());
        self.undo(mark);
        self.level = level.saturating_sub(1);
        let Some(Left { gone, plain }) = left else {
            return Ok(false);
        };
        gone.into_iter().for_each(|l| self.set(l, Is::Gone));
        plain.into_iter().for_each(|l| self.set(l, Is::Plain));
        params.iter().try_for_each(|p| self.bind(p))?;
        Ok(true)
    }
}

/// What `rhs` reads a part of that is lent.
fn part_of(rhs: &Atom<Counted>) -> Option<Use> {
    if let Atom::PrimOp {
        op: PrimOp::Field(_) | PrimOp::TupleField(_),
        args,
    } = rhs
        && let [x] = args.as_slice()
        && x.pass == Pass::Part
    {
        return Some(*x);
    }
    None
}

fn index(l: LocalId) -> usize {
    l.0 as usize
}

/// Every value that `arms` name, in order, when each is there once and each arm is for one.
fn once_each<K: Copy + Ord, E>(arms: &Arms<K, E>) -> Option<Vec<K>> {
    let mut keys: Vec<K> = arms.iter().flat_map(|(keys, _)| keys).copied().collect();
    keys.sort_unstable();
    let empty = arms.iter().any(|(keys, _)| keys.is_empty());
    (!empty && keys.is_sorted_by(|a, b| a < b)).then_some(keys)
}

/// Whether a probe for `op` has so many operands and places for what it finds.
fn probe_fits(op: ProbeOp, args: usize, binds: usize) -> bool {
    match op {
        ProbeOp::ArrayGet | ProbeOp::MapGet => args == 2 && binds == 1,
        ProbeOp::ArraySlice | ProbeOp::ArraySet | ProbeOp::ArraySwap => args == 3 && binds == 1,
        ProbeOp::ArrayUncons => args == 1 && binds == 2,
        ProbeOp::ArraySplit { len, more, from } => {
            let found = u32::try_from(binds).ok();
            let found = found.and_then(|n| n.checked_sub(u32::from(more)));
            let end = found.and_then(|n| n.checked_add(from));
            args == 1 && end.is_some_and(|end| end <= len)
        }
    }
}

fn lent_once(args: &[Use], lent: Lent) -> R<()> {
    let mut seen = BTreeSet::new();
    let mut lent = args.iter().enumerate().filter(|(i, _)| lent.has(*i));
    match lent.find(|(_, x)| !seen.insert(x.local)) {
        Some((_, x)) => Err(Wrong::LentTwice(x.local)),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests;
