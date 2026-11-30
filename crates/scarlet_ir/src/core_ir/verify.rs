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
    Arms, Atom, Callee, Cases, CoreBind, CoreExpr, CoreFn, Counted, FuncIdx, GlobalSlot, JoinId,
    LocalId, LoweredFn, Pass, PrimOp, ProbeOp, Program, Takes, Use, VariantRef,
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
    /// It is taken apart as what no case says it is, or into fields it has not.
    Opened(LocalId, VariantRef),
    /// It has no such part.
    NoPart(LocalId, u16),
    /// The cases of a switch on it are not its type's, or some are there twice or not at all.
    Cases(LocalId),
    /// A probe has not the operands it takes or not the places for what it finds.
    Probe(ProbeOp),
    /// There is no such function, or it takes another number of arguments.
    Call(Callee<Counted>),
    /// A closure is of no function.
    NoFunction(FuncIdx),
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
            Wrong::Opened(l, v) => {
                let VariantRef {
                    type_id,
                    variant_idx,
                } = v;
                write!(f, "{l} is taken apart as {}.{variant_idx}", type_id.0)
            }
            Wrong::NoPart(l, i) => write!(f, "{l} has no part {i}"),
            Wrong::Cases(l) => write!(f, "a switch on {l} has the wrong cases"),
            Wrong::Probe(op) => write!(f, "a probe {op:?} is of other operands"),
            Wrong::Call(callee) => write!(f, "a call of {callee} cannot be right"),
            Wrong::NoFunction(func) => write!(f, "there is no {func}"),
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
        self.core(core).map_err(|wrong| OwnershipError {
            module: f.module.clone(),
            name: f.name.clone(),
            wrong,
        })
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
        f.params.iter().try_for_each(|p| self.bind(p))?;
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

    fn bind(&mut self, b: &CoreBind) -> R<()> {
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
            Repr::Counted => Is::Owned,
        };
        self.set(b.id, is);
        Ok(())
    }

    /// Whether `l` can be read here.
    fn read(&self, l: LocalId) -> R<()> {
        match self.local(l).is {
            Is::Owned | Is::Plain | Is::Word => Ok(()),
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
                if self.local(x.local).is == Is::Owned {
                    self.set(x.local, Is::Gone);
                }
            }
            (Takes::Looks | Takes::Shares, Pass::Copy) | (Takes::Keeps, Pass::Lend) => {
                return Err(Wrong::Marked(x, takes));
            }
        }
        Ok(())
    }

    /// Pass `x` to what only looks at it and goes on in one of several ways. Each of these
    /// gives it up for itself.
    fn look(&self, x: Use) -> R<()> {
        self.read(x.local)?;
        match x.pass {
            Pass::Lend => Ok(()),
            Pass::Give | Pass::Copy => Err(Wrong::Marked(x, Takes::Looks)),
        }
    }

    /// End `l`, which the frame holds.
    fn end(&mut self, l: LocalId) -> R<()> {
        match self.local(l).is {
            Is::Owned => self.set(l, Is::Gone),
            Is::Plain => {}
            Is::Unbound | Is::Word | Is::Gone => return Err(Wrong::NotOwned(l)),
        }
        Ok(())
    }

    /// Walk the spine `e`, and leave its branches and continuations in [`Self::todo`].
    fn walk(&mut self, mut e: &'p CoreExpr<Counted>) -> R<()> {
        loop {
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    self.atom(rhs)?;
                    self.bind(bind)?;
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
                    variant,
                    fields,
                    body,
                    ..
                } => {
                    self.open(*cell, *variant, fields)?;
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
                    self.pass(*x, Takes::Keeps)?;
                    return self.nothing_left(0);
                }
                CoreExpr::TailCall { callee, args } => {
                    self.callee(*callee, args.len())?;
                    let all = callee.operand().into_iter().chain(args.iter().copied());
                    for x in all {
                        self.pass(x, Takes::Keeps)?;
                    }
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
            Atom::Call { callee, args } => self.callee(*callee, args.len())?,
            Atom::Closure { func_idx, .. } => {
                let there = self.program.fns.get(*func_idx);
                there.ok_or(Wrong::NoFunction(*func_idx))?;
            }
            Atom::PrimOp { op, args } => self.part(*op, args)?,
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

    /// Whether `callee` can be called with so many arguments.
    fn callee(&self, callee: Callee<Counted>, args: usize) -> R<()> {
        let want = match callee {
            Callee::Known(f) => self.program.fns.get(f).map(|f| f.core.params.len()),
            Callee::Self_ => self.own_params,
            Callee::Local(_) => Some(args),
        };
        if want == Some(args) {
            Ok(())
        } else {
            Err(Wrong::Call(callee))
        }
    }

    fn open(&mut self, cell: LocalId, variant: VariantRef, fields: &[(u16, CoreBind)]) -> R<()> {
        let known = self.known(cell) == Some(variant);
        let in_order = fields.is_sorted_by(|(a, _), (b, _)| a < b);
        let last = fields.last().map(|(field, _)| usize::from(*field));
        let all = self.fields(variant);
        if !known || !in_order || last.is_none() || last >= all {
            return Err(Wrong::Opened(cell, variant));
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
                Is::Owned | Is::Unbound | Is::Word => {}
            }
        }
        let mut ended = 0usize;
        for l in &left.gone {
            match is(l) {
                Is::Gone => ended = ended.saturating_add(1),
                Is::Plain => {}
                Is::Owned | Is::Unbound | Is::Word => return Err(Wrong::JumpsDiffer(to)),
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
        ProbeOp::ArraySlice | ProbeOp::ArraySet => args == 3 && binds == 1,
        ProbeOp::ArrayUncons => args == 1 && binds == 2,
        ProbeOp::ArraySplit { len, more, from } => {
            let found = u32::try_from(binds).ok();
            let found = found.and_then(|n| n.checked_sub(u32::from(more)));
            let end = found.and_then(|n| n.checked_add(from));
            args == 1 && end.is_some_and(|end| end <= len)
        }
    }
}

#[cfg(test)]
mod tests;
