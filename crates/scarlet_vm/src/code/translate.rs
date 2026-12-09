//! Core IR to instructions, over values that have no register yet.
//!
//! A value is a Core IR local, so `let %2 = IntAdd(%0, %1)` becomes `IntAdd`
//! of values 0 and 1 into 2.
//!
//! A `switch` with two outcomes becomes a test that jumps to the second, and one
//! with more becomes a jump by a table when that is not much longer than the cases
//! are many. Otherwise it is a test for each value, in order. A probe is one
//! instruction that goes on with the hit or jumps to the miss behind it, which
//! [`layout`](super::layout) may move out of the hit's way. A join's continuation is placed after its body, and a jump to it is a `Move` for each
//! parameter and a `Jump`. So every jump goes forward.
//!
//! A call names its callee in one of three ways. A function known when the
//! program loads is called by name, and that has an instruction for each number
//! of arguments up to three (`Call0` to `Call3`) and `Call` for more (`Call4` for four that it has
//! nothing to share of).
//! `CallSelf` is for a function that keeps the closure it runs as, and passes
//! it on, so a lambda calling itself still sees its captures. Any other
//! function calls itself by name. `CallValue` is for a function value in a
//! register. A call in tail position replaces the frame. One of a function
//! value is `TailCallValue`, and any other is [`Step::TailCall`], which is no
//! instruction: what it takes to make it depends on where its arguments are
//! ([`super::moves`]).

use std::collections::{BTreeSet, HashMap, HashSet};

use scarlet_ir::TypeId;
use scarlet_ir::core_ir::{
    Const, ConstId, CoreBind, FloatKey, FuncIdx, JoinId, Lent, Load, LocalId, MAX_PARAMS, Pass,
    PrimOp, ProbeOp, Use, VariantRef, Whole,
};
use scarlet_ir::intrinsic::Intrinsic;
use scarlet_ir::rty::{ForeignRTy, Prim, RTy, Repr, ResolvedPool};
use scarlet_ir::tivec::Idx;

use super::forms::Form;
use super::ins::{
    AnyDst, Arg, ArgList, Args, Assign, AssignList, BitsOp, CallArg, CallArgs, CallList, CaptureAt,
    Dead, Dst, DstList, FieldAt, Fields, Hit, HitList, Hits, Ins, IntSrc, IntTable, Joins, Label,
    Length, Lists, LookList, Looks, Makes, MaybeAnyHit, MaybeDst, MaybeHit, Near, Newline, On,
    OwnBack, OwnEntry, OwnRoom, Parts, PlaceList, RetGives, Role, Sets, Shared, Split, SplitWide,
    Src, Table, TailGives, Taken, TakenList, Takens, Uncounted4, VReg,
};
use super::{
    Arms, Atom, Callee, Cases, CoreExpr, CoreFn, ReadsClosure, Source, Tables, Unfit, Why, add,
    built,
};
use crate::array::End;
use crate::heap::{Ctor, Layout, Shape};
use crate::ops::{Arith, Compare, NumOp, Order};
use crate::stop::{Arity, Broken, Limit, Missing};
use crate::value::{Amount, Float, IntCase, SmallInt, Value};

/// One thing a function does, before its values have registers.
#[derive(Debug)]
pub(super) enum Step {
    Ins(Ins<VReg>),
    /// Where a value ends and has no instruction for it. What the frame does further on gives
    /// it up, or a `Drop` here ([`super::moves`]).
    End(VReg),
    /// A call in tail position to a function known when the program loads. It
    /// takes its arguments and runs nothing after it.
    TailCall {
        to: TailTo,
        args: Box<[VReg]>,
    },
}

/// The function that a [`Step::TailCall`] calls.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TailTo {
    /// The running one, as the same closure.
    Own,
    /// This one, by name.
    Func(FuncIdx),
}

impl Step {
    /// [`Ins::falls_through`].
    pub(super) fn falls_through(&self) -> bool {
        match self {
            Step::Ins(ins) => ins.falls_through(),
            Step::End(_) => true,
            Step::TailCall { .. } => false,
        }
    }

    /// Whether the run stops here.
    pub(super) fn stops(&self) -> bool {
        match self {
            Step::Ins(ins) => matches!(ins, Ins::Bad { .. }),
            Step::End(_) | Step::TailCall { .. } => false,
        }
    }

    /// [`Ins::operands`].
    pub(super) fn operands(&self, lists: &Lists<VReg>, f: &mut impl FnMut(VReg, Role)) {
        match self {
            Step::Ins(ins) => ins.operands(lists, f),
            Step::End(v) => f(*v, Role::Drop),
            Step::TailCall { args, .. } => args.iter().for_each(|a| f(*a, Role::Take)),
        }
    }

    /// [`Ins::targets`].
    pub(super) fn targets(&self, lists: &Lists<VReg>, f: &mut impl FnMut(Label)) {
        match self {
            Step::Ins(ins) => ins.targets(lists, f),
            Step::End(_) | Step::TailCall { .. } => {}
        }
    }
}

/// What a function does before its values have registers.
pub(super) struct Draft {
    pub(super) steps: Vec<Step>,
    pub(super) lists: Lists<VReg>,
    /// Where each label is, as the number of the step it stands at.
    pub(super) labels: Vec<usize>,
    /// One past the highest value the function names.
    pub(super) values: u32,
    pub(super) params: Vec<VReg>,
    /// Each label that only a switch jumps to, and only for constructors with no fields. What the
    /// switch is on is no cell there.
    pub(super) words: Vec<Label>,
    /// What each value may be by its type, by the value's number, and nothing that has a count
    /// when it is a constant. A number that no value has says nothing.
    pub(super) kinds: Vec<Option<Makes>>,
    /// Whether each value, by its number, is a string or an Int. No handle closes where one
    /// of those ends.
    pub(super) closes_nothing: Vec<bool>,
    /// Whether the type of each local, by its number, says that it holds no handle.
    pub(super) quiet: Vec<bool>,
    /// What it reads of the closure it runs as.
    pub(super) closure: ReadsClosure,
    /// The parameters that are lent to it.
    pub(super) lent: Lent,
    /// The misses of its probes that have the steps of a join or of another miss
    /// behind them.
    pub(super) misses: Vec<Miss>,
    /// How many slots its frame has.
    pub(super) slots: usize,
    /// The first value that is in a register only around one instruction, for which it comes
    /// out of a slot or goes to one ([`super::spill`]).
    pub(super) brief: VReg,
}

/// How a cell of many fields is made and taken apart.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Cells {
    /// By one instruction.
    Whole,
    /// So many fields at a time, so that no instruction needs a register for each.
    InPieces(usize),
}

/// The steps of a probe's miss. Nothing but the probe goes to them.
#[derive(Debug, Clone, Copy)]
pub(super) struct Miss {
    pub(super) from: Label,
    /// The first that is not one of them.
    pub(super) to: Label,
}

/// The instructions for `core`. `this` is the function's own index, when it
/// has one.
pub(super) fn translate<'c, 'p>(
    source: &'c Source<'p>,
    core: &'c CoreFn,
    this: Option<FuncIdx>,
    lent: Lent,
    cells: Cells,
    tables: &'c mut Tables<'p>,
) -> Result<Draft, Unfit> {
    let survey = survey(core);
    let values = match survey.highest {
        None => 0,
        Some(h) => h.checked_add(1).ok_or(Unfit::TooMany(Limit::Values))?,
    };
    let mut kinds = survey.kinds(&source.program.pool, values)?;
    for (i, p) in core.params.iter().enumerate() {
        if let Some(kind) = kinds.get_mut(p.id.0 as usize)
            && lent.has(i)
        {
            *kind = kind.map(lent_to);
        }
    }
    let closes_nothing = survey.closes_nothing(&source.program.pool, values)?;
    let quiet = survey.quiet(&source.program.pool, values)?;
    let mut t = Translator {
        source,
        this,
        cells,
        tables,
        values,
        kinds,
        closes_nothing,
        steps: Vec::new(),
        lists: Lists::default(),
        labels: Vec::new(),
        landed: None,
        came_by: None,
        joins: HashMap::new(),
        words: Vec::new(),
        closure: survey.closure,
        reads: survey.reads,
        numbers: HashMap::new(),
        int_bits: HashSet::new(),
        long_texts: HashSet::new(),
        misses: Vec::new(),
        no_arm: None,
    };
    t.expr(&core.body, None)?;
    if let Some(no_arm) = t.no_arm {
        t.place(no_arm);
        let bad = t.broken(Broken::NoArm)?;
        t.push(bad);
    }
    let labels: Option<Vec<usize>> = t.labels.into_iter().collect();
    Ok(Draft {
        steps: t.steps,
        lists: t.lists,
        labels: labels.ok_or(Unfit::Broken(Broken::NoPlace))?,
        values: t.values,
        params: core.params.iter().map(|p| of(p.id)).collect(),
        words: t.words,
        kinds: t.kinds,
        closes_nothing: t.closes_nothing,
        quiet,
        closure: t.closure,
        lent,
        misses: t.misses,
        slots: 0,
        brief: VReg(t.values),
    })
}

fn of(local: LocalId) -> VReg {
    VReg(local.0)
}

fn src(x: Use) -> Src<VReg> {
    Src(of(x.local))
}

/// `dst`, for an instruction that may give up what is there.
fn any(dst: Dst<VReg>) -> AnyDst<VReg> {
    AnyDst::fresh(dst.0)
}

fn int(x: Use) -> IntSrc<VReg> {
    IntSrc::kept(of(x.local))
}

/// Whether the compiler gives `x` up where it is used.
fn given(x: Use) -> bool {
    match x.pass {
        Pass::Give => true,
        Pass::Lend | Pass::Copy | Pass::Part => false,
    }
}

/// What one that may be `kind` by its type is when it is lent to the frame.
fn lent_to(kind: Makes) -> Makes {
    kind.min(Makes::Lent)
}

/// A number the program spells, which an operator's instruction can hold.
#[derive(Clone, Copy)]
enum Number {
    Int(SmallInt),
    Float(Float),
}

/// A join, for the jumps to it.
#[derive(Clone, Copy)]
struct Join<'c> {
    /// Where its continuation is.
    to: Label,
    params: &'c [CoreBind],
}

struct Translator<'c, 'p> {
    source: &'c Source<'p>,
    this: Option<FuncIdx>,
    cells: Cells,
    tables: &'c mut Tables<'p>,
    /// [`Draft::values`].
    values: u32,
    /// [`Draft::kinds`].
    kinds: Vec<Option<Makes>>,
    /// [`Draft::closes_nothing`].
    closes_nothing: Vec<bool>,
    steps: Vec<Step>,
    lists: Lists<VReg>,
    /// Where each label is, once it is placed.
    labels: Vec<Option<usize>>,
    /// Where the last label was placed.
    landed: Option<usize>,
    /// The step where the last `else` or miss starts, or what comes next where a test fails, and
    /// the step that jumps there, which no other does.
    came_by: Option<(usize, usize)>,
    /// The joins in scope, for the jumps to them.
    joins: HashMap<JoinId, Join<'c>>,
    /// [`Draft::words`].
    words: Vec<Label>,
    /// [`Draft::closure`].
    closure: ReadsClosure,
    /// How many times each local is read.
    reads: HashMap<LocalId, u32>,
    /// Each local met so far that is a constant number.
    numbers: HashMap<LocalId, Number>,
    /// Each local met so far that is the bits of one Int.
    int_bits: HashSet<LocalId>,
    /// Each local met so far that is a string of more than a word, which the program spells.
    long_texts: HashSet<LocalId>,
    /// [`Draft::misses`].
    misses: Vec<Miss>,
    /// Where the probes that cannot miss go when they do, behind everything else.
    no_arm: Option<Label>,
}

impl<'c, 'p> Translator<'c, 'p> {
    /// `x`, for an instruction that hands it on. One that has no count is as good as given. The
    /// compiler says so of what its type says it of, and a constant small Int is one too.
    fn arg(&self, x: Use) -> Arg<VReg> {
        let uncounted = self.kinds.get(x.local.0 as usize) == Some(&Some(Makes::NoCell));
        Arg {
            reg: of(x.local),
            moved: given(x) || uncounted,
        }
    }

    /// `x`, for a call by name.
    fn call_arg(&self, x: Use) -> CallArg<VReg> {
        let Arg { reg, moved } = self.arg(x);
        match x.pass {
            Pass::Lend => CallArg::lends(reg),
            Pass::Give | Pass::Copy | Pass::Part if moved => CallArg::takes(reg),
            Pass::Give | Pass::Copy | Pass::Part => CallArg::shares(reg),
        }
    }

    /// Whether `x` is lent to the frame.
    fn is_lent(&self, x: Use) -> bool {
        self.kinds.get(x.local.0 as usize) == Some(&Some(Makes::Lent))
    }

    fn small(&self, x: Use) -> Option<SmallInt> {
        match self.numbers.get(&x.local)? {
            Number::Int(n) => Some(*n),
            Number::Float(_) => None,
        }
    }

    fn float(&self, x: Use) -> Option<Float> {
        match self.numbers.get(&x.local)? {
            Number::Float(x) => Some(*x),
            Number::Int(_) => None,
        }
    }

    /// `a op b` on two Ints into `dst`. The instruction holds `b` when it is
    /// a constant, or else `a` when it is one, if there is an instruction that
    /// holds that side.
    fn int_arith(&self, dst: Dst<VReg>, op: Arith, a: Use, b: Use) -> Ins<VReg> {
        let held = match (self.small(a), self.small(b)) {
            (_, Some(k)) => int_arith_k(op, dst, int(a), k),
            (Some(k), None) if op.commutes() => int_arith_k(op, dst, int(b), k),
            (Some(k), None) => int_arith_k_first(op, dst, k, int(b)),
            (None, None) => None,
        };
        held.unwrap_or_else(|| int_arith(op, dst, int(a), int(b)))
    }

    fn int_compare(&self, dst: Dst<VReg>, op: Compare, a: Use, b: Use) -> Ins<VReg> {
        match (self.small(a), self.small(b)) {
            (_, Some(k)) => int_compare_k(op, dst, int(a), k),
            (Some(k), None) => int_compare_k(op.swapped(), dst, int(b), k),
            (None, None) => int_compare(op, dst, int(a), int(b)),
        }
    }

    /// [`Self::int_arith`], on two Floats.
    fn float_arith(&self, dst: Dst<VReg>, op: Arith, a: Use, b: Use) -> Ins<VReg> {
        let held = match (self.float(a), self.float(b)) {
            (_, Some(k)) => float_arith_k(op, dst, src(a), k),
            (Some(k), None) if op.commutes() => float_arith_k(op, dst, src(b), k),
            (Some(k), None) => float_arith_k_first(op, dst, k, src(b)),
            (None, None) => None,
        };
        held.unwrap_or_else(|| float_arith(op, dst, src(a), src(b)))
    }

    fn float_order(&self, dst: Dst<VReg>, op: Order, a: Use, b: Use) -> Ins<VReg> {
        match (self.float(a), self.float(b)) {
            (_, Some(k)) => float_order_k(op, dst, src(a), k),
            (Some(k), None) => float_order_k(op.swapped(), dst, src(b), k),
            (None, None) => float_order(op, dst, src(a), src(b)),
        }
    }

    fn label(&mut self) -> Result<Label, Unfit> {
        add(&mut self.labels, None).map(Label)
    }

    /// [`Self::no_arm`].
    fn no_arm(&mut self) -> Result<Label, Unfit> {
        if let Some(to) = self.no_arm {
            return Ok(to);
        }
        let to = self.label()?;
        self.no_arm = Some(to);
        Ok(to)
    }

    /// Put `l` at the next step.
    fn place(&mut self, l: Label) {
        let here = self.steps.len();
        if let Some(at) = self.labels.get_mut(l.0 as usize) {
            *at = Some(here);
        }
        self.landed = Some(here);
    }

    /// Have `ins` run next, or the one that does the same and has nothing to share.
    fn push(&mut self, ins: Ins<VReg>) {
        let taking = ins.taking();
        self.steps.push(Step::Ins(taking.unwrap_or(ins)));
    }

    fn bad(&mut self, why: Why) -> Result<Ins<VReg>, Unfit> {
        let why = self.tables.why(why)?;
        Ok(Ins::Bad { why })
    }

    fn broken(&mut self, why: Broken) -> Result<Ins<VReg>, Unfit> {
        self.bad(Why::Broken(why))
    }

    /// `uses` held in the instruction, or as a list when they do not fit.
    fn args<const N: usize>(&mut self, uses: &[Use]) -> Result<Passed<N>, Unfit> {
        let args: Vec<Arg<VReg>> = uses.iter().map(|x| self.arg(*x)).collect();
        Ok(match Args::new(&args) {
            Some(args) => Fit::Inline(args),
            None => Fit::Listed(self.arg_list(args)?),
        })
    }

    /// The same, when there are so few that there is an instruction for that.
    fn few_args<const N: usize>(&mut self, uses: &[Use]) -> Option<Args<VReg, N>> {
        let args: Vec<Arg<VReg>> = uses.iter().map(|x| self.arg(*x)).collect();
        Args::new(&args)
    }

    fn arg_list(&mut self, args: Vec<Arg<VReg>>) -> Result<ArgList, Unfit> {
        add(&mut self.lists.args, args.into()).map(ArgList)
    }

    fn reg_list(&mut self, regs: &[VReg]) -> Result<u32, Unfit> {
        add(&mut self.lists.regs, regs.into())
    }

    /// The call of `callee`, which gives back the parts of a tuple, that puts each in its one of
    /// `binds`. A part that nothing reads has no register, and the return gives it up.
    fn call_parts(
        &mut self,
        binds: &[CoreBind],
        callee: &Callee,
        args: &[Use],
    ) -> Result<Ins<VReg>, Unfit> {
        let func = match self.calls(callee, args.len())? {
            Calls::Func(func) => func,
            Calls::Own(this) if !self.closure.keeps() => this,
            Calls::Own(_) | Calls::Value(_) => return self.broken(Broken::Results),
            Calls::Bad(bad) => return Ok(bad),
        };
        let read = |b: &CoreBind| self.reads.get(&b.id).is_some_and(|n| *n > 0);
        // What it binds says which line it is ([`LoweredFn::within`]), so one is there.
        let first = binds.first().filter(|_| !binds.iter().any(read));
        let dst = |b: &CoreBind| {
            let there = read(b) || first.is_some_and(|first| first.id == b.id);
            MaybeDst::new(there.then_some(of(b.id)))
        };
        let dsts: Vec<MaybeDst<VReg>> = binds.iter().map(dst).collect();
        let args: Vec<CallArg<VReg>> = args.iter().map(|x| self.call_arg(*x)).collect();
        let args = add(&mut self.lists.calls, args.into()).map(CallList)?;
        let (own, to) = (OwnRoom::ALL, super::ins::Callee(func));
        Ok(match Parts::new(&dsts) {
            Some(dsts) => Ins::CallParts {
                dsts,
                own,
                to,
                args,
            },
            None => Ins::CallPartsWide {
                dsts: add(&mut self.lists.dsts, dsts.into()).map(DstList)?,
                own,
                to,
                args,
            },
        })
    }

    /// The return of the parts in `values`. Each is taken from a register of its own.
    fn ret_parts(&mut self, values: &[Use]) -> Result<Ins<VReg>, Unfit> {
        if self.closure.keeps() {
            return self.broken(Broken::Results);
        }
        let mut srcs = Vec::with_capacity(values.len());
        for x in values {
            srcs.push(match x.pass {
                Pass::Give if !self.is_lent(*x) => of(x.local),
                Pass::Give | Pass::Copy | Pass::Lend | Pass::Part => self.handed(*x)?.0,
            });
        }
        let gone = RetGives::default();
        Ok(match Takens::new(&srcs) {
            Some(srcs) => Ins::RetParts { srcs, gone },
            None => Ins::RetPartsWide {
                srcs: self.reg_list(&srcs).map(TakenList)?,
                gone,
            },
        })
    }

    /// What a call of `func` with `got` arguments is instead, when the program
    /// has no such function or it takes another number of them.
    fn bad_call(&mut self, func: FuncIdx, got: usize) -> Result<Option<Ins<VReg>>, Unfit> {
        let why = match self.source.program.fns.get(func) {
            None => Why::Missing(Missing::NoFunc(func)),
            Some(f) if f.core.params.len() != got => Why::Broken(Broken::CallArity {
                func: format!("{}.{}", f.module, f.name),
                got,
                want: f.core.params.len(),
            }),
            Some(_) => return Ok(None),
        };
        self.bad(why).map(Some)
    }

    /// The call of `callee` that puts its result in `dst`.
    fn call(&mut self, dst: Dst<VReg>, callee: &Callee, args: &[Use]) -> Result<Ins<VReg>, Unfit> {
        let own = OwnRoom::ALL;
        Ok(match self.calls(callee, args.len())? {
            Calls::Func(func) => self.call_by_name(dst, func, args)?,
            Calls::Own(this) if !self.closure.keeps() => self.call_by_name(dst, this, args)?,
            Calls::Own(_) => {
                let to = OwnEntry;
                match self.args(args)? {
                    Fit::Inline(args) => Ins::CallSelf { dst, own, to, args },
                    Fit::Listed(args) => Ins::CallSelfWide { dst, own, to, args },
                }
            }
            Calls::Value(callee) => self.call_value(dst, callee, args)?,
            Calls::Bad(bad) => bad,
        })
    }

    /// The call of the value in `callee` that puts its result in `dst`.
    fn call_value(
        &mut self,
        dst: Dst<VReg>,
        callee: Arg<VReg>,
        args: &[Use],
    ) -> Result<Ins<VReg>, Unfit> {
        let own = OwnRoom::ALL;
        if let Some(args) = self.few_args(args) {
            let back = OwnBack(dst.0, own);
            return Ok(Ins::CallValueFew { back, callee, args });
        }
        Ok(match self.args(args)? {
            Fit::Inline(args) => Ins::CallValue {
                dst,
                callee,
                args,
                own,
            },
            Fit::Listed(args) => Ins::CallValueWide {
                dst,
                callee,
                args,
                own,
            },
        })
    }

    /// The call of `callee` that takes over the frame.
    fn tail_call(&mut self, callee: &Callee, args: &[Use]) -> Result<Step, Unfit> {
        let to = match self.calls(callee, args.len())? {
            Calls::Func(func) => TailTo::Func(func),
            Calls::Own(_) => TailTo::Own,
            Calls::Value(callee) => {
                let gone = TailGives::default();
                if let Some(args) = self.few_args(args) {
                    return Ok(Step::Ins(Ins::TailCallValueFew { callee, args, gone }));
                }
                return Ok(Step::Ins(match self.args(args)? {
                    Fit::Inline(args) => Ins::TailCallValue { callee, args, gone },
                    Fit::Listed(args) => Ins::TailCallValueWide { callee, args, gone },
                }));
            }
            Calls::Bad(bad) => return Ok(Step::Ins(bad)),
        };
        let mut regs = Vec::with_capacity(args.len());
        for x in args {
            regs.push(match x.pass {
                // It gets a reference first.
                Pass::Copy if self.is_lent(*x) => self.handed(*x)?.0,
                Pass::Copy | Pass::Lend | Pass::Give | Pass::Part => of(x.local),
            });
        }
        let args = regs.into();
        Ok(Step::TailCall { to, args })
    }

    /// What a call of `callee` with `got` arguments calls.
    fn calls(&mut self, callee: &Callee, got: usize) -> Result<Calls, Unfit> {
        if got > MAX_PARAMS {
            return Err(Unfit::TooMany(Limit::Arguments));
        }
        let (func, calls) = match (*callee, self.this) {
            (Callee::Known(func), _) => (func, Calls::Func(func)),
            (Callee::Self_, Some(this)) => (this, Calls::Own(this)),
            (Callee::Self_, None) => {
                return self.broken(Broken::ToplevelCallsSelf).map(Calls::Bad);
            }
            (Callee::Local(f), _) => return Ok(Calls::Value(self.arg(f))),
        };
        let bad = self.bad_call(func, got)?;
        Ok(bad.map_or(calls, Calls::Bad))
    }

    /// The call to `func` that puts its result in `dst`.
    fn call_by_name(
        &mut self,
        dst: Dst<VReg>,
        func: FuncIdx,
        args: &[Use],
    ) -> Result<Ins<VReg>, Unfit> {
        let (own, to) = (OwnRoom::ALL, super::ins::Callee(func));
        let back = OwnBack(dst.0, own);
        Ok(match *args {
            [] => Ins::Call0 { back, to },
            [a] => Ins::Call1Share {
                back,
                to,
                a: self.call_arg(a),
            },
            [a, b] => Ins::Call2Share {
                back,
                to,
                a: self.call_arg(a),
                b: self.call_arg(b),
            },
            [a, b, c] => Ins::Call3Share {
                back,
                to,
                a: self.call_arg(a),
                b: self.call_arg(b),
                c: self.call_arg(c),
            },
            _ => {
                let all: Vec<CallArg<VReg>> = args.iter().map(|x| self.call_arg(*x)).collect();
                let uncounted: Option<Vec<_>> = all.iter().map(|a| a.uncounted()).collect();
                if let Some(args) = uncounted.and_then(|all| Uncounted4::new(&all)) {
                    return Ok(Ins::Call4 { back, to, args });
                }
                match CallArgs::new(&all) {
                    Some(args) => Ins::Call { dst, own, to, args },
                    None => {
                        let args = add(&mut self.lists.calls, all.into()).map(CallList)?;
                        Ins::CallWide { dst, own, to, args }
                    }
                }
            }
        })
    }

    /// When the last instruction compares two numbers into `cond`, and the
    /// `if` on `cond` is all that reads it, take that instruction back and
    /// give the jump that does it. Constants may be made between the two,
    /// since a comparison reads none that comes after it, and what it does not
    /// read may end. Nothing may jump in
    /// between, or that jump would skip the comparison.
    fn take_comparison(&mut self, cond: LocalId, to: Label) -> Option<Ins<VReg>> {
        if self.reads.get(&cond) != Some(&1) {
            return None;
        }
        let quiet = |step: &mut Step| match step {
            Step::Ins(ins) => matches!(ins, Ins::Const { .. }),
            Step::End(_) => true,
            Step::TailCall { .. } => false,
        };
        let between = || self.steps.pop_if(quiet);
        let between: Vec<Step> = std::iter::from_fn(between).collect();
        let ended = between.iter().filter_map(|step| match step {
            Step::End(v) => Some(*v),
            Step::Ins(_) | Step::TailCall { .. } => None,
        });
        let ended: Vec<VReg> = ended.collect();
        let jumped_past = self.landed.is_some_and(|at| at >= self.steps.len());
        let jump = match self.steps.last() {
            Some(Step::Ins(compare)) if !jumped_past => jump_unless(compare, of(cond), to),
            Some(Step::Ins(_) | Step::End(_) | Step::TailCall { .. }) | None => None,
        };
        let jump = jump.filter(|jump| {
            let mut reads = false;
            jump.operands(&self.lists, &mut |v, _| reads |= ended.contains(&v));
            !reads
        });
        if jump.is_some() {
            self.steps.pop();
        }
        self.steps.extend(between.into_iter().rev());
        jump
    }

    /// Write `e`. The steps of a join or of a miss come behind it, at `behind`, when it
    /// says where.
    fn expr(&mut self, e: &'c CoreExpr, behind: Option<Label>) -> Result<(), Unfit> {
        let mut e = e;
        loop {
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    if let Atom::Const(c) = rhs {
                        let c = self.source.program.consts.get(c.index());
                        if let Some(n) = number(c) {
                            self.numbers.insert(bind.id, n);
                        }
                        if matches!(c, Some(Const::String(text)) if text.len() > 8) {
                            self.long_texts.insert(bind.id);
                        }
                    }
                    if let Atom::PrimOp { op, .. } = rhs
                        && *op == PrimOp::BinaryFromInt
                    {
                        self.int_bits.insert(bind.id);
                    }
                    let from = self.steps.len();
                    self.atom(of(bind.id), rhs)?;
                    let mut given = Vec::new();
                    rhs.for_each_use(|x, _| given.extend(self.ends(x)));
                    self.left(from, &mut given);
                    given.retain(|l| !self.end_here(*l));
                    self.give_up_all(&given);
                    e = body;
                }
                CoreExpr::LetParts {
                    binds,
                    callee,
                    args,
                    body,
                } => {
                    let from = self.steps.len();
                    let call = self.call_parts(binds, callee, args)?;
                    self.push(call);
                    let mut given = Vec::new();
                    let passed = callee.operand().into_iter().chain(args.iter().copied());
                    passed.for_each(|x| given.extend(self.ends(x)));
                    self.left(from, &mut given);
                    given.retain(|l| !self.end_here(*l));
                    self.give_up_all(&given);
                    e = body;
                }
                CoreExpr::SetGlobal { slot, value, body } => {
                    let src = self.arg(*value);
                    self.push(Ins::SetGlobal { slot: *slot, src });
                    e = body;
                }
                CoreExpr::Drop { locals, body, .. } => {
                    let mut counted = locals.clone();
                    counted.retain(|l| self.holds(*l));
                    counted.retain(|l| !self.end_here(*l));
                    self.give_up_all(&counted);
                    e = body;
                }
                // Every path through `body` ends in a return or a jump, so
                // the continuation after it is reached only by the jumps to it.
                CoreExpr::Join {
                    id,
                    params,
                    cont,
                    body,
                } => {
                    let to = self.label()?;
                    self.joins.insert(*id, Join { to, params });
                    self.expr(body, Some(to))?;
                    self.place(to);
                    // It is in scope only in the body.
                    self.joins.remove(id);
                    e = cont;
                }
                CoreExpr::If { cond, then, els } => {
                    let to = self.label()?;
                    let jump = match self.take_comparison(cond.local, to) {
                        Some(jump) => jump,
                        None => Ins::JumpIfFalse {
                            cond: src(*cond),
                            to,
                        },
                    };
                    // An arm that only jumps is where the test jumps to, and the other comes next.
                    let jumps = matches!(**then, CoreExpr::Jump { .. }) && !only_jumps(els);
                    let other = jump_if(&jump).filter(|_| jumps);
                    let (jump, then, els) = match other {
                        Some(jump) => (jump, els, then),
                        None => (jump, then, els),
                    };
                    let from = self.steps.len();
                    self.push(jump);
                    self.expr(then, None)?;
                    self.place(to);
                    self.came_by = Some((self.steps.len(), from));
                    e = els;
                }
                CoreExpr::Probe {
                    op,
                    args,
                    binds,
                    hit,
                    miss,
                } => {
                    let from = self.steps.len();
                    let mut given: Vec<LocalId> =
                        args.iter().filter_map(|x| self.ends(*x)).collect();
                    // Where it cannot miss, the hit has nothing behind it.
                    if matches!(**miss, CoreExpr::NoArm) {
                        let to = self.no_arm()?;
                        let probe = self.probe(*op, args, binds, to)?;
                        self.push(probe);
                        self.left(from, &mut given);
                        self.give_up_all(&given);
                        e = hit;
                        continue;
                    }
                    let to = self.label()?;
                    let probe = self.probe(*op, args, binds, to)?;
                    self.push(probe);
                    self.left(from, &mut given);
                    self.give_up_all(&given);
                    self.expr(hit, Some(to))?;
                    self.place(to);
                    self.came_by = Some((self.steps.len(), from));
                    if let Some(behind) = behind {
                        self.misses.push(Miss {
                            from: to,
                            to: behind,
                        });
                    }
                    e = miss;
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
                    let default = default.as_deref();
                    e = match cases {
                        Cases::Variant { ty, arms } => {
                            once_each(arms)?;
                            self.by_variant(*scrut, *ty, arms, default)?
                        }
                        Cases::Int(arms) => {
                            let numbers = once_each(arms)?;
                            self.by_int(*scrut, arms, &numbers, default)?
                        }
                        Cases::Float(arms) => {
                            once_each(arms)?;
                            self.each_test(*scrut, arms, default, &mut Self::is_float)?
                        }
                        Cases::Text(arms) => {
                            once_each(arms)?;
                            self.each_test(*scrut, arms, default, &mut Self::is_text)?
                        }
                    };
                }
                CoreExpr::NoArm => {
                    let no_arm = self.broken(Broken::NoArm)?;
                    self.push(no_arm);
                    return Ok(());
                }
                CoreExpr::Ret(value) => {
                    let src = Taken(of(value.local));
                    self.push(if self.closure.keeps() {
                        let gone = RetGives::default();
                        Ins::RetClosure { src, gone }
                    } else {
                        Ins::Ret { src }
                    });
                    return Ok(());
                }
                CoreExpr::RetParts(values) => {
                    let ret = self.ret_parts(values)?;
                    self.push(ret);
                    return Ok(());
                }
                CoreExpr::TailCall { callee, args } => {
                    let call = self.tail_call(callee, args)?;
                    self.steps.push(call);
                    return Ok(());
                }
                CoreExpr::Jump { to, args } => return self.jump(*to, args),
            }
        }
    }

    /// Give a join's parameters their values and go on with it. No parameter is
    /// among `args`, because a join's own are not in scope where it is jumped to.
    fn jump(&mut self, to: JoinId, args: &[Use]) -> Result<(), Unfit> {
        let Some(Join { to, params }) = self.joins.get(&to).copied() else {
            let bad = self.broken(Broken::UndeclaredJoin)?;
            self.push(bad);
            return Ok(());
        };
        if params.len() != args.len() {
            let (got, want) = (args.len(), params.len());
            let bad = self.broken(Broken::JumpArity { got, want })?;
            self.push(bad);
            return Ok(());
        }
        for (param, x) in params.iter().zip(args) {
            self.push(Ins::Move {
                dst: Dst(of(param.id)),
                src: self.arg(*x),
            });
        }
        self.push(Ins::Jump { to });
        Ok(())
    }

    /// `x` in a register of its own, for an instruction that takes it.
    fn handed(&mut self, x: Use) -> Result<Taken<VReg>, Unfit> {
        let own = self.fresh(Makes::Any)?;
        self.push(Ins::Move {
            dst: Dst(own),
            src: self.arg(x),
        });
        Ok(Taken(own))
    }

    /// A value that is no local of the function's.
    fn fresh(&mut self, kind: Makes) -> Result<VReg, Unfit> {
        let own = VReg(self.values);
        self.values = own.0.checked_add(1).ok_or(Unfit::TooMany(Limit::Values))?;
        self.kinds.push(Some(kind));
        self.closes_nothing.push(false);
        Ok(own)
    }

    /// How many of its `n` fields or elements each piece has, of what is made or taken apart in
    /// pieces.
    fn piece(&self, n: usize) -> Option<usize> {
        match self.cells {
            Cells::InPieces(piece) if n > piece => Some(piece),
            Cells::InPieces(_) | Cells::Whole => None,
        }
    }

    /// The last instruction that makes a cell of `shape` with `fields` in pieces, behind the
    /// others. The cell is made of `Nil`s first, and nothing else holds it while they are written
    /// over.
    fn filled<const N: usize>(
        &mut self,
        dst: Dst<VReg>,
        shape: Shape<N>,
        fields: &[Arg<VReg>],
        piece: usize,
        make: impl FnOnce(Dst<VReg>, ArgList) -> Ins<VReg>,
    ) -> Result<Ins<VReg>, Unfit> {
        let nil = self.fresh(Makes::NoCell)?;
        let (value, cell) = (Value::NIL, self.fresh(Makes::Any)?);
        let of = Dst(nil);
        self.push(Ins::Const { dst: of, value });
        let nils = self.arg_list(vec![Arg::moved(nil); fields.len()])?;
        self.push(make(Dst(cell), nils));
        let mut sets = Vec::with_capacity(fields.len());
        for (at, value) in fields.iter().enumerate() {
            let field = u16::try_from(at.saturating_add(N));
            let field = field.map_err(|_| Unfit::TooMany(Limit::Values))?;
            sets.push(Assign {
                field,
                value: *value,
            });
        }
        let layout = Layout::of(shape, fields.len().saturating_add(N));
        self.set_in_pieces(dst, Arg::moved(cell), layout, sets, piece)
    }

    /// The last instruction that sets `sets` of `base` a few at a time, behind the others.
    fn set_in_pieces(
        &mut self,
        dst: Dst<VReg>,
        mut base: Arg<VReg>,
        layout: Layout,
        mut sets: Vec<Assign<VReg>>,
        piece: usize,
    ) -> Result<Ins<VReg>, Unfit> {
        // What is set to the base is set while that is there. The others stay in order.
        let of = base.reg;
        sets.sort_by_key(|set| set.value.reg != of);
        // The last that names a value takes it, when one does.
        let mut takes = BTreeSet::new();
        for set in &sets {
            if set.value.moved {
                takes.insert(set.value.reg);
            }
        }
        let first = sets.partition_point(|set| set.value.reg == of);
        for set in sets.iter_mut().rev() {
            let value = &mut set.value;
            let uncounted = self.kinds.get(value.reg.0 as usize) == Some(&Some(Makes::NoCell));
            value.moved = uncounted || takes.remove(&value.reg);
        }
        let rest = sets.split_off(first.max(piece).min(sets.len()));
        let mut pieces: Vec<Box<[Assign<VReg>]>> = vec![sets.into()];
        pieces.extend(rest.chunks(piece).map(Box::from));
        let last = pieces.pop().unwrap_or_default();
        for sets in pieces {
            let next = self.fresh(Makes::Any)?;
            let sets = self.in_order(sets)?;
            self.push(Ins::UpdateWide {
                dst: Dst(next),
                base,
                layout,
                sets,
            });
            base = Arg::moved(next);
        }
        let sets = self.in_order(last)?;
        Ok(Ins::UpdateWide {
            dst,
            base,
            layout,
            sets,
        })
    }

    fn in_order(&mut self, mut sets: Box<[Assign<VReg>]>) -> Result<AssignList, Unfit> {
        sets.sort_unstable_by_key(|set| set.field);
        add(&mut self.lists.sets, sets).map(AssignList)
    }

    /// Whether `l` may be a cell of the heap that the frame gives up where it ends.
    fn holds(&self, l: LocalId) -> bool {
        match self.kinds.get(l.0 as usize).copied().flatten() {
            Some(Makes::NoCell | Makes::Lent) | None => false,
            Some(Makes::Int | Makes::Any) => true,
        }
    }

    fn is_int(&self, l: LocalId) -> bool {
        self.kinds.get(l.0 as usize) == Some(&Some(Makes::Int))
    }

    /// The local of `x`, when it ends there and the frame may hold a cell for it.
    fn ends(&self, x: Use) -> Option<LocalId> {
        match x.pass {
            Pass::Give => self.holds(x.local).then_some(x.local),
            Pass::Lend | Pass::Copy | Pass::Part => None,
        }
    }

    /// Leave those of `given` that none of the steps from `from` on hands on, in order.
    fn left(&self, from: usize, given: &mut Vec<LocalId>) {
        if given.is_empty() {
            return;
        }
        let mut handed = Vec::new();
        for step in self.steps.get(from..).unwrap_or_default() {
            step.operands(&self.lists, &mut |v, role| {
                if role.gives_away() {
                    handed.push(v);
                }
            });
        }
        handed.sort_unstable();
        given.retain(|l| handed.binary_search(&of(*l)).is_err());
        given.sort_unstable();
    }

    /// Have `l`, which ends at the next step, end at the instruction that comes here, when that
    /// looks at it as an Int and no other comes here.
    fn end_here(&mut self, l: LocalId) -> bool {
        if !self.is_int(l) {
            return false;
        }
        // What ends here already is no instruction.
        let mut here = self.steps.len();
        let (at, on) = loop {
            match self.came_by {
                Some((place, from)) if place == here => break (from, On::Jumping),
                Some(_) | None if self.landed == Some(here) => return false,
                Some(_) | None => {}
            }
            let Some(at) = here.checked_sub(1) else {
                return false;
            };
            match self.steps.get(at) {
                Some(Step::End(_)) => here = at,
                Some(Step::Ins(_) | Step::TailCall { .. }) | None => break (at, On::Next),
            }
        };
        let Some(Step::Ins(ins)) = self.steps.get_mut(at) else {
            return false;
        };
        let mut jumps = false;
        ins.targets(&self.lists, &mut |_| jumps = true);
        ins.end_int(of(l), &self.lists, if jumps { on } else { On::Every })
    }

    /// Give up each of `locals`, which end here.
    fn give_up_all(&mut self, locals: &[LocalId]) {
        for l in locals {
            let reg = Dead(of(*l));
            self.push(Ins::Drop { reg });
        }
    }

    /// The instruction that asks for `op` of `args`, and goes on at `miss` where it is
    /// not there.
    fn probe(
        &mut self,
        op: ProbeOp,
        args: &[Use],
        binds: &[Option<CoreBind>],
        miss: Label,
    ) -> Result<Ins<VReg>, Unfit> {
        let odd = Broken::Probe {
            op,
            args: args.len(),
            binds: binds.len(),
        };
        let to = |bind: &Option<CoreBind>| bind.as_ref().map(|bind| of(bind.id));
        Ok(match (op, args, binds) {
            (ProbeOp::ArraySlice, [xs, start, end], [bind]) => Ins::ArraySlice {
                dst: MaybeHit::new(to(bind)),
                src: self.arg(*xs),
                start: int(*start),
                end: int(*end),
                miss,
            },
            (ProbeOp::ArraySet, [xs, i, x], [Some(bind)]) => Ins::ArraySet {
                dst: Hit(of(bind.id)),
                src: self.arg(*xs),
                index: int(*i),
                value: self.arg(*x),
                miss,
            },
            (ProbeOp::ArraySwap, [xs, i, j], [bind]) => Ins::ArraySwap {
                dst: MaybeHit::new(to(bind)),
                src: self.arg(*xs),
                first: int(*i),
                second: int(*j),
                miss,
            },
            (ProbeOp::ArrayGet, [xs, i], [bind]) => Ins::ArrayGet {
                dst: MaybeAnyHit::new(to(bind)),
                src: src(*xs),
                index: int(*i),
                miss,
            },
            (ProbeOp::MapGet, [m, k], [bind]) => Ins::MapGet {
                dst: MaybeAnyHit::new(to(bind)),
                map: src(*m),
                key: int(*k),
                miss,
            },
            (ProbeOp::ArrayUncons, [xs], [head, Some(tail)]) => Ins::ArrayUncons {
                head: MaybeHit::new(to(head)),
                tail: Hit(of(tail.id)),
                src: self.arg(*xs),
                miss,
            },
            (ProbeOp::ArrayUncons, [xs], [head, None]) => {
                let length = Length { len: 1, more: true };
                let split = Split { length, from: 0 };
                self.split(*xs, split, std::slice::from_ref(head), None, miss)?
            }
            (ProbeOp::ArraySplit { len, more, from }, [xs], _) => {
                let (tail, elements) = match (more, binds.split_last()) {
                    (false, _) => (None, binds),
                    (true, Some((tail, elements))) => (to(tail), elements),
                    (true, None) => return Err(odd.into()),
                };
                let found = u32::try_from(elements.len()).ok();
                let end = found.and_then(|n| from.checked_add(n));
                let cons = (len, more, from) == (1, true, 0) && !elements.is_empty();
                if cons || end.is_none_or(|end| end > len) {
                    return Err(odd.into());
                }
                let length = Length { len, more };
                let split = Split { length, from };
                self.split(*xs, split, elements, tail, miss)?
            }
            (
                ProbeOp::ArrayGet
                | ProbeOp::ArraySlice
                | ProbeOp::ArraySet
                | ProbeOp::ArraySwap
                | ProbeOp::ArrayUncons
                | ProbeOp::ArraySplit { .. }
                | ProbeOp::MapGet,
                ..,
            ) => return Err(odd.into()),
        })
    }

    /// The instruction that takes `xs` apart as `split` says, each of `elements` to its
    /// local.
    fn split(
        &mut self,
        xs: Use,
        mut split: Split,
        elements: &[Option<CoreBind>],
        tail: Option<VReg>,
        mut miss: Label,
    ) -> Result<Ins<VReg>, Unfit> {
        let (src_of, tail) = (src(xs), MaybeHit::new(tail));
        let src = self.arg(xs);
        let hit = |bind: &Option<CoreBind>| MaybeHit::new(bind.as_ref().map(|b| of(b.id)));
        // What nothing reads is not found.
        let used = elements.iter().rposition(Option::is_some);
        let used = used.map_or(0, |last| last.saturating_add(1));
        let elements = elements.iter().take(used).map(hit);
        let mut elements: Box<[MaybeHit<VReg>]> = elements.collect();
        if let Some(piece) = self.piece(elements.len()) {
            let left = self.first_elements(src_of, split, &elements, piece, miss)?;
            (split, elements) = (left.split, left.elements);
            // It has the length by now.
            miss = self.no_arm()?;
        }
        if elements.is_empty() && tail.hit().is_none() {
            return Ok(Ins::JumpUnlessLength {
                src: src_of,
                length: split.length,
                to: miss,
            });
        }
        if let (Some(split), Some(to)) = (Near::new(split), Hits::new(&elements, tail)) {
            return Ok(Ins::ArraySplit {
                to,
                src,
                split,
                miss,
            });
        }
        let wide = SplitWide { split, elements };
        Ok(Ins::ArraySplitWide {
            elements: add(&mut self.lists.splits, wide).map(HitList)?,
            tail,
            src,
            miss,
        })
    }

    /// Find the first of `elements` in pieces, and go on at `miss` where the array has another
    /// length. Gives those that are left.
    fn first_elements(
        &mut self,
        src: Src<VReg>,
        split: Split,
        elements: &[MaybeHit<VReg>],
        piece: usize,
        miss: Label,
    ) -> Result<SplitWide<VReg>, Unfit> {
        let Split { length, mut from } = split;
        self.push(Ins::JumpUnlessLength {
            src,
            length,
            to: miss,
        });
        let odd = || Unfit::TooLong;
        let mut left = elements;
        while let Some((some, more)) = left.split_at_checked(piece)
            && !more.is_empty()
        {
            let wide = SplitWide {
                split: Split { length, from },
                elements: some.into(),
            };
            let elements = add(&mut self.lists.splits, wide).map(HitList)?;
            let miss = self.no_arm()?;
            self.push(Ins::ArraySplitWide {
                elements,
                tail: MaybeHit::new(None),
                src: Arg::shared(src.0),
                miss,
            });
            let found = u32::try_from(some.len()).map_err(|_| odd())?;
            from = from.checked_add(found).ok_or_else(odd)?;
            left = more;
        }
        Ok(SplitWide {
            split: Split { length, from },
            elements: left.into(),
        })
    }

    /// Take the `whole` in `cell` apart, each of `fields` to its local. Any other
    /// field goes nowhere.
    fn open(
        &mut self,
        cell: LocalId,
        whole: Whole,
        fields: &[(u16, CoreBind)],
    ) -> Result<(), Unfit> {
        let odd = || Unfit::Broken(Broken::OpenFields(whole));
        let (like, n) = match whole {
            Whole::Ctor(variant) => match self.source.forms.get(variant)? {
                Form::Fields { ctor, fields } => (Layout::new(ctor, fields), fields),
                Form::Plain(_) => return Err(odd()),
            },
            Whole::Tuple(len) => (Layout::of(Shape::TUPLE, len), len),
        };
        if fields.is_empty() || !fields.is_sorted_by(|(a, _), (b, _)| a < b) {
            return Err(odd());
        }
        let mut dsts = vec![MaybeDst::new(None); n];
        for (field, bind) in fields {
            let dst = dsts.get_mut(usize::from(*field)).ok_or_else(odd)?;
            *dst = MaybeDst::new(Some(of(bind.id)));
        }
        if self.piece(fields.len()).is_some() {
            return self.open_in_pieces(of(cell), &dsts);
        }
        let src = Taken(of(cell));
        // The form with as many fields.
        macro_rules! one_of {
            ($dsts:expr, $like:expr; $($name:ident)*) => {
                None$(.or_else(|| {
                    Some(Ins::$name { dsts: $dsts?, src, like: $like })
                }))*
            };
        }
        let alone = like.unshared();
        let all: Option<Vec<Dst<VReg>>> = dsts.iter().map(|dst| dst.dst().copied()).collect();
        let few = match &all {
            Some(all) => one_of!(all[..].try_into().ok(), alone; Open1 Open2 Open3 Open4 Open5 Open6)
                .or_else(|| one_of!(all[..].try_into().ok(), like; Open7 Open8)),
            None => one_of!(Fields::new(&dsts), alone; OpenSome2 OpenSome3 OpenSome4 OpenSome5 OpenSome6)
                .or_else(|| one_of!(Fields::new(&dsts), like; OpenSome7 OpenSome8)),
        };
        let open = match few {
            Some(open) => open,
            None => Ins::OpenWide {
                dsts: add(&mut self.lists.dsts, dsts.into()).map(DstList)?,
                src,
                like,
            },
        };
        self.push(open);
        Ok(())
    }

    /// Read each field of `cell` to its register in `dsts` and give `cell` up. Those that nothing
    /// reads end behind it, in order, as the one instruction gives them up.
    fn open_in_pieces(&mut self, cell: VReg, dsts: &[MaybeDst<VReg>]) -> Result<(), Unfit> {
        let mut unread = Vec::new();
        for (index, dst) in (0..=u16::MAX).zip(dsts) {
            let dst = match dst.dst() {
                Some(dst) => *dst,
                None => {
                    let dst = self.fresh(Makes::Any)?;
                    unread.push(dst);
                    Dst(dst)
                }
            };
            let src = Src(cell);
            let at = FieldAt::new(index);
            self.push(Ins::Field { dst, src, at });
        }
        for of in std::iter::once(cell).chain(unread) {
            let reg = Dead(of);
            self.push(Ins::Drop { reg });
        }
        Ok(())
    }

    /// Write each of `arms` but the last of them all, which it gives back, with a label
    /// in front of each.
    fn arms(&mut self, mut arms: Vec<(Label, &'c CoreExpr)>) -> Result<&'c CoreExpr, Unfit> {
        let Some((to, last)) = arms.pop() else {
            return Ok(&CoreExpr::NoArm);
        };
        for (to, arm) in arms {
            self.place(to);
            self.expr(arm, None)?;
        }
        self.place(to);
        Ok(last)
    }

    /// Go on by which variant of `ty` `scrut` is. Gives the arm that is written last.
    fn by_variant(
        &mut self,
        scrut: Use,
        ty: TypeId,
        arms: &'c Arms<u16>,
        default: Option<&'c CoreExpr>,
    ) -> Result<&'c CoreExpr, Unfit> {
        let source = self.source;
        let variant = |v| VariantRef {
            type_id: ty,
            variant_idx: v,
        };
        // Which arm each variant has, of those that a case names.
        let mut arm_of: HashMap<u16, usize> = HashMap::new();
        let mut outcomes: Vec<Outcome<'c>> = Vec::with_capacity(arms.len().saturating_add(1));
        let mut with_fields = 0usize;
        for (i, (variants, e)) in arms.iter().enumerate() {
            let mut plain = true;
            for v in variants {
                let has_fields = match source.forms.get(variant(*v))? {
                    Form::Plain(_) => false,
                    Form::Fields { .. } => true,
                };
                plain &= !has_fields;
                with_fields = with_fields.saturating_add(usize::from(has_fields));
                arm_of.insert(*v, i);
            }
            let only = match variants.as_slice() {
                [v] => Some(*v),
                _ => None,
            };
            outcomes.push(Outcome { e, plain, only });
        }
        let (len, named) = match source.forms.all(ty) {
            Some(all) => (all.len(), arm_of.len()),
            None => (0, 0),
        };
        if named < len {
            let mut left = (0..=u16::MAX).filter(|v| !arm_of.contains_key(v));
            let only = match len.saturating_sub(named) {
                1 => left.next(),
                _ => None,
            };
            let plain = source.forms.all(ty);
            outcomes.push(Outcome {
                e: default.unwrap_or(&CoreExpr::NoArm),
                plain: plain.is_some_and(|all| all.with_fields() == with_fields),
                only,
            });
        }
        if let [one] = outcomes.as_slice() {
            return Ok(one.e);
        }
        if outcomes.is_empty() {
            return Ok(default.unwrap_or(&CoreExpr::NoArm));
        }
        if let [a, b] = outcomes.as_slice() {
            // The one that a test can be for goes first.
            let tested = a.only.map(|v| (v, a, b));
            if let Some((v, yes, no)) = tested.or(b.only.map(|v| (v, b, a))) {
                let to = self.test_variant(scrut, ty, v)?;
                self.expr(yes.e, None)?;
                self.place(to);
                if no.plain {
                    self.words.push(to);
                }
                return Ok(no.e);
            }
        }
        let dense = named.saturating_mul(TABLE_FILL).saturating_add(TABLE_ANY);
        if len <= dense
            && let Some(last) = len.checked_sub(1)
            && let Ok(last) = u16::try_from(last)
        {
            let mut all = Vec::with_capacity(outcomes.len());
            for outcome in &outcomes {
                let to = self.label()?;
                if outcome.plain {
                    self.words.push(to);
                }
                all.push((to, outcome.e));
            }
            let first = u32::try_from(self.lists.tables.len()).map_err(|_| Unfit::TooLong)?;
            for v in 0..=last {
                let arm = arm_of.get(&v).copied().unwrap_or(arms.len());
                let to = all.get(arm).map(|(to, _)| *to);
                self.lists.tables.push(to.ok_or(Broken::NoPlace)?);
            }
            let (src, table) = (src(scrut), Table { first, last });
            self.push(Ins::Switch { src, table });
            return self.arms(all);
        }
        self.each_test(scrut, arms, default, &mut |t, scrut, v| {
            t.test_variant(scrut, ty, *v)
        })
    }

    /// A test of whether `scrut` is variant `v` of `ty`, and the label that it jumps to
    /// when it is not.
    fn test_variant(&mut self, scrut: Use, ty: TypeId, v: u16) -> Result<Label, Unfit> {
        let form = self.source.forms.get(VariantRef {
            type_id: ty,
            variant_idx: v,
        })?;
        let to = self.label()?;
        self.push(Ins::JumpUnlessTag {
            src: src(scrut),
            tag: form.tag(),
            to,
        });
        Ok(to)
    }

    /// Go on by the Int in `scrut`, where `numbers` are those that `arms` name, in
    /// order. Gives the arm that is written last.
    fn by_int(
        &mut self,
        scrut: Use,
        arms: &'c Arms<i64>,
        numbers: &[i64],
        default: Option<&'c CoreExpr>,
    ) -> Result<&'c CoreExpr, Unfit> {
        // Those near each other are found by a table.
        let run = numbers.get(near(numbers)).unwrap_or_default();
        let run = match run {
            [first, .., last] if run.len() > FEW_INTS => {
                let first = i32::try_from(*first).ok();
                first.map(|first| (first, i64::from(first)..=*last, run.len()))
            }
            [] | [_] | [_, ..] => None,
        };
        let in_table = |n: &i64| run.as_ref().is_some_and(|(_, run, _)| run.contains(n));
        let in_run = run.as_ref().map_or(0, |(_, _, len)| *len);
        // The others are tested one by one when they are few.
        let few = numbers.len().saturating_sub(in_run) <= FEW_FAR;
        let mut arms = arms.as_slice();
        // Those written in front of any in the table are tested in front of it. So an arm
        // comes later than by a test of each only by what the table takes longer than the
        // one test it stands for.
        while few
            && let [(keys, arm), rest @ ..] = arms
            && !keys.iter().any(in_table)
        {
            self.tested(scrut, keys, arm, &mut Self::tests_int)?;
            arms = rest;
        }
        if arms.is_empty() {
            return Ok(default.unwrap_or(&CoreExpr::NoArm));
        }
        let mut table: Vec<(i64, Label)> = Vec::with_capacity(in_run);
        let mut far: Vec<(i64, Label)> = Vec::new();
        // The label of each arm that is written behind them all.
        let mut to: Vec<Option<Label>> = Vec::with_capacity(arms.len());
        let mut left = Vec::with_capacity(arms.len().saturating_add(1));
        for (keys, arm) in arms {
            if few && !keys.iter().any(in_table) {
                to.push(None);
                continue;
            }
            let label = self.label()?;
            for n in keys {
                let into = if in_table(n) { &mut table } else { &mut far };
                into.push((*n, label));
            }
            to.push(Some(label));
            left.push((label, arm));
        }
        let other = self.label()?;
        left.push((other, default.unwrap_or(&CoreExpr::NoArm)));
        let any_far = arms.iter().any(|(keys, _)| !keys.iter().all(in_table));
        if let Some((first, ..)) = run {
            let past = if any_far { self.label()? } else { other };
            table.sort_unstable_by_key(|(n, _)| *n);
            let table = self.table(&table, first, past)?;
            let (src, table) = (src(scrut), IntTable { table, first });
            self.push(Ins::SwitchInt { src, table });
            if any_far {
                self.place(past);
            }
        }
        if !few {
            far.sort_unstable_by_key(|(n, _)| *n);
            let places = add(&mut self.lists.places, far.into()).map(PlaceList)?;
            let (src, to) = (src(scrut), other);
            self.push(Ins::SwitchIntFar { src, places, to });
            return self.arms(left);
        }
        for ((keys, arm), to) in arms.iter().zip(to) {
            let Some(to) = to else {
                self.tested(scrut, keys, arm, &mut Self::tests_int)?;
                continue;
            };
            for n in keys.iter().filter(|n| !in_table(n)) {
                let next = self.tests_int(scrut, n)?;
                self.push(Ins::Jump { to });
                self.place(next);
            }
        }
        if any_far {
            self.push(Ins::Jump { to: other });
        }
        self.arms(left)
    }

    /// A table of where each number from `first` on goes, with `past` for those that
    /// `run` leaves out and for any other.
    fn table(&mut self, run: &[(i64, Label)], first: i32, past: Label) -> Result<Table, Unfit> {
        let start = u32::try_from(self.lists.tables.len()).map_err(|_| Unfit::TooLong)?;
        let mut last = 0u16;
        for (n, to) in run {
            while i64::from(first).checked_add(i64::from(last)) != Some(*n) {
                self.lists.tables.push(past);
                last = last.checked_add(1).ok_or(Unfit::TooLong)?;
            }
            self.lists.tables.push(*to);
            last = last.checked_add(1).ok_or(Unfit::TooLong)?;
        }
        self.lists.tables.push(past);
        Ok(Table { first: start, last })
    }

    /// Go on by a test of `scrut` for each value that has an arm, in order. `test`
    /// gives the label that a test jumps to when it fails.
    fn each_test<K>(
        &mut self,
        scrut: Use,
        arms: &'c Arms<K>,
        default: Option<&'c CoreExpr>,
        test: &mut impl FnMut(&mut Self, Use, &K) -> Result<Label, Unfit>,
    ) -> Result<&'c CoreExpr, Unfit> {
        for (keys, arm) in arms {
            self.tested(scrut, keys, arm, test)?;
        }
        Ok(default.unwrap_or(&CoreExpr::NoArm))
    }

    /// A test of `scrut` for each of `keys`, and `arm` behind them, which they go to.
    /// What is none of them comes to the next step.
    fn tested<K>(
        &mut self,
        scrut: Use,
        keys: &[K],
        arm: &'c CoreExpr,
        test: &mut impl FnMut(&mut Self, Use, &K) -> Result<Label, Unfit>,
    ) -> Result<(), Unfit> {
        let Some((last, others)) = keys.split_last() else {
            return Ok(());
        };
        let here = self.label()?;
        for key in others {
            let next = test(self, scrut, key)?;
            self.push(Ins::Jump { to: here });
            self.place(next);
        }
        let from = self.steps.len();
        let next = test(self, scrut, last)?;
        self.place(here);
        self.expr(arm, None)?;
        self.place(next);
        self.came_by = Some((self.steps.len(), from));
        Ok(())
    }

    fn tests_int(&mut self, scrut: Use, n: &i64) -> Result<Label, Unfit> {
        let to = self.label()?;
        let (src, n) = (int(scrut), IntCase::new(*n));
        self.push(Ins::JumpUnlessInt { src, n, to });
        Ok(to)
    }

    fn is_float(&mut self, scrut: Use, x: &FloatKey) -> Result<Label, Unfit> {
        let to = self.label()?;
        let (src, x) = (src(scrut), x.get());
        self.push(Ins::JumpUnlessFloat { src, x, to });
        Ok(to)
    }

    fn is_text(&mut self, scrut: Use, c: &ConstId) -> Result<Label, Unfit> {
        let to = self.label()?;
        let text = match self.source.program.consts.get(c.index()) {
            Some(Const::String(text)) => text,
            Some(Const::Int(_) | Const::Float(_) | Const::Binary { .. }) => {
                return Err(Broken::TextCase(*c).into());
            }
            None => return Err(Missing::NoConst(c.index()).into()),
        };
        let (src, text) = (src(scrut), self.tables.frozen.string(text)?);
        self.push(Ins::JumpUnlessStr { src, text, to });
        Ok(to)
    }

    fn atom(&mut self, reg: VReg, atom: &Atom) -> Result<(), Unfit> {
        let dst = Dst(reg);
        let constant = |value| Ins::Const { dst, value };
        let ins = match atom {
            Atom::Local(local) => Ins::Move {
                dst,
                src: self.arg(*local),
            },
            Atom::Const(c) => match self.source.program.consts.get(c.index()) {
                Some(Const::Int(n)) => match Value::int(*n) {
                    Some(value) => constant(value),
                    None => Ins::BigInt { dst, n: *n, id: *c },
                },
                Some(Const::Float(x)) => constant(Value::float(*x)),
                Some(Const::String(text)) => {
                    constant(Value::frozen(self.tables.frozen.string(text)?))
                }
                Some(Const::Binary { bytes, bit_len }) => {
                    constant(Value::frozen(self.tables.frozen.binary(bytes, *bit_len)?))
                }
                None => return Err(Missing::NoConst(c.index()).into()),
            },
            Atom::Nil => constant(Value::NIL),
            Atom::Bool(b) => constant(Value::bool(*b)),
            Atom::Load(Load::Global(slot)) => Ins::GetGlobal { dst, slot: *slot },
            Atom::Load(Load::Capture(i)) => match (self.this, u32::try_from(i.0)) {
                (Some(_), Ok(index)) => {
                    let at = CaptureAt::new(index);
                    Ins::GetCapture { dst, at }
                }
                (Some(_), Err(_)) => self.broken(Broken::NegativeCapture)?,
                (None, _) => self.broken(Broken::ToplevelCapture)?,
            },
            Atom::Load(Load::SelfClosure) => match self.this {
                Some(_) if self.closure.keeps() => Ins::GetSelf { dst },
                // It reads no capture, so it is its function.
                Some(this) => constant(Value::func(this)),
                None => self.broken(Broken::ToplevelSelf)?,
            },
            Atom::Closure { func_idx, captures } if captures.is_empty() => {
                constant(Value::func(*func_idx))
            }
            Atom::Closure { func_idx, captures }
                if let Some(piece) = self.piece(captures.len()) =>
            {
                let func = *func_idx;
                let captures: Vec<Arg<VReg>> = captures.iter().map(|x| self.arg(*x)).collect();
                let make = |dst, captures| Ins::ClosureWide {
                    dst,
                    func,
                    captures,
                };
                self.filled(dst, Shape::closure(func), &captures, piece, make)?
            }
            Atom::Closure { func_idx, captures } => {
                let func = *func_idx;
                match self.args(captures)? {
                    Fit::Inline(captures) => Ins::Closure {
                        dst,
                        func,
                        captures,
                    },
                    Fit::Listed(captures) => Ins::ClosureWide {
                        dst,
                        func,
                        captures,
                    },
                }
            }
            Atom::Call { callee, args } => self.call(dst, callee, args)?,
            Atom::PrimOp { op, args } => self.prim(dst, *op, args)?,
            Atom::Intrinsic {
                intrinsic: intrinsic @ (Intrinsic::Print | Intrinsic::Println),
                args,
            } => match args.as_slice() {
                [a] => Ins::Print {
                    dst: any(dst),
                    a: src(*a),
                    newline: Newline(*intrinsic == Intrinsic::Println),
                },
                _ => return Err(Missing::PrintArity(*intrinsic).into()),
            },
            Atom::Intrinsic {
                intrinsic: Intrinsic::FloatFromInt,
                args,
            } if let [a] = args.as_slice() => Ins::FloatFromInt { dst, a: int(*a) },
            Atom::Intrinsic {
                intrinsic: Intrinsic::BinaryAppend,
                args,
            } if args.len() == 2 => self.bits(dst, BitsOp::Append, args)?,
            Atom::Intrinsic {
                intrinsic: Intrinsic::BinaryByteAt,
                args,
            } if let [bin, index] = args.as_slice() => Ins::ByteAt {
                dst: any(dst),
                bin: src(*bin),
                index: int(*index),
            },
            Atom::Intrinsic {
                intrinsic: Intrinsic::MapSet,
                args,
            } if let [m, k, v] = args.as_slice() => Ins::MapSet {
                dst,
                map: self.arg(*m),
                key: self.arg(*k),
                value: self.arg(*v),
            },
            Atom::Intrinsic {
                intrinsic: Intrinsic::MapDelete,
                args,
            } if let [m, k] = args.as_slice() => Ins::MapDelete {
                dst,
                map: self.arg(*m),
                key: int(*k),
            },
            Atom::Intrinsic {
                intrinsic: Intrinsic::InternalStackDepth,
                args,
            } if args.is_empty() => Ins::StackDepth { dst },
            Atom::Intrinsic { intrinsic, args } => {
                let regs: Vec<VReg> = args.iter().map(|x| of(x.local)).collect();
                match Looks::new(&regs) {
                    Some(args) if built(*intrinsic, regs.len()) => Ins::Builtin {
                        dst: any(dst),
                        intrinsic: *intrinsic,
                        args,
                    },
                    _ => return Err(Missing::Intrinsic(*intrinsic).into()),
                }
            }
            Atom::Ctor { variant, fields } => {
                match self.source.forms.of(*variant, fields.len())? {
                    Form::Plain(variant) => constant(Value::nullary(variant)),
                    Form::Fields { ctor, .. } => {
                        let fields: Vec<Arg<VReg>> = fields.iter().map(|x| self.arg(*x)).collect();
                        self.ctor(dst, ctor, fields)?
                    }
                }
            }
            Atom::Update {
                base,
                variant,
                sets,
            } => self.update(dst, *base, *variant, sets)?,
        };
        // What the program spells is no cell, whatever its type may be.
        if matches!(ins, Ins::Const { .. })
            && let Some(kind) = self.kinds.get_mut(reg.0 as usize)
        {
            *kind = Some(Makes::NoCell);
        }
        self.push(ins);
        Ok(())
    }

    fn ctor(
        &mut self,
        dst: Dst<VReg>,
        ctor: Ctor,
        fields: Vec<Arg<VReg>>,
    ) -> Result<Ins<VReg>, Unfit> {
        if let Some(piece) = self.piece(fields.len()) {
            let make = |dst, fields| Ins::CtorWide { dst, ctor, fields };
            return self.filled(dst, Shape::ctor(ctor), &fields, piece, make);
        }
        Ok(match Args::new(&fields) {
            Some(fields) => Ins::Ctor { dst, ctor, fields },
            None => Ins::CtorWide {
                dst,
                ctor,
                fields: self.arg_list(fields)?,
            },
        })
    }

    fn update(
        &mut self,
        dst: Dst<VReg>,
        base: Use,
        variant: VariantRef,
        sets: &[(u16, Use)],
    ) -> Result<Ins<VReg>, Unfit> {
        let odd = || Unfit::Broken(Broken::UpdateFields(variant));
        let Form::Fields { ctor, fields } = self.source.forms.get(variant)? else {
            return Err(odd());
        };
        let in_order = sets.is_sorted_by(|(a, _), (b, _)| a < b);
        let last = sets.last().ok_or_else(odd)?;
        if !in_order || usize::from(last.0) >= fields {
            return Err(odd());
        }
        let sets = sets.iter().map(|(field, local)| Assign {
            field: *field,
            value: self.arg(*local),
        });
        let sets: Box<[_]> = sets.collect();
        let (base, layout) = (self.arg(base), Layout::new(ctor, fields));
        if let Some(piece) = self.piece(sets.len()) {
            return self.set_in_pieces(dst, base, layout, sets.into_vec(), piece);
        }
        // The form with as many fields.
        macro_rules! one_of {
            ($($name:ident)*) => {
                None$(.or_else(|| {
                    let sets = Sets::new(base, layout, &sets)?;
                    Some(Ins::$name { dst, sets })
                }))*
            };
        }
        Ok(match one_of!(Update1 Update2 Update3) {
            Some(update) => update,
            None => Ins::UpdateWide {
                dst,
                base,
                layout,
                sets: add(&mut self.lists.sets, sets).map(AssignList)?,
            },
        })
    }

    /// Whether a join of which `first` is the first part takes it, so that the others may go
    /// behind it in its cell. A literal is no cell, and a number is none to put anything behind.
    fn takes_first(&self, first: Option<&Use>) -> bool {
        first.is_some_and(|x| {
            let kind = self.kinds.get(x.local.0 as usize).copied().flatten();
            given(*x) && kind == Some(Makes::Any)
        })
    }

    /// Whether `x` is a string that may have no more than a word.
    fn may_be_short(&self, x: Use) -> bool {
        let at = x.local.0 as usize;
        let int = self.kinds.get(at) == Some(&Some(Makes::Int));
        let number = int || self.numbers.contains_key(&x.local);
        let string = self.closes_nothing.get(at) == Some(&true) && !number;
        string && !self.long_texts.contains(&x.local)
    }

    /// The instruction that joins `parts` in `dst`.
    fn join(&mut self, dst: Dst<VReg>, parts: &[Use]) -> Result<Ins<VReg>, Unfit> {
        let takes = parts.len() > 1 && self.takes_first(parts.first());
        if let [first, more] = parts
            && takes
            && self.may_be_short(*more)
        {
            return Ok(Ins::Append {
                dst: any(dst),
                first: Taken(of(first.local)),
                more: src(*more),
            });
        }
        let regs: Vec<VReg> = parts.iter().map(|x| of(x.local)).collect();
        let parts = if takes {
            Joins::taking(&regs)
        } else {
            Joins::looking(&regs)
        };
        Ok(match parts {
            Some(parts) => Ins::Concat {
                dst: any(dst),
                parts,
            },
            None => {
                let parts = LookList(self.reg_list(&regs)?);
                let dst = any(dst);
                Ins::ConcatWide { dst, parts }
            }
        })
    }

    /// The instruction that puts `xs` with `items` at `end` in `dst`.
    fn pushes(
        &mut self,
        dst: Dst<VReg>,
        xs: Use,
        items: &[Use],
        end: End,
    ) -> Result<Ins<VReg>, Unfit> {
        let src = self.arg(xs);
        if let [item] = items {
            let item = self.arg(*item);
            return Ok(Ins::ArrayPush {
                dst,
                src,
                item,
                end,
            });
        }
        let items: Vec<Arg<VReg>> = items.iter().map(|x| self.arg(*x)).collect();
        Ok(Ins::ArrayExtend {
            dst,
            src,
            items: self.arg_list(items)?,
            end,
        })
    }

    fn bits(&mut self, dst: Dst<VReg>, op: BitsOp, args: &[Use]) -> Result<Ins<VReg>, Unfit> {
        let regs: Vec<VReg> = args.iter().map(|x| of(x.local)).collect();
        let takes = regs.len() > 1 && self.takes_first(args.first());
        let args = match op {
            BitsOp::Append | BitsOp::AppendInt if takes => Joins::taking(&regs),
            BitsOp::Append
            | BitsOp::AppendInt
            | BitsOp::FromInt
            | BitsOp::Take
            | BitsOp::FromString
            | BitsOp::Concat
            | BitsOp::BitSize
            | BitsOp::View
            | BitsOp::MatchPrefix
            | BitsOp::ReadUtf8
            | BitsOp::ReadInt => Joins::looking(&regs),
        };
        Ok(match args {
            Some(args) => Ins::Bits {
                dst: any(dst),
                op,
                args,
            },
            None => {
                let args = LookList(self.reg_list(&regs)?);
                let dst = any(dst);
                Ins::BitsWide { dst, op, args }
            }
        })
    }

    fn prim(&mut self, dst: Dst<VReg>, op: PrimOp, args: &[Use]) -> Result<Ins<VReg>, Unfit> {
        let arity = |want| Unfit::from(Missing::Arity { op, want });
        let one = || match args {
            [a] => Ok(src(*a)),
            _ => Err(arity(Arity::One)),
        };
        let two = || match args {
            [a, b] => Ok((*a, *b)),
            _ => Err(arity(Arity::Two)),
        };
        let both = || two().map(|(a, b)| (src(a), src(b)));
        let int = |t: &Self, op| two().map(|(a, b)| t.int_arith(dst, op, a, b));
        let int_compare = |t: &Self, op| two().map(|(a, b)| t.int_compare(dst, op, a, b));
        let float = |t: &Self, op| two().map(|(a, b)| t.float_arith(dst, op, a, b));
        let float_order = |t: &Self, op| two().map(|(a, b)| t.float_order(dst, op, a, b));
        let over = any(dst);
        let num = |op| {
            let dst = over;
            both().map(|(a, b)| Ins::Num { dst, op, a, b })
        };
        let bits = |t: &mut Self, op, want: Arity| {
            if want.fits(args.len()) {
                t.bits(dst, op, args)
            } else {
                Err(arity(want))
            }
        };
        match op {
            PrimOp::IntAdd => int(self, Arith::Add),
            PrimOp::IntSub => int(self, Arith::Sub),
            PrimOp::IntMul => int(self, Arith::Mul),
            PrimOp::IntDiv => int(self, Arith::Div),
            PrimOp::IntRem => int(self, Arith::Rem),
            PrimOp::IntEq => int_compare(self, Compare::Eq),
            PrimOp::IntNe => int_compare(self, Compare::Ne),
            PrimOp::IntLt => int_compare(self, Compare::LT),
            PrimOp::IntLe => int_compare(self, Compare::LE),
            PrimOp::IntGt => int_compare(self, Compare::GT),
            PrimOp::IntGe => int_compare(self, Compare::GE),
            PrimOp::FloatAdd => float(self, Arith::Add),
            PrimOp::FloatSub => float(self, Arith::Sub),
            PrimOp::FloatMul => float(self, Arith::Mul),
            PrimOp::FloatDiv => float(self, Arith::Div),
            PrimOp::FloatRem => float(self, Arith::Rem),
            PrimOp::FloatLt => float_order(self, Order::Lt),
            PrimOp::FloatLe => float_order(self, Order::Le),
            PrimOp::FloatGt => float_order(self, Order::Gt),
            PrimOp::FloatGe => float_order(self, Order::Ge),
            PrimOp::Add => num(NumOp::Arith(Arith::Add)),
            PrimOp::Sub => num(NumOp::Arith(Arith::Sub)),
            PrimOp::Mul => num(NumOp::Arith(Arith::Mul)),
            PrimOp::Div => num(NumOp::Arith(Arith::Div)),
            PrimOp::Rem => num(NumOp::Arith(Arith::Rem)),
            PrimOp::Lt => num(NumOp::Order(Order::Lt)),
            PrimOp::Le => num(NumOp::Order(Order::Le)),
            PrimOp::Gt => num(NumOp::Order(Order::Gt)),
            PrimOp::Ge => num(NumOp::Order(Order::Ge)),
            PrimOp::IntNeg => one().map(|Src(a)| Ins::IntNeg {
                dst,
                a: IntSrc::kept(a),
            }),
            PrimOp::FloatNeg => one().map(|a| Ins::FloatNeg { dst, a }),
            PrimOp::Neg => one().map(|a| Ins::Neg { dst: over, a }),
            PrimOp::ToString => one().map(|Src(a)| Ins::ToString {
                dst: over,
                a: Shared(a),
            }),
            PrimOp::StringConcat | PrimOp::StringConcatMany => self.join(dst, args),
            PrimOp::Eq => both().map(|(a, b)| Ins::Equal { dst: over, a, b }),
            PrimOp::Ne => both().map(|(a, b)| Ins::NotEqual { dst: over, a, b }),
            PrimOp::Not => one().map(|a| Ins::Not { dst, a }),
            PrimOp::BinaryFromInt => bits(self, BitsOp::FromInt, Arity::Two),
            PrimOp::BinaryTake => bits(self, BitsOp::Take, Arity::Two),
            PrimOp::BinaryFromString => bits(self, BitsOp::FromString, Arity::One),
            PrimOp::BinaryConcatMany => {
                let first = args.first();
                // The bits of an Int are seldom so many that they are in a box, and to look costs
                // more than it saves.
                let long = first.is_some_and(|x| !self.int_bits.contains(&x.local));
                let appends = args.len() == 2 || long && self.takes_first(first);
                let op = if appends {
                    BitsOp::Append
                } else {
                    BitsOp::Concat
                };
                self.bits(dst, op, args)
            }
            PrimOp::BinaryAppendInt => bits(self, BitsOp::AppendInt, Arity::Three),
            PrimOp::BinaryBitSize => bits(self, BitsOp::BitSize, Arity::One),
            PrimOp::BinaryView => bits(self, BitsOp::View, Arity::Three),
            PrimOp::BinaryMatchPrefix => bits(self, BitsOp::MatchPrefix, Arity::Three),
            PrimOp::BinaryReadUtf8 => bits(self, BitsOp::ReadUtf8, Arity::Two),
            PrimOp::BinaryReadInt => bits(self, BitsOp::ReadInt, Arity::Three),
            PrimOp::MakeRange => two().map(|(start, end)| Ins::Range {
                dst,
                start: IntSrc::kept(of(start.local)),
                end: IntSrc::kept(of(end.local)),
            }),
            PrimOp::MakeArray if args.is_empty() => Ok(Ins::Const {
                dst,
                value: Value::EMPTY_ARRAY,
            }),
            PrimOp::MakeArray => Ok(match self.args(args)? {
                Fit::Inline(elements) => Ins::Array { dst, elements },
                Fit::Listed(elements) => Ins::ArrayWide { dst, elements },
            }),
            PrimOp::ArrayLen => one().map(|src| Ins::ArrayLen { dst: over, src }),
            PrimOp::ArrayPrepend => {
                let (xs, items) = args.split_last().ok_or(arity(Arity::AtLeastOne))?;
                self.pushes(dst, *xs, items, End::Front)
            }
            PrimOp::ArrayAppend => {
                let (xs, items) = args.split_first().ok_or(arity(Arity::AtLeastOne))?;
                self.pushes(dst, *xs, items, End::Back)
            }
            PrimOp::ArrayConcat => {
                let (a, b) = two()?;
                let [a, b] = [self.handed(a)?, self.handed(b)?];
                Ok(Ins::ArrayJoin { dst, a, b })
            }
            PrimOp::MakeTuple if let Some(piece) = self.piece(args.len()) => {
                let elements: Vec<Arg<VReg>> = args.iter().map(|x| self.arg(*x)).collect();
                let make = |dst, elements| Ins::TupleWide { dst, elements };
                self.filled(dst, Shape::TUPLE, &elements, piece, make)
            }
            PrimOp::MakeTuple => Ok(match self.args(args)? {
                Fit::Inline(elements) => Ins::Tuple { dst, elements },
                Fit::Listed(elements) => Ins::TupleWide { dst, elements },
            }),
            PrimOp::TupleField(index) | PrimOp::Field(index) => {
                let src = one()?;
                let at = FieldAt::new(index);
                let lent = args.iter().any(|x| x.pass == Pass::Part);
                if !lent {
                    return Ok(Ins::Field { dst, src, at });
                }
                if let Some(kind) = self.kinds.get_mut(dst.0.0 as usize) {
                    *kind = kind.map(lent_to);
                }
                Ok(Ins::FieldLent { dst, src, at })
            }
        }
    }
}

/// How many entries a table of variants may have for each one that has an arm, and
/// how many in any case. A type may have thousands that no arm names.
const TABLE_FILL: usize = 4;
const TABLE_ANY: usize = 8;

/// So few Ints that a test for each is no dearer than a table.
const FEW_INTS: usize = 2;

/// So few that are far from each other that a test for each is no dearer than to look
/// for one among them.
const FEW_FAR: usize = 8;

/// Where in `numbers`, which are in order, the longest run is of those that are near
/// each other. A table of them has a place for at least one entry in four, and for
/// the rest of an instruction to name how long it is.
fn near(numbers: &[i64]) -> std::ops::Range<usize> {
    let (mut best, mut start) = (0..0, 0usize);
    for (i, n) in numbers.iter().enumerate() {
        let first = numbers.get(start).copied().unwrap_or(*n);
        let len = i.saturating_sub(start).saturating_add(1);
        let room = len.saturating_mul(TABLE_FILL).min(MAX_TABLE);
        let room = i64::try_from(room).unwrap_or(i64::MAX);
        if n.checked_sub(first).is_none_or(|span| span >= room) {
            start = i;
        }
        let end = i.saturating_add(1);
        if end.saturating_sub(start) > best.len() {
            best = start..end;
        }
    }
    best
}

/// Every value that `arms` name, in order, each of which has to be there once, and
/// each arm has to be for one.
fn once_each<K: Copy + Ord>(arms: &Arms<K>) -> Result<Vec<K>, Broken> {
    let mut keys: Vec<K> = arms.iter().flat_map(|(keys, _)| keys).copied().collect();
    keys.sort_unstable();
    let empty = arms.iter().any(|(keys, _)| keys.is_empty());
    match !empty && keys.is_sorted_by(|a, b| a < b) {
        true => Ok(keys),
        false => Err(Broken::Cases),
    }
}

/// How many numbers a table is for at the most.
const MAX_TABLE: usize = 60_000;

/// One way a switch on a variant can go.
struct Outcome<'c> {
    e: &'c CoreExpr,
    /// Whether it is for constructors with no fields.
    plain: bool,
    /// The one variant it is for, when there is one.
    only: Option<u16>,
}

/// What a call calls.
enum Calls {
    /// This function, by name.
    Func(FuncIdx),
    /// The running function, which is this one, as the same closure.
    Own(FuncIdx),
    /// The function value here.
    Value(Arg<VReg>),
    /// Nothing. The call cannot be right, and this stops the run in its place.
    Bad(Ins<VReg>),
}

/// Operands that sit in the instruction, or a list of them.
enum Fit<I, L> {
    Inline(I),
    Listed(L),
}

/// The arguments of a call or a constructor.
type Passed<const N: usize> = Fit<Args<VReg, N>, ArgList>;

/// The number a constant is, when an instruction can hold it.
fn number(c: Option<&Const>) -> Option<Number> {
    match c? {
        Const::Int(n) => SmallInt::new(*n).map(Number::Int),
        Const::Float(x) => Some(Number::Float(Float::new(*x))),
        Const::String(_) | Const::Binary { .. } => None,
    }
}

// The instruction that does `op`, or `None` when there is none that holds the
// constant on that side.

/// The instruction of a family that does `op`, on the operands in braces. A
/// family that has no instruction for some operators says what to do for
/// those.
macro_rules! instr_for {
    ([$op:ident $operands:tt $($rest:pat => $other:expr)?] $($name:ident $does:path),*) => {
        match $op { $($does => Ins::$name $operands,)* $($rest => $other,)? }
    };
    (
        [$op:ident $operands:tt $($rest:pat => $other:expr)?]
        $($name:ident $jump:ident $does:path),*
    ) => {
        match $op { $($does => Ins::$name $operands,)* $($rest => $other,)? }
    };
}

type D = Dst<VReg>;
type S = Src<VReg>;
type I = IntSrc<VReg>;

fn int_arith(op: Arith, dst: D, a: I, b: I) -> Ins<VReg> {
    int_arith!(instr_for op { dst, a, b })
}

fn int_arith_k(op: Arith, dst: D, a: I, k: SmallInt) -> Option<Ins<VReg>> {
    Some(int_arith_k!(instr_for op { dst, a, k }
        Arith::Add | Arith::Sub => return int_step(op, dst, a, k)))
}

/// `a + k` or `a - k`. One of a number below 0 is the other of what is as far above 0, and no small
/// Int is as far above 0 as the lowest is below.
pub(super) fn int_step(op: Arith, dst: D, a: I, k: SmallInt) -> Option<Ins<VReg>> {
    if let Some(k) = Amount::new(k) {
        return Some(int_step!(instr_for op { dst, a, k }
            Arith::Mul | Arith::Div | Arith::Rem => return None));
    }
    let k = Amount::new(SmallInt::new(k.get().checked_neg()?)?)?;
    match op {
        Arith::Add => Some(Ins::IntSubK { dst, a, k }),
        Arith::Sub => Some(Ins::IntAddK { dst, a, k }),
        Arith::Mul | Arith::Div | Arith::Rem => None,
    }
}

fn int_arith_k_first(op: Arith, dst: D, k: SmallInt, a: I) -> Option<Ins<VReg>> {
    Some(int_arith_k_first!(instr_for op { dst, k, a }
        Arith::Add | Arith::Mul | Arith::Div | Arith::Rem => return None))
}

fn int_compare(op: Compare, dst: D, a: I, b: I) -> Ins<VReg> {
    int_compare!(instr_for op { dst, a, b }
        Compare::GT | Compare::GE => int_compare(op.swapped(), dst, b, a))
}

fn int_compare_k(op: Compare, dst: D, a: I, k: SmallInt) -> Ins<VReg> {
    let k = k.word();
    int_compare_k!(instr_for op { dst, a, k })
}

fn float_arith(op: Arith, dst: D, a: S, b: S) -> Ins<VReg> {
    float_arith!(instr_for op { dst, a, b })
}

fn float_arith_k(op: Arith, dst: D, a: S, k: Float) -> Option<Ins<VReg>> {
    Some(float_arith_k!(instr_for op { dst, a, k } Arith::Rem => return None))
}

fn float_arith_k_first(op: Arith, dst: D, k: Float, a: S) -> Option<Ins<VReg>> {
    Some(float_arith_k_first!(instr_for op { dst, k, a }
        Arith::Add | Arith::Mul | Arith::Rem => return None))
}

fn float_order(op: Order, dst: D, a: S, b: S) -> Ins<VReg> {
    float_compare!(instr_for op { dst, a, b }
        Order::Gt | Order::Ge => float_order(op.swapped(), dst, b, a))
}

fn float_order_k(op: Order, dst: D, a: S, k: Float) -> Ins<VReg> {
    float_compare_k!(instr_for op { dst, a, k })
}

/// The test that jumps to `to` where `ins` goes on at the next instruction, and goes on where that
/// jumps. Only a comparison of numbers and a test for a constructor have one.
pub(super) fn other_way(ins: &Ins<VReg>, to: Label) -> Option<Ins<VReg>> {
    if let Ins::JumpUnlessTag { src, tag, .. } = *ins {
        return Some(Ins::JumpIfTag { src, tag, to });
    }
    if let Ins::ArrayUncons {
        head, tail, src, ..
    } = *ins
    {
        let hit = to;
        return Some(Ins::ArrayNext {
            head,
            tail,
            src,
            hit,
        });
    }
    let cond = VReg(0);
    let dst = Dst(cond);
    macro_rules! ints {
        ([] $($name:ident $jump:ident $op:path),*) => {
            $(if let Ins::$jump { a, b, .. } = *ins {
                // The two may change places, and of two that are one the second says if it ends.
                let two = a.reg != b.reg;
                let compare = int_compare($op.opposite(), dst, a.other_way(), b.other_way());
                return jump_unless(&compare, cond, to).filter(|_| two);
            })*
        };
    }
    macro_rules! ints_k {
        ([] $($name:ident $jump:ident $op:path),*) => {
            $(if let Ins::$jump { a, k, .. } = *ins {
                let k = SmallInt::new(k.get())?;
                let compare = int_compare_k($op.opposite(), dst, a.other_way(), k);
                return jump_unless(&compare, cond, to);
            })*
        };
    }
    macro_rules! floats {
        ([] $($name:ident $jump:ident $op:path),*) => {
            $(if let Ins::$jump { a, b, .. } = *ins {
                return jump_unless(&float_order($op.opposite(), dst, a, b), cond, to);
            })*
        };
    }
    macro_rules! floats_k {
        ([] $($name:ident $jump:ident $op:path),*) => {
            $(if let Ins::$jump { a, k, .. } = *ins {
                return jump_unless(&float_order_k($op.opposite(), dst, a, k), cond, to);
            })*
        };
    }
    int_compare!(ints);
    int_compare_k!(ints_k);
    float_compare!(floats);
    float_compare_k!(floats_k);
    None
}

/// The jump to `to` unless the comparison holds that `ins` stores in `cond`,
/// or `None` when it stores no comparison of numbers there.
fn jump_unless(ins: &Ins<VReg>, cond: VReg, to: Label) -> Option<Ins<VReg>> {
    macro_rules! of_pairs {
        ([] $($name:ident $jump:ident $op:path),*) => {
            $(if let Ins::$name { dst, a, b } = *ins && dst.0 == cond {
                return Some(Ins::$jump { a, b, to });
            })*
        };
    }
    macro_rules! with_constants {
        ([] $($name:ident $jump:ident $op:path),*) => {
            $(if let Ins::$name { dst, a, k } = *ins && dst.0 == cond {
                return Some(Ins::$jump { a, k, to });
            })*
        };
    }
    int_compare!(of_pairs);
    int_compare_k!(with_constants);
    float_compare!(of_pairs);
    float_compare_k!(with_constants);
    None
}

/// Whether `e` gives up some values and jumps.
fn only_jumps(mut e: &CoreExpr) -> bool {
    while let CoreExpr::Drop { body, .. } = e {
        e = body;
    }
    matches!(e, CoreExpr::Jump { .. })
}

/// The jump where the comparison of two Ints holds that `ins` is a jump unless it holds.
fn jump_if(ins: &Ins<VReg>) -> Option<Ins<VReg>> {
    macro_rules! other_way {
        ($($name:ident => $other:ident),*) => {
            $(if let Ins::$name { a, k, to } = *ins {
                return Some(Ins::$other { a, k, to });
            })*
        };
    }
    other_way!(
        JumpUnlessIntEqK => JumpUnlessIntNeK, JumpUnlessIntNeK => JumpUnlessIntEqK,
        JumpUnlessIntLtK => JumpUnlessIntGeK, JumpUnlessIntGeK => JumpUnlessIntLtK,
        JumpUnlessIntLeK => JumpUnlessIntGtK, JumpUnlessIntGtK => JumpUnlessIntLeK
    );
    if let Ins::JumpUnlessIntEq { a, b, to } = *ins {
        Some(Ins::JumpUnlessIntNe { a, b, to })
    } else if let Ins::JumpUnlessIntNe { a, b, to } = *ins {
        Some(Ins::JumpUnlessIntEq { a, b, to })
    } else if let Ins::JumpUnlessIntLt { a, b, to } = *ins {
        // Of two that are one value the second is the one that may end it.
        (a.reg != b.reg).then_some(Ins::JumpUnlessIntLe { a: b, b: a, to })
    } else if let Ins::JumpUnlessIntLe { a, b, to } = *ins {
        (a.reg != b.reg).then_some(Ins::JumpUnlessIntLt { a: b, b: a, to })
    } else {
        None
    }
}

/// What a value of type `ty` may be.
fn kind_of(pool: &ResolvedPool, ty: RTy) -> Result<Makes, ForeignRTy> {
    Ok(match (pool.repr(ty)?, pool.prim_of(ty)?) {
        (Repr::Word, _) => Makes::NoCell,
        (Repr::Counted, Some(Prim::Int)) => Makes::Int,
        (Repr::Counted, Some(Prim::Float | Prim::String) | None) => Makes::Any,
    })
}

/// How deep a type is looked into for a handle.
const QUIET_DEPTH: usize = 4;

/// Whether a value of type `ty` holds no handle, as far as can be told without the types that the
/// program declares: one with no cells, a string, a number, and an array or a tuple of those.
fn is_quiet(pool: &ResolvedPool, ty: RTy, depth: usize) -> Result<bool, ForeignRTy> {
    if pool.repr(ty)? == Repr::Word || pool.prim_of(ty)?.is_some() {
        return Ok(true);
    }
    let array = pool.con_id(ty)? == Some(pool.prims().array);
    let (Some(parts), Some(depth)) = (pool.parts(ty)?, depth.checked_sub(1)) else {
        return Ok(false);
    };
    let mut quiet = array || pool.tuple_len(ty)?.is_some();
    for part in parts {
        quiet = quiet && is_quiet(pool, *part, depth)?;
    }
    Ok(quiet)
}

/// What one walk over a function's body finds out.
#[derive(Default)]
struct Survey<'e> {
    /// How many times each local is read. A `Drop` counts as a read.
    reads: HashMap<LocalId, u32>,
    /// The highest local bound or read.
    highest: Option<u32>,
    /// Every place that binds a local.
    binds: Vec<&'e CoreBind>,
    /// [`Draft::closure`].
    closure: ReadsClosure,
}

impl<'e> Survey<'e> {
    fn name(&mut self, l: LocalId) {
        self.highest = self.highest.max(Some(l.0));
    }

    fn bind(&mut self, b: &'e CoreBind) {
        self.name(b.id);
        self.binds.push(b);
    }

    /// [`Draft::kinds`] of a function whose locals are below `values`.
    fn kinds(&self, pool: &ResolvedPool, values: u32) -> Result<Vec<Option<Makes>>, Unfit> {
        let mut kinds = vec![None; values as usize];
        for b in &self.binds {
            if let Some(kind) = kinds.get_mut(b.id.0 as usize) {
                *kind = Some(kind_of(pool, b.ty).map_err(|_| Broken::NoType)?);
            }
        }
        Ok(kinds)
    }

    /// [`Draft::closes_nothing`] of the same.
    fn closes_nothing(&self, pool: &ResolvedPool, values: u32) -> Result<Vec<bool>, Unfit> {
        let mut all = vec![false; values as usize];
        for b in &self.binds {
            if let Some(closes_nothing) = all.get_mut(b.id.0 as usize) {
                let prim = pool.prim_of(b.ty).map_err(|_| Broken::NoType)?;
                *closes_nothing = match prim {
                    Some(Prim::Int | Prim::String) => true,
                    Some(Prim::Float) | None => false,
                };
            }
        }
        Ok(all)
    }

    /// [`Draft::quiet`] of the same.
    fn quiet(&self, pool: &ResolvedPool, values: u32) -> Result<Vec<bool>, Unfit> {
        let mut all = vec![false; values as usize];
        for b in &self.binds {
            if let Some(quiet) = all.get_mut(b.id.0 as usize) {
                *quiet = is_quiet(pool, b.ty, QUIET_DEPTH).map_err(|_| Broken::NoType)?;
            }
        }
        Ok(all)
    }

    fn read(&mut self, l: LocalId) {
        let n = self.reads.entry(l).or_default();
        *n = n.saturating_add(1);
        self.name(l);
    }

    fn atom(&mut self, atom: &Atom) {
        atom.for_each_operand(|l| self.read(l));
        if let Atom::Load(load) = atom {
            self.closure = self.closure.max(match load {
                Load::Global(_) | Load::SelfClosure => ReadsClosure::Nothing,
                Load::Capture(_) => ReadsClosure::Captures,
            });
        }
    }
}

fn survey(f: &CoreFn) -> Survey<'_> {
    let mut out = Survey::default();
    f.params.iter().for_each(|p| out.bind(p));
    let mut stack = vec![&f.body];
    while let Some(e) = stack.pop() {
        match e {
            CoreExpr::Let { bind, rhs, body } => {
                out.bind(bind);
                out.atom(rhs);
                stack.push(body);
            }
            CoreExpr::LetParts {
                binds,
                callee,
                args,
                body,
            } => {
                binds.iter().for_each(|b| out.bind(b));
                let all = callee.operand().into_iter().chain(args.iter().copied());
                all.for_each(|x| out.read(x.local));
                stack.push(body);
            }
            CoreExpr::SetGlobal { value, body, .. } => {
                out.read(value.local);
                stack.push(body);
            }
            CoreExpr::Join {
                params, cont, body, ..
            } => {
                params.iter().for_each(|p| out.bind(p));
                stack.push(cont);
                stack.push(body);
            }
            CoreExpr::Drop { locals, body, .. } => {
                locals.iter().for_each(|l| out.read(*l));
                stack.push(body);
            }
            CoreExpr::Open {
                cell, fields, body, ..
            } => {
                out.read(*cell);
                fields.iter().for_each(|(_, b)| out.bind(b));
                stack.push(body);
            }
            CoreExpr::Switch {
                scrut,
                cases,
                default,
            } => {
                out.read(scrut.local);
                stack.extend(cases.arms());
                stack.extend(default.as_deref());
            }
            CoreExpr::NoArm => {}
            CoreExpr::Probe {
                args,
                binds,
                hit,
                miss,
                ..
            } => {
                args.iter().for_each(|x| out.read(x.local));
                binds.iter().flatten().for_each(|b| out.bind(b));
                stack.push(hit);
                stack.push(miss);
            }
            CoreExpr::If { cond, then, els } => {
                out.read(cond.local);
                stack.push(then);
                stack.push(els);
            }
            CoreExpr::Ret(value) => out.read(value.local),
            CoreExpr::RetParts(values) => values.iter().for_each(|x| out.read(x.local)),
            CoreExpr::TailCall { callee, args } => {
                let all = callee.operand().into_iter().chain(args.iter().copied());
                all.for_each(|x| out.read(x.local));
            }
            CoreExpr::Jump { args, .. } => args.iter().for_each(|x| out.read(x.local)),
        }
    }
    out
}

#[cfg(test)]
mod tests;
