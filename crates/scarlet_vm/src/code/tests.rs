use super::ins::{Label, MaybeDst, MaybeHit, VReg};
use super::moves::Body;
use super::translate::{Draft, Miss, Step, TailTo};
use super::*;
use crate::array::End;
use crate::frozen::Lit;
use crate::heap::{Ctor, Layout, Numbering};
use crate::text;
use scarlet_ir::core_ir::{Const, LocalId, Use, VariantRef};

mod ended;
mod mutants;
pub(super) mod programs;
pub(super) mod ran;
pub(super) mod random;
mod stated;

/// A program with calls, a loop by tail call, matches on a variant and on an Int
/// with a few arms and with many, an `if` and a map lookup that jumps, so its
/// functions have blocks of every shape.
pub(super) const SHAPES: &str = "import scarlet/map\n\
        type L {\n\tCons(h Int, t L)\n\tEnd\n}\n\
        fn build(n Int, acc L) L {\n\
        \tif n == 0 { acc } else { build(n - 1, Cons(n, acc)) }\n\
        }\n\
        fn sum(l L, acc Int) Int {\n\
        \tmatch l {\n\
        \t\tCons(h, t) -> sum(t, acc + h)\n\
        \t\tEnd -> acc\n\
        \t}\n\
        }\n\
        fn name(n Int) String {\n\
        \tmatch n {\n\
        \t\t0 -> \"none\"\n\
        \t\t1 -> \"one\"\n\
        \t\t_ -> if n < 0 { \"fewer\" } else { \"more\" }\n\
        \t}\n\
        }\n\
        type S {\n\tA\n\tB(n Int)\n\tC\n\tD(n Int, m Int)\n}\n\
        fn pick(s S) Int {\n\
        \tmatch s {\n\
        \t\tA -> 1\n\
        \t\tB(n) -> n\n\
        \t\tC -> 3\n\
        \t\tD(n, m) -> n + m\n\
        \t}\n\
        }\n\
        fn digit(n Int) String {\n\
        \tmatch n {\n\
        \t\t0 | 2 -> \"even\"\n\
        \t\t1 -> \"one\"\n\
        \t\t3 -> \"three\"\n\
        \t\t1000000 -> \"many\"\n\
        \t\t_ -> \"other\"\n\
        \t}\n\
        }\n\
        fn none(xs Array(Int), n Int) Array(Int) {\n\
        \tmatch xs {\n\
        \t\t[] -> if n > 0 { none([n], n - 1) } else { [] }\n\
        \t\t[_, ..t] -> none(t, n - 1)\n\
        \t}\n\
        }\n\
        fn found(m map::Map(Int, Int), k Int) Int {\n\
        \tmatch map::get(m, k) {\n\
        \t\tSome(v) -> v\n\
        \t\tNone -> 0\n\
        \t}\n\
        }\n\
        pub fn main() {\n\
        \tprintln(sum(build(10, End), 0))\n\
        \tprintln(name(3))\n\
        \tprintln(pick(D(1, pick(B(2)))))\n\
        \tprintln(digit(2))\n\
        \tprintln(none([], 4))\n\
        \tprintln(found(map::set(map::new(), 1, 2), 1))\n\
        }\n";

pub(super) fn program(src: &str) -> Program {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{:?}", result.diagnostics());
    result.into_runnable().expect("a clean compile is runnable")
}

/// Load `program` whether or not its counts balance.
pub(super) fn load(program: &Program, audit: Audit) -> Result<Checked, Stop> {
    let extra = emit::Extra { count: None, audit };
    let made = make(program, &|_, _, _| Ok(()), extra)?;
    Ok(Checked::trust(made.code))
}

/// [`load`], counted.
pub(super) fn load_counted(program: &Program, audit: Audit) -> Result<CountedCode, Stop> {
    let mut blocks = Vec::new();
    let count = Some(&mut blocks);
    let made = make(program, &|_, _, _| Ok(()), emit::Extra { count, audit })?;
    let code = Checked::trust(made.code);
    Ok(CountedCode { code, blocks })
}

impl Code {
    /// The same with what the loader puts behind the last instruction.
    pub(crate) fn filled(mut self) -> Code {
        self.fill().expect("room for one more");
        self
    }
}

impl Checked {
    /// [`load`], with no more than `room` of each function's values in registers at once, and its
    /// cells in pieces of `piece` fields. What it makes is checked.
    pub(crate) fn spilled(
        program: &Program,
        narrow: (usize, usize),
        audit: Audit,
    ) -> Result<Checked, Stop> {
        verify::check(
            spilled(program, narrow, audit)?,
            audit == Audit::EachInstruction,
        )
    }
}

/// What [`Checked::spilled`] checks.
pub(super) fn spilled(
    program: &Program,
    (room, piece): (usize, usize),
    audit: Audit,
) -> Result<Made, Stop> {
    let source = &Source::new(program)?;
    let mut tables = Tables::default();
    let mut fitted = |f: &LoweredFn, this| {
        let narrow = Some(Narrow { room, piece });
        let body = fit_core(source, &f.core, this, f.lent(), narrow, &mut tables);
        let name = format!("{}.{}", f.module, f.name);
        let (params, results) = (f.core.params.len(), f.core.results.count());
        match body {
            Ok(body) => Fitted::new(name, params, results, body),
            Err(Unfit::Missing(what)) => {
                let why = tables.why(Why::Missing(what)).expect("room for one more");
                Fitted::bad(name, params, results, f.lent(), why)
            }
            Err(why) => panic!("{name}: {why:?}"),
        }
    };
    let (mut funcs, mut names) = (TiVec::new(), TiVec::new());
    for f in &program.fns {
        let this = funcs.next_idx().expect("room for one more");
        funcs.push(fitted(f, Some(this))).expect("room");
        names.push(f.name.clone()).expect("room");
    }
    let tops = program.inits.iter().chain([&program.toplevel]);
    let toplevels: Vec<Fitted> = tops.map(|f| fitted(f, None)).collect();
    let placed = emit::emit(&funcs, &toplevels, emit::Extra { count: None, audit })?;
    let empty = Empty::new(&mut tables.frozen).expect("room");
    let starts = (&placed.funcs).into_iter().map(Start::of).collect();
    let code = Code {
        ins: placed.ins,
        lists: placed.lists,
        frozen: tables.frozen.finish(),
        whys: tables.whys,
        funcs: placed.funcs,
        starts,
        toplevels: placed.toplevels,
        main: program.main,
        globals: program.globals,
        within: Default::default(),
        types: program.types.clone(),
        ctors: source.ctors.clone(),
        names,
        abi: source.abi,
        empty,
    };
    Ok(Made {
        code,
        funcs,
        toplevels,
        laid: placed.laid,
    })
}

/// [`translate::translate`] of a function that is no clone.
pub(super) fn translate<'c, 'p>(
    source: &'c Source<'p>,
    core: &'c CoreFn,
    this: Option<FuncIdx>,
    tables: &'c mut Tables<'p>,
) -> Result<Draft, Unfit> {
    translate::translate(source, core, this, Lent::NONE, Cells::Whole, tables)
}

/// Each of `regs`, shared.
pub(super) fn shared<R: Copy>(regs: &[R]) -> Vec<Arg<R>> {
    regs.iter().copied().map(Arg::shared).collect()
}

/// The local `l` as an operand that does not end there.
pub(super) fn copied(l: u32) -> Use {
    Use::copy(LocalId(l))
}

/// A constructor of one field, for an instruction to name.
pub(super) fn a_ctor() -> Ctor {
    let v = VariantRef {
        type_id: scarlet_ir::TypeId(1),
        variant_idx: 5,
    };
    Numbering::default().add(v, 1).expect("the first one")
}

/// Every function and toplevel of `code`, in the order their code is.
pub(super) fn entries(code: &Code) -> Vec<&Entry> {
    (&code.funcs).into_iter().chain(&code.toplevels).collect()
}

/// The instructions of `entry`.
pub(super) fn body<'c>(code: &'c Code, entry: &Entry) -> &'c [Ins<Reg>] {
    &code.ins[entry.pc.index()..entry.end.index()]
}

/// The function of `code` whose name ends in `name`.
pub(super) fn named<'c>(code: &'c Code, name: &str) -> &'c Entry {
    let mut all = entries(code).into_iter();
    all.find(|e| e.name.ends_with(name))
        .unwrap_or_else(|| panic!("no function called {name}"))
}

impl From<Ins<VReg>> for Step {
    fn from(ins: Ins<VReg>) -> Step {
        Step::Ins(ins)
    }
}

/// A function's steps before its values have registers, for a test that writes
/// them out. `labels` are where each label stands.
pub(super) fn draft(
    values: u32,
    params: u32,
    steps: impl IntoIterator<Item: Into<Step>>,
    labels: &[usize],
) -> Draft {
    Draft {
        steps: steps.into_iter().map(Into::into).collect(),
        lists: Lists::default(),
        labels: labels.to_vec(),
        values,
        params: (0..params).map(VReg).collect(),
        words: Vec::new(),
        kinds: vec![Some(Makes::Any); values as usize],
        closes_nothing: vec![false; values as usize],
        quiet: vec![false; values as usize],
        closure: ReadsClosure::Nothing,
        lent: Lent::NONE,
        misses: Vec::new(),
        slots: 0,
        brief: VReg(values),
    }
}

/// The instructions of a draft that makes no tail call.
pub(super) fn instructions(d: &Draft) -> Vec<Ins<VReg>> {
    let ins = |step: &Step| match step {
        Step::Ins(ins) => *ins,
        Step::End(_) | Step::TailCall { .. } => panic!("{step:?}"),
    };
    d.steps.iter().map(ins).collect()
}

pub(super) fn same_step(step: &Step) -> Step {
    match step {
        Step::Ins(ins) => Step::Ins(*ins),
        Step::End(v) => Step::End(*v),
        Step::TailCall { to, args } => Step::TailCall {
            to: *to,
            args: args.clone(),
        },
    }
}

fn copy_lists(lists: &Lists<VReg>) -> Lists<VReg> {
    Lists {
        regs: lists.regs.clone(),
        args: lists.args.clone(),
        calls: lists.calls.clone(),
        dsts: lists.dsts.clone(),
        sets: lists.sets.clone(),
        tables: lists.tables.clone(),
        places: lists.places.clone(),
        splits: lists.splits.clone(),
        gone: lists.gone.clone(),
    }
}

pub(super) fn copy_of(d: &Draft) -> Draft {
    Draft {
        steps: d.steps.iter().map(same_step).collect(),
        lists: copy_lists(&d.lists),
        labels: d.labels.clone(),
        values: d.values,
        params: d.params.clone(),
        closes_nothing: d.closes_nothing.clone(),
        quiet: d.quiet.clone(),
        words: d.words.clone(),
        kinds: d.kinds.clone(),
        closure: d.closure,
        lent: d.lent,
        misses: d.misses.clone(),
        slots: d.slots,
        brief: d.brief,
    }
}

/// `d` as far as a body that is not laid out, when it fits.
pub(super) fn expanded(mut d: Draft) -> Option<(Body, Vec<Miss>)> {
    let misses = std::mem::take(&mut d.misses);
    let body = live::settle(&mut d).and_then(|held| moves::expand(alloc::allocate(d, &held)?));
    match body {
        Ok(body) => Some((body, misses)),
        Err(Unfit::TooMany(Limit::Values)) => None,
        Err(why) => panic!("{why:?}"),
    }
}

/// `body` as a loop that ends in its test.
pub(super) fn turned(mut body: Body) -> Result<Body, Unfit> {
    let kept = turn::keep(&mut body);
    turn::turn(body, kept)
}

pub(super) fn same_body(body: &Body) -> Body {
    Body {
        ins: body.ins.clone(),
        lists: copy_lists(&body.lists),
        labels: body.labels.clone(),
        regs: body.regs.clone(),
        kinds: body.kinds.clone(),
        words: body.words.clone(),
        params: body.params.clone(),
        own: body.own,
        closure: body.closure,
        lent: body.lent,
        turned: body.turned.clone(),
    }
}

/// Each place an instruction may continue at instead of at the next one, in the
/// order it names them.
pub(super) fn targets<R: super::ins::Names>(ins: &Ins<R>, lists: &Lists<R>) -> Vec<R::To> {
    let mut all = Vec::new();
    ins.targets(lists, &mut |to| all.push(to));
    all
}

/// The instructions a draft is written out with.
pub(super) mod of {
    use super::super::ins::OwnRoom;
    use super::*;
    use crate::value::Value;

    pub(crate) fn constant(dst: u32) -> Ins<VReg> {
        Ins::Const {
            dst: Dst(VReg(dst)),
            value: Value::NIL,
        }
    }

    pub(crate) fn int(dst: u32, n: i64) -> Ins<VReg> {
        Ins::Const {
            dst: Dst(VReg(dst)),
            value: Value::int(n).expect("it is small"),
        }
    }

    pub(crate) fn mv(dst: u32, src: u32) -> Ins<VReg> {
        Ins::Move {
            dst: Dst(VReg(dst)),
            src: Arg::shared(VReg(src)),
        }
    }

    pub(crate) fn ret(src: u32) -> Ins<VReg> {
        Ins::Ret {
            src: Taken(VReg(src)),
        }
    }

    /// The registers that `ins` gives up when it ends the frame with one value.
    pub(crate) fn gone_at(ins: &Ins<VReg>) -> Option<Vec<super::Reg>> {
        match ins {
            Ins::Ret { .. } => Some(Vec::new()),
            Ins::RetDrop { gone, .. } => Some(gone.0.regs().collect()),
            _ => None,
        }
    }

    /// End with what `src` holds. It gives up nothing that a drop in front of it
    /// would.
    pub(crate) fn halt(src: u32) -> Ins<VReg> {
        let src = Taken(VReg(src));
        Ins::Halt { src }
    }

    /// Leave for the function that `f` holds. It gives up every register.
    pub(crate) fn leave(f: u32) -> Ins<VReg> {
        Ins::TailCallValue {
            callee: Arg::shared(VReg(f)),
            args: Args::new(&shared(&[])).expect("room for none"),
            gone: Default::default(),
        }
    }

    pub(crate) fn drop(reg: u32) -> Ins<VReg> {
        Ins::Drop {
            reg: Dead(VReg(reg)),
        }
    }

    /// Take a constructor of two fields in `src` apart, with a register for
    /// each that is to have one.
    pub(crate) fn open(dsts: [Option<u32>; 2], src: u32) -> Ins<VReg> {
        let src = Taken(VReg(src));
        let like = Layout::new(a_ctor(), 2).unshared();
        if let [Some(a), Some(b)] = dsts {
            let dsts = [a, b].map(|dst| Dst(VReg(dst)));
            return Ins::Open2 { dsts, src, like };
        }
        let dsts = Fields::new(&dsts.map(|dst| MaybeDst::new(dst.map(VReg)))).expect("two");
        Ins::OpenSome2 { dsts, src, like }
    }

    pub(crate) fn len(dst: u32, src: u32) -> Ins<VReg> {
        Ins::ArrayLen {
            dst: AnyDst::fresh(VReg(dst)),
            src: Src(VReg(src)),
        }
    }

    pub(crate) fn jump(to: u32) -> Ins<VReg> {
        Ins::Jump { to: Label(to) }
    }

    pub(crate) fn unless(cond: u32, to: u32) -> Ins<VReg> {
        Ins::JumpIfFalse {
            cond: Src(VReg(cond)),
            to: Label(to),
        }
    }

    pub(crate) fn add(dst: u32, a: u32, b: u32) -> Ins<VReg> {
        Ins::IntAdd {
            dst: Dst(VReg(dst)),
            a: Src(VReg(a)).into(),
            b: Src(VReg(b)).into(),
        }
    }

    pub(crate) fn push(dst: u32, rest: u32, item: u32) -> Ins<VReg> {
        Ins::ArrayPush {
            dst: Dst(VReg(dst)),
            src: Arg::shared(VReg(rest)),
            item: Arg::shared(VReg(item)),
            end: End::Back,
        }
    }

    /// The first element of the array in `src` to `head`, when something is to have it,
    /// and the others to `tail`, or the run continues at `miss`.
    pub(crate) fn uncons(head: Option<u32>, tail: u32, src: u32, miss: u32) -> Ins<VReg> {
        Ins::ArrayUncons {
            head: MaybeHit::new(head.map(VReg)),
            tail: Hit(VReg(tail)),
            src: Arg::shared(VReg(src)),
            miss: Label(miss),
        }
    }

    /// Each element of the array in `src` to one of `elements`, and to `tail` what is
    /// behind them, or the run continues at `miss`. Without a tail it has no more.
    pub(crate) fn split(
        elements: &[Option<u32>],
        tail: Option<u32>,
        src: u32,
        miss: u32,
    ) -> Ins<VReg> {
        let hit = |v: &Option<u32>| MaybeHit::new(v.map(VReg));
        let length = Length {
            len: u32::try_from(elements.len()).expect("a few"),
            more: tail.is_some(),
        };
        let elements: Vec<_> = elements.iter().map(hit).collect();
        Ins::ArraySplit {
            to: Hits::new(&elements, hit(&tail)).expect("room for a few"),
            src: Arg::shared(VReg(src)),
            split: Near::new(Split { length, from: 0 }).expect("it is small"),
            miss: Label(miss),
        }
    }

    /// `dst` gets the array in `src` with `value` at `index`, or the run
    /// continues at `miss`.
    pub(crate) fn write(dst: u32, [src, index, value]: [u32; 3], miss: u32) -> Ins<VReg> {
        Ins::ArraySet {
            dst: Hit(VReg(dst)),
            src: Arg::shared(VReg(src)),
            index: Src(VReg(index)).into(),
            value: Arg::shared(VReg(value)),
            miss: Label(miss),
        }
    }

    pub(crate) fn find(dst: u32, [map, key]: [u32; 2], to: u32) -> Ins<VReg> {
        Ins::MapGet {
            dst: MaybeAnyHit::new(Some(VReg(dst))),
            map: Src(VReg(map)),
            key: Src(VReg(key)).into(),
            miss: Label(to),
        }
    }

    /// `dst` gets element `index` of the array in `src`, when something is to have it,
    /// or the run continues at `miss`.
    pub(crate) fn get(dst: Option<u32>, [src, index]: [u32; 2], miss: u32) -> Ins<VReg> {
        Ins::ArrayGet {
            dst: MaybeAnyHit::new(dst.map(VReg)),
            src: Src(VReg(src)),
            index: Src(VReg(index)).into(),
            miss: Label(miss),
        }
    }

    /// A tail call of the function to itself.
    pub(crate) fn again(args: &[u32]) -> Step {
        let args = args.iter().copied().map(VReg).collect();
        let to = TailTo::Own;
        Step::TailCall { to, args }
    }

    /// A tail call of function `f`.
    pub(crate) fn enter(f: u32, args: &[u32]) -> Step {
        let args = args.iter().copied().map(VReg).collect();
        let to = TailTo::Func(FuncIdx(f));
        Step::TailCall { to, args }
    }

    pub(crate) fn call(dst: u32, args: &[u32]) -> Ins<VReg> {
        let args = args.iter().map(|a| CallArg::shares(VReg(*a)));
        let args: Vec<CallArg<VReg>> = args.collect();
        let args = CallArgs::new(&args).expect("a few arguments");
        Ins::Call {
            to: super::super::ins::Callee(FuncIdx(0)),
            dst: Dst(VReg(dst)),
            args,
            own: OwnRoom::ALL,
        }
    }
}

/// A function that needs something the VM does not run, or that is not one the
/// compiler should have made, is one instruction that says so, and the others
/// load as they do.
#[test]
fn a_function_that_does_not_load_is_one_instruction() {
    let src = "import scarlet/internal\n\
               fn later(a Int, b Int) Int { internal::live_subjects() + a + b }\n\
               pub fn main() { println(1) }\n";
    let code = load(&program(src), Audit::Never).expect("the program loads");
    let later = named(&code, ".later");
    let [Ins::Bad { why }] = body(&code, later) else {
        panic!("one instruction: {:?}", body(&code, later));
    };
    let missing = Missing::Intrinsic(Intrinsic::InternalLiveSubjects);
    assert_eq!(code.why(*why), Stop::missing(missing));
    // Its arguments still arrive.
    assert_eq!((later.params, later.own), (2, Room(4)));
    let main = named(&code, "main.main");
    assert!(body(&code, main).len() > 1);
    let lost = Stop::broken(Broken::NoPlace);
    assert_eq!(code.why(WhyId(99)), lost);
}

/// Every literal that `body` makes a value of, in its order.
fn literals(body: &[Ins<Reg>]) -> Vec<Lit> {
    let made = body.iter().filter_map(|i| match i {
        Ins::Const { value, .. } => value.as_frozen(),
        _ => None,
    });
    made.collect()
}

/// A function that is taken through a second time names the literals of its
/// first try, and adds none.
#[test]
fn a_string_is_one_literal() {
    let texts: Vec<String> = (0..300).map(|i| format!(r#""s{i}""#)).collect();
    let src = format!(
        "fn f() Array(String) {{ [{}] }}\npub fn main() {{ println(f()) }}\n",
        texts.join(", ")
    );
    let code = load(&program(&src), Audit::Never).expect("the program loads");
    let wide = body(&code, named(&code, ".f"))
        .iter()
        .filter(|i| i.op() == Op::ArrayExtend);
    assert_eq!(wide.count(), 9, "the literal was made in pieces");
    let spelt = literals(body(&code, named(&code, ".f")));
    assert_eq!(spelt.len(), 300);
    for (n, lit) in spelt.iter().enumerate() {
        let text = text::of_literal(&code.frozen, *lit).expect("a string");
        assert_eq!(text.to_vec(), format!("s{n}").into_bytes());
    }
    // Each is two words, and they and what the rest of the program spells are
    // all the words there are.
    let mut words = std::collections::BTreeMap::new();
    for lit in literals(&code.ins) {
        let text = text::of_literal(&code.frozen, lit).expect("a string");
        words.insert(lit.bits(), 1 + text.len().div_ceil(8));
    }
    assert!(words.len() >= 300);
    // Every program has those of nothing.
    for empty in [code.empty.string, code.empty.binary] {
        let lit = empty.as_frozen().expect("a literal");
        words.entry(lit.bits()).or_insert(1);
    }
    let all = code.frozen.onward(Lit::from_bits(0)).len();
    assert_eq!(all, words.values().sum::<usize>());
}

/// What the loader says of each reason that a literal cannot be put in.
#[test]
fn a_literal_that_cannot_be_put_in_says_why() {
    let why = |n: NotFrozen| Unfit::from(n);
    assert_eq!(why(NotFrozen::Full), Unfit::TooLong);
    let short = Unfit::Broken(Broken::TooFewBytes);
    assert_eq!(why(NotFrozen::TooFewBytes), short);
}

/// A function that spells a binary with fewer bytes than its bits stops when it
/// is called, and the others load as they do.
#[test]
fn a_binary_with_too_few_bytes_is_one_functions_stop() {
    // It calls itself, so it is called and not put in the other.
    let src = "fn empty(n Int) Binary { if n == 0 { <<>> } else { empty(n - 1) } }\n\
               pub fn main() { println(empty(1)) }\n";
    let mut program = program(src);
    let code = load(&program, Audit::Never).expect("the program loads");
    let empty = body(&code, named(&code, ".empty"));
    assert!(empty.iter().any(|i| matches!(i, Ins::Const { .. })));
    let mut short = 0;
    for c in program.consts.iter_mut() {
        if let Const::Binary { bit_len, .. } = c {
            *bit_len = 1;
            short += 1;
        }
    }
    assert_eq!(short, 1);
    let code = load(&program, Audit::Never).expect("the program loads");
    let [Ins::Bad { why }] = body(&code, named(&code, ".empty")) else {
        panic!("one instruction");
    };
    assert_eq!(code.why(*why), Stop::broken(Broken::TooFewBytes));
    assert!(body(&code, named(&code, "main.main")).len() > 1);
}

/// The program's `main` is run as no closure, so one that reads captures is
/// refused before anything runs. One that only reads itself is not.
#[test]
fn a_main_that_reads_captures_is_refused() {
    let src = "fn through(f fn(Int) Int, n Int) Int { if n > 0 { f(n - 1) } else { n } }\n\
               pub fn main() {\n\
               \tkept = 7\n\
               \titself = fn(n) { through(itself, n) }\n\
               \tprintln(through(fn(n) n + kept, itself(3)))\n\
               }\n";
    let mut program = program(src);
    let code = load(&program, Audit::Never).expect("the program loads");
    let mut seen = Vec::new();
    for (func, entry) in (0..).map(FuncIdx).zip(&code.funcs) {
        program.main = Some(func);
        let stop = load(&program, Audit::Never).err();
        let func = entry.name.clone();
        let refused = Stop::broken(Broken::CalledByName { func });
        let reads = entry.closure == ReadsClosure::Captures;
        assert_eq!(stop, reads.then_some(refused), "{}", entry.name);
        seen.push(entry.closure);
    }
    seen.sort();
    let nothing = ReadsClosure::Nothing;
    assert_eq!(seen, [nothing, nothing, nothing, ReadsClosure::Captures]);
}

/// Every instruction but the first is some function's, and knows which.
#[test]
fn every_instruction_is_in_one_function() {
    let code = load(&program(SHAPES), Audit::Never).expect("the program loads");
    assert!(code.function_at(0).is_none());
    let mut next = 1;
    for entry in entries(&code) {
        assert_eq!(entry.pc.index(), next, "{}", entry.name);
        assert!(entry.end.index() > next, "{}", entry.name);
        for pc in next..entry.end.index() {
            let found = code.function_at(pc).expect("a function");
            assert_eq!(found.name, entry.name);
        }
        next = entry.end.index();
    }
    assert_eq!(next, code.ins.len());
    assert!(code.function_at(next).is_none());
}

/// A function never runs on into the one after it.
#[test]
fn every_function_ends_where_nothing_follows() {
    let code = load(&program(SHAPES), Audit::Never).expect("the program loads");
    for entry in entries(&code) {
        let last = body(&code, entry).last().expect("an instruction");
        assert!(!last.falls_through(), "{} ends in {last:?}", entry.name);
    }
}

/// The compiler refuses a function of too many parameters. If one gets here
/// all the same, it waits for what it needs, and so does a call that passes
/// as many. One of as many as there may be loads.
#[test]
fn a_function_takes_at_most_250_parameters() {
    let param = |i| format!("{}p{i} Int", if i == 0 || i == 249 { "" } else { "_" });
    let params: Vec<String> = (0..250).map(param).collect();
    let args: Vec<String> = (0..250).map(|i| format!("{}", i % 7)).collect();
    let src = format!(
        "fn many({}) Int {{ if p0 == 9 {{ calls() }} else {{ p0 + p249 }} }}\n\
         fn calls() Int {{ many({}) }}\n\
         pub fn main() {{ println(calls()) }}\n",
        params.join(", "),
        args.join(", "),
    );
    let why = |code: &Code, name: &str| match body(code, named(code, name)) {
        [.., Ins::Bad { why }] => Some(code.why(*why)),
        _ => None,
    };
    let mut program = program(&src);
    let code = load(&program, Audit::Never).expect("the program loads");
    assert_eq!(why(&code, ".many"), None);
    assert_eq!(why(&code, ".calls"), None);
    assert_eq!(named(&code, ".many").params, 250);

    let (many, calls) = (FuncIdx(0), FuncIdx(1));
    let f = program.fns.get_mut(many).expect("many");
    let mut last = f.core.params[249];
    last.id = scarlet_ir::core_ir::LocalId(10_000);
    f.core.params.push(last);
    let code = load(&program, Audit::Never).expect("the program loads");
    let stops = |missing| Some(Stop::missing(missing));
    assert_eq!(
        why(&code, ".many"),
        stops(Missing::TooMany {
            func: "main.many".into(),
            of: Limit::Parameters
        })
    );
    // The call passes too few now.
    assert!(
        body(&code, named(&code, ".calls"))
            .iter()
            .any(|i| i.op() == Op::Bad)
    );

    let mut e = &mut program.fns.get_mut(calls).expect("calls").core.body;
    while let scarlet_ir::core_ir::CoreExpr::Let { body, .. } = e {
        e = body;
    }
    let scarlet_ir::core_ir::CoreExpr::TailCall { args, .. } = e else {
        panic!("a call: {e}");
    };
    args.push(args[0]);
    let code = load(&program, Audit::Never).expect("the program loads");
    assert_eq!(
        why(&code, ".calls"),
        stops(Missing::TooMany {
            func: "main.calls".into(),
            of: Limit::Arguments
        })
    );
}

/// A constructor the VM builds on its own has to be one the program lists, with
/// as many fields as the VM gives it, and the program's constructors have to
/// fit in a header. A program that breaks either does not load at all.
#[test]
fn a_program_whose_constructors_are_not_as_the_vm_needs_does_not_load() {
    let whole = program("pub fn main() { Nil }\n");
    assert!(load(&whole, Audit::Never).is_ok());
    let stop = |change: fn(&mut Program)| {
        let mut broken = whole.clone();
        change(&mut broken);
        load(&broken, Audit::Never).err()
    };
    let abi = whole.abi;
    let unlisted = stop(|p| {
        let option = p.abi.some.type_id;
        p.types.remove(&option);
    });
    assert_eq!(unlisted, Some(Stop::broken(Broken::NoCtor(abi.some))));
    let with_fields = |v: VariantRef, want: usize| {
        let mut other = whole.clone();
        let of = other.types.get_mut(&v.type_id).expect("it is listed");
        let labels = vec!["f".to_string(); want];
        of.variants[usize::from(v.variant_idx)].fields = labels;
        load(&other, Audit::Never).err()
    };
    let wrong = |ctor, got, want| Some(Stop::broken(Broken::CtorFields { ctor, got, want }));
    for ctor in [abi.some, abi.ok, abi.err] {
        assert_eq!(with_fields(ctor, 1), None);
        for want in [0, 2, 3] {
            assert_eq!(with_fields(ctor, want), wrong(ctor, 1, want));
        }
    }
    assert_eq!(with_fields(abi.none, 1), wrong(abi.none, 0, 1));
    let too_many = stop(|p| {
        let many = p.types.get_mut(&p.abi.err.type_id).expect("Result");
        let one = many.variants[usize::from(p.abi.err.variant_idx)].clone();
        many.variants.resize(65_521, one);
    });
    assert_eq!(too_many, Some(Stop::TooManyConstructors));
}

/// The stdlib's types have the constructors the VM builds and reads, each with
/// as many fields as `Abi` says. A program that loads the modules of all of
/// them would not load if one did not.
#[test]
fn the_stdlibs_constructors_are_as_the_vm_needs() {
    let modules = [
        "binary",
        "io",
        "json",
        "http/h1",
        "http/headers",
        "net/address",
        "net/error",
        "net/socket",
        "net/tls",
    ];
    let imports: String = modules
        .iter()
        .map(|m| format!("import scarlet/{m}\n"))
        .collect();
    let program = program(&format!("{imports}pub fn main() {{ Nil }}\n"));
    let code = load(&program, Audit::Never).expect("it loads");
    let abi = code.abi;
    let there = [
        abi.radix.is_some(),
        abi.io.is_some(),
        abi.json.is_some(),
        abi.http.is_some(),
        abi.address.is_some(),
        abi.net.is_some(),
        abi.tls.is_some(),
    ];
    assert_eq!(there, [true; 7]);
}

// Tests name a register one way, whatever the field is that has it.

impl<R> From<Src<R>> for IntSrc<R> {
    fn from(Src(reg): Src<R>) -> IntSrc<R> {
        IntSrc::kept(reg)
    }
}

impl<R> From<Dst<R>> for AnyDst<R> {
    fn from(Dst(reg): Dst<R>) -> AnyDst<R> {
        AnyDst::fresh(reg)
    }
}

impl<R> From<Hit<R>> for AnyHit<R> {
    fn from(Hit(reg): Hit<R>) -> AnyHit<R> {
        AnyHit::fresh(reg)
    }
}

impl Ins<Reg> {
    /// The size of the frame that the instruction calls from.
    pub(crate) fn frame(&self) -> Option<Room> {
        self.own()
    }

    /// Whether the instruction ends the frame, or makes it another function's.
    pub(crate) fn goes_to(&self, lists: &Lists<Reg>) -> Vec<usize> {
        targets(self, lists)
            .into_iter()
            .map(|Pc(to)| to as usize)
            .collect()
    }

    pub(crate) fn ends_frame(&self) -> bool {
        self.leaves_frame()
    }
}

/// No set there is, for a tail call that gives up nothing.
impl Default for GoneList {
    fn default() -> GoneList {
        GoneList(u16::MAX)
    }
}

/// What a try that held too much gave is not there when another fits.
#[test]
fn only_the_try_that_fits_says_why_it_stops() {
    let names: String = (0..300).map(|i| format!("\tv{i} = a + {i}\n")).collect();
    let sums = (0..300).map(|i| format!("\ts{} = s{i} + v{i}\n", i + 1));
    let mut program = program(&format!(
        "fn wide(a Int) Int {{\n{names}\ts0 = 0\n{}\tif a > 3 {{ s300 }} else {{ a }}\n}}\n\
         pub fn main() {{ println(wide(4)) }}\n",
        sums.collect::<String>()
    ));
    let fns = std::mem::take(&mut program.fns);
    program.fns = fns
        .into_iter()
        .map(|mut f| {
            let mut e = &mut f.core.body;
            while let CoreExpr::Let { body, .. } | CoreExpr::Drop { body, .. } = e {
                e = body;
            }
            if let CoreExpr::If { els, .. } = e {
                **els = CoreExpr::NoArm;
            }
            f
        })
        .collect();
    let code = load(&program, Audit::Never).expect("it loads");
    let ops = |op: Op| code.ins.iter().filter(|ins| ins.op() == op).count();
    assert!(ops(Op::Spill) > 0);
    assert_eq!((ops(Op::Bad), code.whys.len()), (1, 1));
}

/// What is made on a way that stops has a register that nothing has had before. So with 254 values
/// in registers a function may not fit, and with 128 it does, or with none.
#[test]
fn a_function_is_tried_with_fewer_values_in_registers() {
    for (more, fits_128) in [(40, true), (140, false)] {
        let slots = |room: usize| {
            let (program, wide) = with_a_way_that_stops(more);
            let source = &Source::new(&program).expect("a whole program");
            let f = program.fns.get(wide).expect("it is there");
            let mut tables = Tables::default();
            let narrow = Some(Narrow { room, piece: PIECE });
            let lent = f.lent();
            let body = fit_core(source, &f.core, Some(wide), lent, narrow, &mut tables);
            body.map(|body| crate::frame::slots(body.own))
        };
        let many = Err(Unfit::TooMany(Limit::Values));
        assert_eq!(slots(MAX_VALUES), many);
        assert_eq!(slots(128).is_ok(), fits_128);
        let has = slots(128).or_else(|_| slots(0)).expect("it fits");
        assert!((100..200).contains(&has) == fits_128, "{has}");
        let (program, _) = with_a_way_that_stops(more);
        let extra = emit::Extra {
            count: None,
            audit: Audit::Never,
        };
        let made = make(&program, &|_, _, _| Ok(()), extra).expect("it is made");
        let code = verify::check(made, false).expect("it balances");
        assert_eq!(crate::frame::slots(named(&code, ".wide").own), has);
    }
}

/// A program with a function that holds 270 values, and on a way that stops makes `more`.
fn with_a_way_that_stops(more: usize) -> (Program, FuncIdx) {
    let n = 270;
    let lets = (0..n).map(|i| format!("x{i} = a * {i}\n"));
    let sums = (0..n).map(|i| format!("s{} = s{i} + x{i}\n", i + 1));
    let makes = (0..more).map(|i| format!("y{i} = a * {i}\n"));
    let adds = (0..more).map(|i| format!("t{} = t{i} + y{i}\n", i + 1));
    let src = format!(
        "fn wide(a Int) Int {{\n{}if a == 7 {{\n{}t0 = x0\n{}t{more}\n}} else {{\n\
         s0 = a\n{}s{n}\n}}\n}}\n\
         pub fn main() {{ println(wide(2)) }}\n",
        lets.collect::<String>(),
        makes.collect::<String>(),
        adds.collect::<String>(),
        sums.collect::<String>(),
    );
    let mut program = program(&src);
    let wide = (0..).map(FuncIdx).find(|i| {
        let f = program.fns.get(*i).expect("it is there");
        f.name == "wide"
    });
    let wide = wide.expect("it is there");
    fn end(mut e: &mut CoreExpr) -> &mut CoreExpr {
        while let CoreExpr::Let { .. } | CoreExpr::Drop { .. } = e {
            let (CoreExpr::Let { body, .. } | CoreExpr::Drop { body, .. }) = e else {
                unreachable!("it is one of these")
            };
            e = body;
        }
        e
    }
    // The way for 7 never comes to its end.
    let f = program.fns.get_mut(wide).expect("it is there");
    let CoreExpr::If { then, .. } = end(&mut f.core.body) else {
        panic!("it has two ways")
    };
    *end(then) = CoreExpr::NoArm;
    (program, wide)
}

/// A call of a value finds where its function starts by how many arguments that takes and whether it
/// keeps its closure, and by nothing else.
#[test]
fn a_start_is_for_one_kind_of_call() {
    let kinds = [ReadsClosure::Nothing, ReadsClosure::Captures];
    for (params, closure) in [0, 1, 2, 250]
        .into_iter()
        .flat_map(|n| kinds.map(|k| (n, k)))
    {
        for pc in [1, u32::MAX] {
            let start = Start::of(&Entry {
                name: String::new(),
                pc: EntryPc(pc),
                end: Pc(pc),
                params,
                results: 1,
                own: Room(9),
                closure,
            });
            for (n, keeps) in [0, 1, 2, 3, 250, 251]
                .into_iter()
                .flat_map(|n| [(n, false), (n, true)])
            {
                let is = usize::try_from(n) == Ok(params) && keeps == closure.keeps();
                assert_eq!(start.pc(n, keeps), is.then_some(pc as usize), "{n} {keeps}");
            }
        }
    }
    // Every function of a program has one.
    let src = "pub fn main() {\n\tk = 5\n\tprintln([1, 2] == [k, 2])\n}\n";
    let code = load(&program(src), Audit::Never).expect("it loads");
    let all: Vec<Start> = (&code.funcs).into_iter().map(Start::of).collect();
    assert_eq!(code.starts, all);
}
