use super::*;
use crate::Cases;
use crate::testkit::{
    bind, bound, field, func, iff, join, jump, local, ret, switch_on, tail_call, vref,
};
use scarlet_ir::TypeId;
use scarlet_ir::rty::{PrimIds, Repr};

/// Where the first worker goes.
const FIRST: usize = 10;

/// The types of the tests: an Int, a record of three Ints, others of one, of two and of five, what has two
/// constructors, a record whose end may be seen, and the record of three in a tuple.
struct Has {
    pool: ResolvedPool,
    int: RTy,
    t: RTy,
    one: RTy,
    two: RTy,
    five: RTy,
    sum: RTy,
    loud: RTy,
    pair: RTy,
}

fn has() -> Has {
    let mut pool = ResolvedPool::new(PrimIds::default());
    let int = pool.prims().int;
    let int = pool.mk_con(int, Repr::Counted, &[]).unwrap();
    let mut con = |id| pool.mk_con(TypeId(id), Repr::Counted, &[]).unwrap();
    let [t, one, two, five, sum, loud] = [50, 51, 52, 55, 56, 57].map(&mut con);
    let pair = pool.mk_tuple(&[int, t]).unwrap();
    Has {
        pool,
        int,
        t,
        one,
        two,
        five,
        sum,
        loud,
        pair,
    }
}

fn shapes() -> Shapes {
    let of = [
        (50, vec![3]),
        (51, vec![1]),
        (52, vec![2]),
        (55, vec![5]),
        (56, vec![3, 3]),
        (57, vec![3]),
    ];
    Shapes::new(of.map(|(id, fields)| (TypeId(id), fields)))
}

fn prim(op: PrimOp, args: &[u32]) -> Atom {
    Atom::prim(op, args.iter().copied().map(local).collect())
}

fn read(of: u32, i: u16) -> Atom {
    prim(PrimOp::Field(i), &[of])
}

fn update(id: i32, base: u32, sets: &[(u16, u32)]) -> Atom {
    Atom::Update {
        base: local(base),
        variant: vref(id, 0),
        sets: sets.iter().map(|(i, l)| (*i, local(*l))).collect(),
    }
}

fn made(id: i32, fields: &[u32]) -> Atom {
    Atom::Ctor {
        variant: vref(id, 0),
        fields: fields.iter().copied().map(local).collect(),
    }
}

fn known(f: u32) -> Callee {
    Callee::Known(FuncIdx(f))
}

fn call(callee: Callee, args: &[u32]) -> Atom {
    let args = args.iter().copied().map(local).collect();
    Atom::Call { callee, args }
}

type Lines = Vec<(CoreBind, Atom)>;

fn spine(lines: Lines, end: CoreExpr) -> CoreExpr {
    let lines = lines.into_iter().rev();
    lines.fold(end, |rest, (bind, rhs)| bound(bind, rhs, rest))
}

/// `core` with a type for each of its locals.
fn lowered(core: CoreFn) -> Lowered {
    let mut types: BTreeMap<u32, RTy> = core.params.iter().map(|p| (p.id.0, p.ty)).collect();
    nodes::each_ref(&core.body, &mut |e| {
        nodes::binds(e, &mut |b| {
            types.insert(b.id.0, b.ty);
        });
    });
    let last = types.keys().last().copied().unwrap_or(0);
    let locals = (0..=last).map(|id| types.get(&id).copied().unwrap_or(RTy(0)));
    Lowered {
        locals: locals.collect(),
        core,
        joins: 10,
        walked_back: false,
        within: Default::default(),
    }
}

impl Has {
    /// A function of a record of type `of`, %0, and an Int, %1.
    fn func(&self, of: RTy, body: CoreExpr) -> CoreFn {
        func(vec![bind(0, of), bind(1, self.int)], body, of)
    }

    /// `core` and what it is handed.
    fn plan(&self, fns: &[(&str, CoreFn)]) -> (Plan, Vec<(ModuleKey, Lowered)>) {
        let fns = fns.iter().map(|(module, core)| {
            let module = ModuleKey::of(&vec![module.to_string()]);
            (module, lowered(core.clone()))
        });
        let fns: Vec<(ModuleKey, Lowered)> = fns.collect();
        let funcs: Funcs<'_> = (0..)
            .map(FuncIdx)
            .zip(&fns)
            .map(|(f, (module, body))| (f, Func { module, body }))
            .collect();
        let types = Types {
            pool: &self.pool,
            shapes: &shapes(),
            quiet: &mut |ty| Ok(ty != self.loud),
        };
        let plan = Plan::new(types, &funcs, FIRST).expect("they are well made");
        (plan, fns)
    }

    /// The functions that get a worker.
    fn with_workers(&self, fns: &[(&str, CoreFn)]) -> Vec<u32> {
        let (plan, _) = self.plan(fns);
        plan.workers().map(|(f, _)| f.0).collect()
    }

    /// Whether `f`, which is all there is, gets one.
    fn goes(&self, f: CoreFn) -> bool {
        self.with_workers(&[("m", f)]) == [0]
    }

    /// The lines that make %5 out of the record %0, with its first field changed.
    fn turn(&self) -> Lines {
        vec![
            (bind(3, self.int), read(0, 0)),
            (bind(4, self.int), prim(PrimOp::IntAdd, &[3, 1])),
            (bind(6, self.int), read(0, 1)),
            (bind(7, self.int), read(0, 2)),
            (bind(5, self.t), made(50, &[4, 6, 7])),
        ]
    }

    /// A loop that gives the record back, or goes round as `turn` says.
    fn looped(&self, turn: CoreExpr) -> CoreFn {
        let body = iff(1, ret(0), turn);
        self.func(self.t, body)
    }

    /// A loop that goes round with %5, behind `more` lines.
    fn with(&self, more: Lines, end: CoreExpr) -> CoreFn {
        let mut lines = self.turn();
        lines.extend(more);
        self.looped(spine(lines, end))
    }
}

fn round() -> CoreExpr {
    tail_call(Callee::Self_, &[5, 1])
}

fn lines(f: &Lowered) -> Vec<String> {
    let text = f.core.to_string();
    let lines = text.lines().map(|l| l.trim_end().to_string());
    lines.filter(|l| !l.is_empty()).collect()
}

/// The function calls the worker where it made the record, and the worker calls itself.
#[test]
fn a_record_that_is_made_for_a_call_is_handed_over_in_parts() {
    let has = has();
    let f = has.with(vec![], round());
    let (plan, fns) = has.plan(&[("m", f)]);
    let workers: Vec<(FuncIdx, FuncIdx)> = plan.workers().collect();
    assert_eq!(workers, [(FuncIdx(0), FuncIdx(10))]);
    let (_, body) = &fns[0];
    let own = plan.calls(FuncIdx(0), body);
    let own = own.unwrap().expect("there is a call");
    assert_eq!(
        lines(&own),
        [
            "fn(%0:1, %1:0) -> :1",
            "  if %1",
            "    ret %0",
            "  else",
            "    let %3:0 = Field(0)(%0)",
            "    let %4:0 = IntAdd(%3, %1)",
            "    let %6:0 = Field(1)(%0)",
            "    let %7:0 = Field(2)(%0)",
            "    let %5:1 = ctor 50.0(%4, %6, %7)",
            "    let %8:0 = Field(0)(%5)",
            "    let %9:0 = Field(1)(%5)",
            "    let %10:0 = Field(2)(%5)",
            "    tail call fn#10(%1, %8, %9, %10)",
        ]
    );
    let worker = plan.worker(FuncIdx(0), body).unwrap();
    assert_eq!(
        lines(&worker),
        [
            "fn(%1:0, %8:0, %9:0, %10:0) -> :1",
            "  if %1",
            "    let %14:1 = ctor 50.0(%8, %9, %10)",
            "    ret %14",
            "  else",
            "    let %4:0 = IntAdd(%8, %1)",
            "    let %5:1 = ctor 50.0(%4, %9, %10)",
            "    let %11:0 = Field(0)(%5)",
            "    let %12:0 = Field(1)(%5)",
            "    let %13:0 = Field(2)(%5)",
            "    tail call self(%1, %11, %12, %13)",
        ]
    );
}

/// What an update makes is made out of what it keeps and what it sets.
#[test]
fn an_update_is_made_out_of_its_parts() {
    let has = has();
    let update = |base| {
        vec![
            (bind(3, has.int), read(0, 1)),
            (bind(4, has.int), read(0, 2)),
            (bind(6, has.int), read(0, 0)),
            (bind(5, has.t), update(50, base, &[(1, 1)])),
        ]
    };
    let f = has.looped(spine(update(0), round()));
    let (plan, fns) = has.plan(&[("m", f)]);
    let (_, body) = &fns[0];
    let own = plan.calls(FuncIdx(0), body).unwrap();
    assert_eq!(
        lines(&own.unwrap())[7..],
        [
            "    let %10:0 = Field(0)(%0)",
            "    let %11:0 = Field(2)(%0)",
            "    let %5:1 = ctor 50.0(%10, %1, %11)",
            "    let %7:0 = Field(0)(%5)",
            "    let %8:0 = Field(1)(%5)",
            "    let %9:0 = Field(2)(%5)",
            "    tail call fn#10(%1, %7, %8, %9)",
        ]
    );
    let worker = plan.worker(FuncIdx(0), body).unwrap();
    assert_eq!(
        lines(&worker)[5..6],
        ["    let %5:1 = ctor 50.0(%7, %1, %9)"]
    );
    // One that is not handed over is updated in what is made anew.
    let mut more = update(0);
    more.push((bind(20, has.t), self::update(50, 0, &[(2, 1)])));
    more.push((bind(21, has.int), read(20, 2)));
    let f = has.looped(spine(more, round()));
    let (plan, fns) = has.plan(&[("m", f)]);
    let worker = plan.worker(FuncIdx(0), &fns[0].1).unwrap();
    let text = lines(&worker).join("\n");
    assert!(
        text.contains("let %20:1 = ctor 50.0(%22, %23, %1)"),
        "{text}"
    );
}

/// So is one of what another way hands over, which then need not be there at all.
#[test]
fn an_update_of_what_is_handed_over_is_made_out_of_its_parts() {
    let has = has();
    let updates = vec![(bind(20, has.t), update(50, 5, &[(1, 1)]))];
    let ways = iff(1, spine(updates, ret(20)), round());
    let f = has.with(vec![], ways);
    let (plan, fns) = has.plan(&[("m", f)]);
    let (_, body) = &fns[0];
    let own = plan.calls(FuncIdx(0), body).unwrap();
    for text in [own.unwrap(), plan.worker(FuncIdx(0), body).unwrap()].map(|f| lines_of(&f)) {
        assert!(!text.contains("update"), "{text}");
        assert!(text.contains("let %20:1 = ctor 50.0(%"), "{text}");
    }
}

/// A call of itself that hands on the record stays in the worker, and any other goes to the function.
#[test]
fn a_worker_goes_on_as_itself_or_as_the_function() {
    let has = has();
    let other = vec![(bind(8, has.t), call(known(3), &[1]))];
    let twice = |end: CoreExpr| {
        let turn = spine(has.turn(), round());
        has.looped(iff(1, turn, end))
    };
    let of = |end: CoreExpr| {
        let (plan, fns) = has.plan(&[("m", twice(end))]);
        let worker = plan.worker(FuncIdx(0), &fns[0].1).unwrap();
        let own = plan.calls(FuncIdx(0), &fns[0].1);
        let last = |l: &Lowered| lines(l).last().cloned().unwrap_or_default();
        (last(&own.unwrap().unwrap()), last(&worker))
    };
    let (own, worker) = of(tail_call(Callee::Self_, &[0, 1]));
    assert_eq!(own.trim(), "tail call self(%0, %1)");
    assert_eq!(worker.trim(), "tail call self(%1, %8, %9, %10)");
    let (own, worker) = of(tail_call(known(0), &[0, 1]));
    assert_eq!(own.trim(), "tail call fn#0(%0, %1)");
    assert_eq!(worker.trim(), "tail call self(%1, %8, %9, %10)");
    for callee in [Callee::Self_, known(0)] {
        let (_, worker) = of(spine(other.clone(), tail_call(callee, &[8, 1])));
        assert_eq!(worker.trim(), "tail call fn#0(%8, %1)");
    }
}

/// A worker hands the fields on to itself where only another function makes the record.
#[test]
fn a_worker_hands_on_what_another_makes() {
    let has = has();
    let reads = field(bind(3, has.int), 0, 2, tail_call(known(1), &[3, 1]));
    let first = has.looped(iff(1, tail_call(Callee::Self_, &[0, 1]), reads));
    let makes = has.with(vec![], tail_call(known(0), &[5, 1]));
    let (plan, fns) = has.plan(&[("m", first), ("m", makes)]);
    let workers: Vec<u32> = plan.workers().map(|(f, _)| f.0).collect();
    assert_eq!(workers, [0]);
    let text = lines(&plan.worker(FuncIdx(0), &fns[0].1).unwrap()).join("\n");
    assert!(text.contains("tail call self(%1, %4, %5, %6)"), "{text}");
    assert!(!text.contains("%0"), "{text}");
    // There is none when the other is not called in turn.
    let reads = field(bind(3, has.int), 0, 2, ret(3));
    let first = has.looped(iff(1, tail_call(Callee::Self_, &[0, 1]), reads));
    let makes = has.with(vec![], tail_call(known(0), &[5, 1]));
    assert_eq!(has.with_workers(&[("m", first), ("m", makes)]), [0; 0]);
}

/// The function may read the record's fields, update it, hand it to itself and give it back.
#[test]
fn a_function_has_to_take_its_record_apart() {
    let has = has();
    let one = |rhs: Atom| vec![(bind(20, has.int), rhs)];
    assert!(has.goes(has.with(vec![], round())));
    assert!(has.goes(has.with(one(update(50, 0, &[(0, 1)])), round())));
    assert!(has.goes(has.with(one(prim(PrimOp::MakeTuple, &[1])), round())));
    // It is kept, or handed to something else or in another place.
    assert!(!has.goes(has.with(one(prim(PrimOp::MakeTuple, &[0])), round())));
    assert!(!has.goes(has.with(one(update(50, 0, &[(0, 0)])), round())));
    assert!(!has.goes(has.with(one(Atom::Local(local(0))), round())));
    assert!(!has.goes(has.with(one(call(known(3), &[0])), round())));
    let ends = |end: CoreExpr| has.goes(has.looped(iff(1, spine(has.turn(), round()), end)));
    assert!(ends(ret(0)));
    assert!(ends(tail_call(Callee::Self_, &[0, 1])));
    assert!(!ends(tail_call(Callee::Self_, &[1, 0])));
    assert!(!ends(tail_call(Callee::Self_, &[0, 0])));
    assert!(!ends(tail_call(known(3), &[0, 1])));
    assert!(!ends(tail_call(Callee::Local(local(0)), &[1])));
    let joined = join(0, vec![bind(30, has.t)], jump(0, &[0]), ret(30));
    assert!(!ends(joined));
    // It does no more than give it back.
    let makes = vec![(bind(5, has.t), made(50, &[1, 1, 1]))];
    assert!(!has.goes(has.looped(spine(makes, round()))));
    // It reads it behind a call, where the frame would hold all of its fields.
    let calls = |first: bool| {
        let mut lines = has.turn();
        let at = if first { 0 } else { 5 };
        lines.insert(at, (bind(20, has.int), call(known(3), &[1])));
        has.goes(has.looped(spine(lines, round())))
    };
    assert!(!calls(true));
    assert!(!calls(false), "what it makes is held over the call");
    let mut lines = has.turn();
    lines.insert(4, (bind(20, has.int), call(known(3), &[1])));
    assert!(has.goes(has.looped(spine(lines, round()))));
    // It reads the closure that it runs as.
    for load in [Load::SelfClosure, Load::Capture(crate::CaptureIdx(0))] {
        assert!(!has.goes(has.with(one(Atom::Load(load)), round())));
    }
}

/// It has to come back to itself, alone or through others.
#[test]
fn a_function_has_to_go_round() {
    let has = has();
    let turns = |callee| has.with(vec![], tail_call(callee, &[5, 1]));
    assert_eq!(has.with_workers(&[("m", turns(Callee::Self_))]), [0]);
    assert_eq!(has.with_workers(&[("m", turns(known(0)))]), [0]);
    assert_eq!(has.with_workers(&[("m", turns(known(1)))]), [0; 0]);
    let goes_back = [("m", turns(known(1))), ("m", turns(known(0)))];
    assert_eq!(has.with_workers(&goes_back), [0, 1]);
    let far = [
        ("m", turns(known(1))),
        ("m", turns(known(2))),
        ("m", turns(known(0))),
    ];
    assert_eq!(has.with_workers(&far), [0, 1, 2]);
    let ends = [("m", turns(known(1))), ("m", turns(Callee::Self_))];
    assert_eq!(has.with_workers(&ends), [1]);
    let once = has.with(vec![], ret(5));
    let ends = [("m", turns(known(1))), ("m", once)];
    assert_eq!(has.with_workers(&ends), [0; 0]);
    // One in another module is called as it was.
    let apart = [("m", turns(known(1))), ("n", turns(known(0)))];
    assert_eq!(has.with_workers(&apart), [0; 0]);
    let (plan, fns) = has.plan(&[("m", turns(Callee::Self_)), ("n", turns(known(0)))]);
    let (_, body) = &fns[1];
    let own = plan.calls(FuncIdx(1), body).unwrap();
    assert!(own.is_none());
}

/// A loop over a record of type `of`, which is type `id` with `n` fields, with `more` other parameters.
fn loop_of(has: &Has, of: RTy, id: i32, n: u16, more: u32) -> CoreFn {
    let reads = (0..n).map(|i| (bind(20 + u32::from(i), has.int), read(0, i)));
    let mut lines: Lines = reads.collect();
    let fields: Vec<u32> = (0..u32::from(n)).map(|i| 20 + i).collect();
    lines.push((bind(5, of), made(id, &fields)));
    let others = 1..=more;
    let args: Vec<u32> = std::iter::once(5).chain(others.clone()).collect();
    let body = iff(1, ret(0), spine(lines, tail_call(Callee::Self_, &args)));
    let mut params = vec![bind(0, of)];
    params.extend(others.map(|id| bind(id, has.int)));
    func(params, body, of)
}

/// The record has two to four fields, its type has no other constructor and nobody can tell when it ends, and
/// there are no more than six arguments then.
#[test]
fn a_record_has_to_be_small() {
    let has = has();
    assert!(has.goes(loop_of(&has, has.t, 50, 3, 1)));
    assert!(!has.goes(loop_of(&has, has.one, 51, 1, 1)));
    assert!(has.goes(loop_of(&has, has.two, 52, 2, 1)));
    assert!(!has.goes(loop_of(&has, has.five, 55, 5, 1)));
    assert!(!has.goes(loop_of(&has, has.sum, 56, 3, 1)));
    assert!(!has.goes(loop_of(&has, has.loud, 57, 3, 1)));
    assert!(!has.goes(loop_of(&has, has.int, 50, 3, 1)));
    for more in 1..=5 {
        assert_eq!(has.goes(loop_of(&has, has.t, 50, 3, more)), more <= 3);
        assert_eq!(has.goes(loop_of(&has, has.two, 52, 2, more)), more <= 4);
    }
    // Some type of a field is not known, as nothing reads it and nothing makes one of it.
    let lines = vec![
        (bind(3, has.int), read(0, 0)),
        (bind(5, has.t), update(50, 0, &[(0, 3)])),
    ];
    assert!(!has.goes(has.looped(spine(lines, round()))));
    // Another function says what it is.
    let lines = vec![
        (bind(3, has.int), read(0, 0)),
        (bind(5, has.t), update(50, 0, &[(0, 3)])),
    ];
    let f = has.looped(spine(lines, round()));
    let says = has.func(has.t, bound(bind(5, has.t), made(50, &[1, 1, 1]), ret(5)));
    assert_eq!(has.with_workers(&[("m", f), ("n", says)]), [0]);
}

/// A call hands over what is made for it: it is read whole there and nowhere else, over no call.
#[test]
fn a_record_has_to_be_made_for_the_call() {
    let has = has();
    let one = |rhs: Atom| vec![(bind(20, has.int), rhs)];
    assert!(has.goes(has.with(one(read(5, 0)), round())));
    assert!(has.goes(has.with(one(update(50, 5, &[(0, 1)])), round())));
    assert!(!has.goes(has.with(one(prim(PrimOp::MakeTuple, &[5])), round())));
    assert!(!has.goes(has.with(one(call(known(3), &[1])), round())));
    let comes = |rhs: Atom| {
        let mut lines = has.turn();
        lines[4].1 = rhs;
        has.goes(has.looped(spine(lines, round())))
    };
    assert!(comes(made(50, &[1, 1, 1])));
    assert!(comes(update(50, 0, &[(0, 1)])));
    assert!(!comes(call(known(3), &[1])));
    assert!(!comes(made(52, &[1, 1])));
    assert!(!comes(Atom::Nil));
    // The call goes on.
    let behind = vec![
        (bind(20, has.t), call(Callee::Self_, &[5, 1])),
        (bind(21, has.int), read(20, 0)),
    ];
    assert!(has.goes(has.with(behind.clone(), ret(20))));
    let mut again = behind;
    again.push((bind(22, has.int), read(5, 0)));
    assert!(!has.goes(has.with(again, ret(20))));
}

/// What comes out of a join is made for the call when one way to the join makes it, and the others make it or get it
/// from the function itself.
#[test]
fn a_record_may_come_out_of_a_join() {
    let has = has();
    let joined = |makes: &[(u32, Atom)], behind: Lines| {
        let way = |(id, rhs): &(u32, Atom)| bound(bind(*id, has.t), rhs.clone(), jump(0, &[*id]));
        let ways = iff(1, way(&makes[0]), way(&makes[1]));
        let cont = spine(behind, tail_call(Callee::Self_, &[30, 1]));
        let mut lines = has.turn();
        lines.pop();
        let body = spine(lines, join(0, vec![bind(30, has.t)], ways, cont));
        has.looped(body)
    };
    let (makes, gets) = (|| made(50, &[4, 6, 7]), || call(Callee::Self_, &[0, 1]));
    let goes = |a: Atom, b: Atom| has.goes(joined(&[(8, a), (9, b)], vec![]));
    assert!(goes(makes(), makes()));
    assert!(goes(makes(), gets()));
    assert!(goes(gets(), makes()));
    assert!(!goes(gets(), gets()));
    // It may be something that something else holds.
    for other in [
        call(known(3), &[1]),
        call(Callee::Local(local(1)), &[]),
        prim(PrimOp::Field(0), &[1]),
        Atom::Local(local(1)),
    ] {
        assert!(!goes(makes(), other.clone()));
        assert!(!goes(other, makes()));
    }
    let with = |behind| has.goes(joined(&[(8, makes()), (9, gets())], behind));
    assert!(with(vec![(bind(20, has.int), read(30, 0))]));
    assert!(!with(vec![(
        bind(20, has.int),
        prim(PrimOp::MakeTuple, &[30])
    )]));
    assert!(!with(vec![(bind(20, has.t), gets())]));
    // What the call gives is also kept.
    let kept = vec![
        (bind(9, has.t), gets()),
        (bind(21, has.int), prim(PrimOp::MakeTuple, &[9])),
    ];
    let ways = |kept: Lines| {
        let made = bound(bind(8, has.t), makes(), jump(0, &[8]));
        let ways = iff(1, made, spine(kept, jump(0, &[9])));
        let cont = tail_call(Callee::Self_, &[30, 1]);
        let mut lines = has.turn();
        lines.pop();
        has.goes(has.looped(spine(lines, join(0, vec![bind(30, has.t)], ways, cont))))
    };
    assert!(ways(kept[..1].to_vec()));
    assert!(!ways(kept));
    // It goes through two of them, and into the other from each side of the one.
    let through = |gets: Atom| {
        let inner = join(
            1,
            vec![bind(31, has.t)],
            bound(bind(8, has.t), makes(), jump(1, &[8])),
            jump(0, &[31]),
        );
        let first = bound(bind(9, has.t), gets, jump(0, &[9]));
        let cont = tail_call(Callee::Self_, &[30, 1]);
        let mut lines = has.turn();
        lines.pop();
        let ways = iff(1, first, inner);
        has.goes(has.looped(spine(lines, join(0, vec![bind(30, has.t)], ways, cont))))
    };
    assert!(through(makes()));
    assert!(through(gets()));
    assert!(!through(call(known(3), &[1])));
    // An update for a join is made out of its parts too.
    let f = joined(&[(8, update(50, 0, &[(0, 1)])), (9, makes())], vec![]);
    let (plan, all) = has.plan(&[("m", f)]);
    let (_, body) = &all[0];
    let own = plan.calls(FuncIdx(0), body).unwrap();
    let text = lines_of(&own.unwrap());
    assert!(text.contains("let %8:1 = ctor 50.0(%1,"), "{text}");
}

fn lines_of(f: &Lowered) -> String {
    lines(f).join("\n")
}

/// The fields are behind what else there is, whichever argument the record was. So that is in no higher register
/// than it was, and a call that keeps it keeps no more.
#[test]
fn the_fields_are_behind_the_others() {
    let has = has();
    let turn = spine(has.turn(), tail_call(Callee::Self_, &[1, 5, 1]));
    let params = vec![bind(1, has.int), bind(0, has.t), bind(2, has.int)];
    let f = func(params, iff(1, ret(0), turn), has.t);
    let (plan, fns) = has.plan(&[("m", f)]);
    let (_, body) = &fns[0];
    let own = plan.calls(FuncIdx(0), body).unwrap();
    let last = |l: &Lowered| lines(l).last().unwrap().trim().to_string();
    assert_eq!(last(&own.unwrap()), "tail call fn#10(%1, %1, %8, %9, %10)");
    let worker = plan.worker(FuncIdx(0), body).unwrap();
    assert_eq!(lines(&worker)[0], "fn(%1:0, %2:0, %8:0, %9:0, %10:0) -> :1");
    assert_eq!(last(&worker), "tail call self(%1, %1, %11, %12, %13)");
}

/// A function stays as it is when it makes no record for a call, or is long. One that is not called in turn has to be
/// shorter.
#[test]
fn some_functions_stay_as_they_are() {
    let has = has();
    let called = |by: CoreFn, back: u32| {
        // The first goes round, or goes on as another.
        let turn = spine(has.turn(), round());
        let first = has.looped(iff(1, turn, tail_call(known(back), &[1, 1])));
        let (plan, fns) = has.plan(&[("m", first), ("m", by)]);
        assert_eq!(plan.workers().count(), 1);
        let own = plan.calls(FuncIdx(1), &fns[1].1);
        own.unwrap().is_some()
    };
    let to = |record: u32, more: usize| {
        let more = (100..).take(more);
        let more = more.map(|id| (bind(id, has.int), prim(PrimOp::IntAdd, &[1, 1])));
        has.with(more.collect(), tail_call(known(0), &[record, 1]))
    };
    assert!(called(to(5, 0), 1));
    assert!(!called(to(0, 0), 1));
    assert!(called(to(5, OUTSIDE), 1));
    assert!(!called(to(5, NODES), 1));
    assert!(called(to(5, 0), 2));
    assert!(called(to(5, OUTSIDE - 8), 2));
    assert!(!called(to(5, OUTSIDE), 2));
    assert!(!called(has.with(vec![], tail_call(known(3), &[5, 1])), 1));
    let other = vec![
        (bind(20, has.t), call(known(3), &[5, 1])),
        (bind(21, has.t), made(50, &[1, 1, 1])),
        (bind(22, has.t), call(known(0), &[20, 1])),
    ];
    assert!(!called(has.with(other, ret(22)), 1));
}

/// A long function gets none.
#[test]
fn a_function_has_to_be_short() {
    let has = has();
    let long = |n: usize| {
        let more = (100..).take(n);
        let more = more.map(|id| (bind(id, has.int), prim(PrimOp::IntAdd, &[1, 1])));
        has.with(more.collect(), round())
    };
    let mut short = 0;
    nodes::each_ref(&long(0).body, &mut |_| short += 1);
    assert!(has.goes(long(NODES - short)));
    assert!(!has.goes(long(NODES - short + 1)));
}

/// A pattern may take the record apart, and it is the only one there is.
#[test]
fn a_case_for_the_record_is_the_only_one() {
    let has = has();
    let of = |named: bool| {
        let case = spine(has.turn(), round());
        let ty = TypeId(50);
        let (arms, default) = match named {
            true => (vec![(vec![0], case)], None),
            false => (vec![], Some(case)),
        };
        let cases = Cases::Variant { ty, arms };
        has.looped(switch_on(0, cases, default))
    };
    for named in [true, false] {
        let (plan, fns) = has.plan(&[("m", of(named))]);
        let worker = plan.worker(FuncIdx(0), &fns[0].1).unwrap();
        let text = lines(&worker);
        assert_eq!(text[5], "    let %4:0 = IntAdd(%8, %1)", "{text:#?}");
    }
}

/// A field may be read more than once.
#[test]
fn the_parts_of_a_record_are_named_where_they_are_read() {
    let has = has();
    let turn = field(
        bind(3, has.int),
        0,
        2,
        bound(
            bind(5, has.t),
            made(50, &[3, 3, 1]),
            tail_call(Callee::Self_, &[5, 1]),
        ),
    );
    let (plan, fns) = has.plan(&[("m", has.looped(turn))]);
    let worker = plan.worker(FuncIdx(0), &fns[0].1).unwrap();
    let text = lines_of(&worker);
    assert!(text.contains("ctor 50.0(%8, %8, %1)"), "{text}");
    assert!(!text.contains("%0"), "{text}");
}

impl Has {
    /// A loop that calls itself with %5, whose result is a `ty`, and adds `held` to that.
    fn deep(&self, ty: RTy, held: u32) -> CoreFn {
        let behind = vec![
            (bind(20, ty), call(Callee::Self_, &[5, 1])),
            (bind(21, self.int), prim(PrimOp::IntAdd, &[20, held])),
        ];
        self.with(behind, ret(21))
    }

    /// Whether `by`, which calls the loop `f`, hands it the fields, when the loop calls the function `back`.
    fn hands(&self, by: CoreFn, back: u32) -> bool {
        let turn = spine(self.turn(), round());
        let first = self.looped(iff(1, turn, tail_call(known(back), &[1, 1])));
        let (plan, fns) = self.plan(&[("m", first), ("m", by)]);
        assert_eq!(plan.workers().count(), 1);
        plan.calls(FuncIdx(1), &fns[1].1).unwrap().is_some()
    }
}

/// A call that may come back holds the parameters of its function and nothing else, because the fields would push that
/// up.
#[test]
fn a_call_that_comes_back_holds_only_parameters() {
    let has = has();
    assert!(has.goes(has.deep(has.int, 1)));
    assert!(!has.goes(has.deep(has.int, 4)));
    // What is read behind the join that the call is in is held too. And where that returns, the frame may hold an Int
    // for another way to it.
    let joined = |held: u32, end: CoreExpr| {
        let calls = bound(
            bind(20, has.int),
            call(Callee::Self_, &[5, 1]),
            jump(0, &[20]),
        );
        let cont = bound(bind(21, has.int), prim(PrimOp::IntAdd, &[30, held]), end);
        let end = join(0, vec![bind(30, has.int)], calls, cont);
        has.goes(has.looped(spine(has.turn(), end)))
    };
    let ends = || tail_call(known(3), &[21]);
    assert!(joined(1, ends()));
    assert!(!joined(4, ends()));
    assert!(!joined(1, ret(21)));
    assert!(!joined(1, iff(1, ends(), ret(21))));
    // So is what is read behind the joins around that one, and a call behind a join is not in it.
    let around = |held: u32, inner: bool| {
        let calls = |end: CoreExpr| bound(bind(20, has.int), call(Callee::Self_, &[5, 1]), end);
        let middle = match inner {
            true => join(
                1,
                vec![bind(31, has.int)],
                calls(jump(1, &[20])),
                jump(0, &[31]),
            ),
            false => jump(0, &[1]),
        };
        let added = prim(PrimOp::IntAdd, &[30, held]);
        let cont = match inner {
            true => bound(bind(21, has.int), added, ends()),
            false => calls(ret(held)),
        };
        let end = join(0, vec![bind(30, has.int)], middle, cont);
        has.goes(has.looped(spine(has.turn(), end)))
    };
    assert!(around(1, true));
    assert!(!around(4, true));
    assert!(around(1, false));
    assert!(!around(4, false));
    // Another function does not come back, and a value may.
    let calls = |callee: Callee| {
        let mut lines = has.turn();
        lines.insert(4, (bind(20, has.int), call(callee, &[1])));
        lines
    };
    let goes = |callee: Callee| has.goes(has.looped(spine(calls(callee), round())));
    assert!(goes(known(3)));
    assert!(!goes(Callee::Self_));
    assert!(!goes(known(0)));
    assert!(!goes(Callee::Local(local(1))));
    // It may call a closure of one that comes back.
    let makes = |callee: Callee| {
        let closure = Atom::Closure {
            func_idx: FuncIdx(1),
            captures: vec![],
        };
        let mut lines = calls(known(3));
        lines.insert(0, (bind(40, has.int), closure));
        let first = has.looped(spine(lines, round()));
        let lambda = has.func(has.t, tail_call(callee, &[0, 1]));
        has.with_workers(&[("m", first), ("m", lambda)])
    };
    assert_eq!(makes(known(4)), [0]);
    assert_eq!(makes(known(0)), [0; 0]);
    // So it is in a function that is in the recursion with it, and one that is not may hold what it likes.
    let by = |held: u32| {
        let behind = vec![
            (bind(20, has.int), call(known(0), &[5, 1])),
            (bind(21, has.int), prim(PrimOp::IntAdd, &[20, held])),
        ];
        has.with(behind, ret(21))
    };
    assert!(has.hands(by(1), 1));
    assert!(!has.hands(by(4), 1));
    assert!(has.hands(by(4), 2));
}

/// Where a recursion hands its record from call to call, an update of it is made in place.
#[test]
fn a_record_that_comes_back_has_to_be_made_anew() {
    let has = has();
    let reads = || {
        vec![
            (bind(3, has.int), read(0, 0)),
            (bind(6, has.int), read(0, 1)),
            (bind(7, has.int), read(0, 2)),
        ]
    };
    let deep = |ty: RTy, made: Atom| {
        let mut lines = reads();
        lines.push((bind(5, has.t), made));
        lines.push((bind(20, ty), call(Callee::Self_, &[5, 1])));
        has.goes(has.looped(spine(lines, ret(1))))
    };
    let updated = || update(50, 0, &[(0, 1)]);
    for (ty, goes) in [(has.int, true), (has.t, false), (has.pair, false)] {
        assert!(deep(ty, made(50, &[3, 6, 7])));
        assert_eq!(deep(ty, updated()), goes);
    }
    // The call that it comes back from may be another.
    let turns = |ty: RTy, made: Atom| {
        let mut lines = reads();
        lines.push((bind(5, has.t), made));
        let goes_on = bound(bind(20, ty), call(Callee::Self_, &[0, 1]), ret(1));
        has.looped(iff(1, spine(lines, round()), goes_on))
    };
    assert!(has.goes(turns(has.int, updated())));
    assert!(!has.goes(turns(has.t, updated())));
    assert!(has.goes(turns(has.t, made(50, &[3, 6, 7]))));
    // All that comes out of a join has to be.
    let joined = |ways: [Atom; 2]| {
        let way = |(id, rhs): (u32, Atom)| bound(bind(id, has.t), rhs, jump(0, &[id]));
        let [a, b] = ways;
        let ways = iff(1, way((8, a)), way((9, b)));
        let turn = join(0, vec![bind(5, has.t)], ways, round());
        let goes_on = bound(bind(20, has.t), call(Callee::Self_, &[0, 1]), ret(1));
        has.goes(has.looped(iff(1, spine(reads(), turn), goes_on)))
    };
    let makes = || made(50, &[3, 6, 7]);
    assert!(joined([makes(), makes()]));
    assert!(!joined([makes(), updated()]));
    assert!(!joined([updated(), makes()]));
    // In another recursion it is as it is.
    let other = vec![(bind(20, has.t), call(known(3), &[1]))];
    let mut lines = reads();
    lines.push((bind(5, has.t), updated()));
    let goes_on = spine(other, ret(1));
    assert!(has.goes(has.looped(iff(1, spine(lines, round()), goes_on))));
}

/// A worker has no record to update, so it makes one anew. It hands that to the other workers of its recursion too.
#[test]
fn a_worker_makes_what_its_function_updates() {
    let has = has();
    let first = |of: u32, module: &'static str, back: u32| {
        let updates = vec![
            (bind(25, has.t), update(50, 0, &[(0, 1)])),
            (bind(26, has.t), update(50, 25, &[(1, 1)])),
            (bind(20, has.t), call(known(of), &[26, 1])),
        ];
        let turn = spine(has.turn(), round());
        let f = has.looped(iff(1, turn, spine(updates, ret(20))));
        let other = has.with(vec![], tail_call(Callee::Self_, &[5, 1]));
        let other = CoreFn {
            body: iff(
                1,
                other.body,
                bound(
                    bind(30, has.t),
                    call(known(back), &[1, 1]),
                    tail_call(known(3), &[30]),
                ),
            ),
            ..other
        };
        let (plan, fns) = has.plan(&[("m", f), (module, other)]);
        let (_, body) = &fns[0];
        let own = plan.calls(FuncIdx(0), body).unwrap();
        let worker = plan.worker(FuncIdx(0), body).unwrap();
        (lines_of(&own.unwrap()), lines_of(&worker))
    };
    let (own, worker) = first(0, "m", 0);
    assert!(own.contains("= call fn#0(%26, %1)"), "{own}");
    assert!(worker.contains("= call self(%1, %"), "{worker}");
    let (own, worker) = first(1, "m", 0);
    assert!(own.contains("= call fn#1(%26, %1)"), "{own}");
    assert!(worker.contains("= call fn#11(%1, %"), "{worker}");
    // That is another recursion, or in another module.
    for (module, back) in [("n", 0), ("m", 1)] {
        let (_, worker) = first(1, module, back);
        assert!(worker.contains("= call fn#1(%26, %1)"), "{worker}");
    }
}

/// Of two records the first that a call makes is handed over, and a call that makes the other stays as it is.
#[test]
fn one_record_is_handed_over() {
    let has = has();
    let reads =
        |of: u32, to: u32| (0..2u16).map(move |i| (bind(to + u32::from(i), has.int), read(of, i)));
    let turn = |args: &'static [u32]| {
        let mut lines: Lines = reads(0, 10).chain(reads(2, 12)).collect();
        lines.push((bind(5, has.two), made(52, &[11, 10])));
        lines.push((bind(6, has.two), made(52, &[13, 12])));
        let params = vec![bind(0, has.two), bind(1, has.int), bind(2, has.two)];
        let body = iff(1, ret(1), spine(lines, tail_call(known(0), args)));
        func(params, body, has.int)
    };
    let of = |first: &'static [u32], by: &'static [u32]| {
        let (plan, fns) = has.plan(&[("m", turn(first)), ("m", turn(by))]);
        let worker = plan.worker(FuncIdx(0), &fns[0].1).unwrap();
        let params = worker
            .core
            .params
            .iter()
            .map(|p| p.id.0)
            .collect::<Vec<_>>();
        let by = plan.calls(FuncIdx(1), &fns[1].1).unwrap();
        (params, by.is_some())
    };
    let (first, other) = (vec![1, 2, 14, 15], vec![0, 1, 14, 15]);
    assert_eq!(of(&[5, 1, 6], &[5, 1, 6]), (first.clone(), true));
    assert_eq!(of(&[5, 1, 2], &[5, 1, 2]), (first.clone(), true));
    assert_eq!(of(&[5, 1, 2], &[0, 1, 6]), (first, false));
    assert_eq!(of(&[0, 1, 6], &[0, 1, 6]), (other.clone(), true));
    assert_eq!(of(&[0, 1, 6], &[5, 1, 2]), (other, false));
}

/// Whether a function comes back to itself is found out for all of them at once. If it were not, this would take
/// minutes.
#[test]
fn a_long_chain_of_loops_is_gone_over_once() {
    let has = has();
    let n = 30_000;
    let turn = |next: u32| {
        let ends = vec![(bind(8, has.t), made(50, &[1, 1, 1]))];
        let ends = spine(ends, tail_call(known(next), &[8, 1]));
        ("m", has.looped(iff(1, spine(has.turn(), round()), ends)))
    };
    let fns: Vec<(&str, CoreFn)> = (1..=n).map(turn).collect();
    assert_eq!(has.with_workers(&fns).len(), fns.len());
}
