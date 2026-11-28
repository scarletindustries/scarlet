use super::*;
use crate::testkit::vref;
use crate::typed_ir::{Gives, TypedPat};
use crate::{ProbeOp, VariantRef};
use scarlet_ir::TypeId;
use scarlet_ir::rty::{PrimIds, Repr, ResolvedPool};

/// A type whose values may be cells.
const ANY: RTy = RTy(0);
const STRING: RTy = RTy(1);
const INT: RTy = RTy(2);
const FLOAT: RTy = RTy(3);
/// A type whose constructors have no fields.
const COLOUR: RTy = RTy(4);
/// A type variable.
const UNKNOWN: RTy = RTy(5);
const OPTION: TypeId = TypeId(1);

fn ctors() -> PreludeCtors {
    PreludeCtors {
        some: vref(OPTION.0, 0),
        none: vref(OPTION.0, 1),
        ok: vref(2, 0),
        err: vref(2, 1),
        true_: vref(3, 0),
        false_: vref(3, 1),
        nil: vref(4, 0),
    }
}

/// The types above.
fn pool() -> ResolvedPool {
    let mut pool = ResolvedPool::new(PrimIds::default());
    let PrimIds {
        int, float, string, ..
    } = pool.prims();
    let con = [
        (TypeId(90), Repr::Counted),
        (string, Repr::Counted),
        (int, Repr::Counted),
        (float, Repr::Word),
        (TypeId(91), Repr::Word),
    ];
    let mut made = con
        .map(|(id, repr)| pool.mk_con(id, repr, &[]).expect("room"))
        .to_vec();
    made.push(pool.mk_bound(0).expect("room"));
    assert_eq!(made, [ANY, STRING, INT, FLOAT, COLOUR, UNKNOWN]);
    pool
}

/// A function of one parameter, `BindingId(0)`, that is `body`.
fn lowered(body: TypedExpr) -> Result<String, InternalLinkError> {
    match lowered_fn(&function(body)) {
        Ok(lowered) => Ok(lowered.core.body.to_string()),
        Err(LinkError::Internal(why)) => Err(why),
        Err(why) => panic!("{why}"),
    }
}

fn function(body: TypedExpr) -> TypedFn {
    TypedFn {
        params: vec![named(0)],
        ret: ANY,
        body,
        binds: 10,
    }
}

fn lowered_fn(f: &TypedFn) -> R<Lowered> {
    let shapes = Shapes::new([(OPTION, vec![1, 0]), (TypeId(2), vec![1, 1])]);
    let around = Around {
        pool: &pool(),
        temps: TempTys {
            int: ANY,
            bool: ANY,
            string: STRING,
            binary: ANY,
            int_pair: ANY,
        },
        ctors: ctors(),
        shapes: &shapes,
        consts: &[],
        allowance: Allowance::USUAL,
    };
    lower_fn(around, f)
}

fn named(id: usize) -> TypedBind {
    TypedBind {
        id: BindingId(id),
        named: true,
        ty: ANY,
        global: None,
    }
}

fn var(id: usize) -> TypedExpr {
    TypedExpr::Var {
        ty: ANY,
        place: ValueRef::Local(BindingId(id)),
    }
}

fn probe(args: Vec<TypedExpr>, gives: Gives) -> TypedExpr {
    TypedExpr::Probe {
        ty: ANY,
        op: ProbeOp::ArraySet,
        args,
        found: ANY,
        gives,
    }
}

fn given(gives: Gives) -> TypedExpr {
    probe(vec![var(0), var(0), var(0)], gives)
}

const ALL: [Gives; 3] = [Gives::Option, Gives::Result { nil: ANY }, Gives::OrFirst];

fn block(bind: TypedBind, init: TypedExpr, body: TypedExpr) -> TypedExpr {
    TypedExpr::Let {
        ty: ANY,
        bind,
        init: Box::new(init),
        body: Box::new(body),
    }
}

fn seq(effect: TypedExpr, body: TypedExpr) -> TypedExpr {
    TypedExpr::Seq {
        ty: ANY,
        effect: Box::new(effect),
        body: Box::new(body),
    }
}

fn match_on(scrut: TypedExpr, arms: Vec<(TypedPat, Option<TypedExpr>, TypedExpr)>) -> TypedExpr {
    let arm = |(pat, guard, body)| TypedArm { pat, guard, body };
    TypedExpr::Match {
        ty: ANY,
        scrut: Box::new(scrut),
        arms: arms.into_iter().map(arm).collect(),
    }
}

fn wild() -> TypedPat {
    TypedPat::Wild { ty: ANY }
}

fn ctor(variant: VariantRef, fields: Vec<TypedPat>) -> TypedPat {
    TypedPat::Ctor {
        ty: ANY,
        variant,
        fields,
    }
}

/// A probe that gives back its first operand where there is nothing, and has none.
#[test]
fn a_probe_of_nothing_cannot_give_it_back() {
    let why = InternalLinkError::ProbeOperands(ProbeOp::ArraySet);
    assert_eq!(lowered(probe(Vec::new(), Gives::OrFirst)), Err(why.clone()));
    assert!(why.to_string().ends_with("ArraySet of nothing"), "{why}");
}

/// A pattern may ask for the one field of what a probe has come out as, and for no
/// other part of it.
#[test]
fn a_part_that_a_probes_value_has_not_is_refused() {
    let Ok(()) = lowered(match_on(
        given(Gives::Option),
        vec![
            (
                ctor(ctors().some, vec![TypedPat::Bind(named(1))]),
                None,
                var(1),
            ),
            (wild(), None, var(0)),
        ],
    ))
    .map(drop) else {
        panic!("its field is there");
    };
    let odd = [
        ctor(ctors().some, vec![wild(), TypedPat::Bind(named(1))]),
        ctor(ctors().none, vec![TypedPat::Bind(named(1))]),
    ];
    for pat in odd {
        let shown = format!("{pat:?}");
        let arms = vec![(pat, None, var(1)), (wild(), None, var(0))];
        let got = lowered(match_on(given(Gives::Option), arms));
        assert!(
            matches!(got, Err(InternalLinkError::NoPlace(_))),
            "{shown}: {got:?}"
        );
    }
}

/// A value that nothing reads is not made, and is bound to nothing: not where a match
/// reads no part of it, nor behind a name that nothing reads. What is asked is asked.
#[test]
fn a_probes_value_that_nothing_reads_is_not_made() {
    let only_asked = |what: &str, e: TypedExpr| {
        let core = lowered(e).expect("it is lowered");
        assert_eq!(core.matches("probe ArraySet").count(), 1, "{what}: {core}");
        assert_eq!(core.matches("jump j0()").count(), 2, "{what}: {core}");
        for part in ["ctor", "nil", "switch"] {
            assert!(!core.contains(part), "{what}: {core}");
        }
    };
    for gives in ALL {
        let on = || given(gives);
        only_asked("a statement", seq(on(), var(0)));
        only_asked("a name", block(named(1), on(), var(0)));
        let name = TypedBind {
            named: false,
            ..named(1)
        };
        only_asked("a temporary", block(name, on(), var(0)));
        // A block that ends in it, in front of something else.
        let inner = block(named(2), var(0), on());
        only_asked("a block", seq(inner, var(0)));
        // The same, where it is not on the outermost spine.
        let nested = |e: TypedExpr| TypedExpr::Tuple {
            ty: ANY,
            elems: vec![e],
        };
        only_asked("a nested name", nested(block(named(1), on(), var(0))));
        only_asked("a nested statement", nested(seq(on(), var(0))));
    }
    for gives in [Gives::Option, Gives::Result { nil: ANY }] {
        let on = || given(gives);
        let [hit, miss] = match gives {
            Gives::Option => [ctors().some, ctors().none],
            Gives::Result { .. } | Gives::OrFirst => [ctors().ok, ctors().err],
        };
        only_asked("a wildcard", match_on(on(), vec![(wild(), None, var(0))]));
        let name = TypedPat::Bind(named(1));
        only_asked("a name in it", match_on(on(), vec![(name, None, var(0))]));
        let of = |v: VariantRef| ctor(v, vec![wild(); usize::from(v != ctors().none)]);
        let both = TypedPat::Or {
            ty: ANY,
            alts: vec![of(hit), of(miss)],
        };
        only_asked("both", match_on(on(), vec![(both, None, var(0))]));
        let guarded = vec![(wild(), Some(var(0)), var(0)), (wild(), None, var(0))];
        only_asked("a guard", match_on(on(), guarded));
    }
}

/// A value that something reads is made, however it is named: one that a module holds
/// is read by others.
#[test]
fn a_probes_value_that_something_may_read_is_made() {
    for (gives, ctors) in ALL.into_iter().zip([2, 2, 0]) {
        let on = || given(gives);
        let global = TypedBind {
            global: Some(crate::GlobalSlot(0)),
            ..named(1)
        };
        let kept = [
            block(global, on(), var(0)),
            block(named(1), on(), var(1)),
            match_on(on(), vec![(TypedPat::Bind(named(1)), None, var(1))]),
            match_on(
                on(),
                vec![
                    (wild(), Some(var(0)), var(0)),
                    (TypedPat::Bind(named(1)), None, var(1)),
                ],
            ),
        ];
        for e in kept {
            let core = lowered(e).expect("it is lowered");
            assert_eq!(core.matches("ctor").count(), ctors, "{core}");
            assert!(core.contains("join j0(%"), "{core}");
        }
    }
}

/// A value read from global `slot`. Reads are in the order they run in.
fn global(slot: i32, ty: RTy) -> TypedExpr {
    TypedExpr::Var {
        ty,
        place: ValueRef::Global(crate::GlobalSlot(slot)),
    }
}

fn plus(op: PrimOp, ty: RTy, lhs: TypedExpr, rhs: TypedExpr) -> TypedExpr {
    TypedExpr::Binary {
        ty,
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

/// `lhs + rhs` of two strings.
fn joined(lhs: TypedExpr, rhs: TypedExpr) -> TypedExpr {
    plus(PrimOp::StringConcat, STRING, lhs, rhs)
}

fn interp(parts: Vec<TypedInterpPart>) -> TypedExpr {
    TypedExpr::Interp { ty: STRING, parts }
}

fn expr(e: TypedExpr) -> TypedInterpPart {
    TypedInterpPart::Expr(e)
}

fn literal(c: u32) -> TypedInterpPart {
    TypedInterpPart::Str(ConstId(c))
}

fn built_in(intrinsic: Intrinsic, arg: TypedExpr) -> TypedExpr {
    TypedExpr::Call {
        ty: STRING,
        callee: TypedCallee::Builtin { intrinsic },
        args: vec![arg],
    }
}

/// The lines of `e`, lowered, without its locals' types.
fn lines(e: TypedExpr) -> Vec<String> {
    untyped(&lowered(e).expect("it is lowered"))
}

fn untyped(core: &str) -> Vec<String> {
    let lines = core.lines().map(|line| {
        let (bind, rhs) = line.trim().split_once(" = ").unwrap_or((line.trim(), ""));
        let bind = bind.split(':').next().unwrap_or(bind);
        format!("{bind} = {rhs}")
            .trim_end_matches(" = ")
            .to_string()
    });
    lines.collect()
}

/// `a + b + c`, however it is bracketed, and an interpolation of it or in it, are one join
/// of the parts in the order they were written in.
#[test]
fn a_chain_is_one_join() {
    let s = |slot| global(slot, STRING);
    let four = [
        joined(joined(joined(s(0), s(1)), s(2)), s(3)),
        joined(s(0), joined(s(1), joined(s(2), s(3)))),
        joined(joined(s(0), s(1)), joined(s(2), s(3))),
        interp(vec![expr(joined(s(0), s(1))), expr(s(2)), expr(s(3))]),
        interp(vec![
            expr(s(0)),
            expr(interp(vec![expr(s(1)), expr(s(2))])),
            expr(s(3)),
        ]),
        joined(
            interp(vec![expr(s(0)), expr(s(1))]),
            interp(vec![expr(joined(s(2), s(3)))]),
        ),
    ];
    for e in four {
        let want = [
            "let %1 = global0",
            "let %2 = global1",
            "let %3 = global2",
            "let %4 = global3",
            "let %5 = StringConcatMany(%1, %2, %3, %4)",
            "ret %5",
        ];
        assert_eq!(lines(e), want);
    }
    // Two strings are one `+`, and one is itself.
    let two = [joined(s(0), s(1)), interp(vec![expr(s(0)), expr(s(1))])];
    for e in two {
        assert_eq!(lines(e)[2..], ["let %3 = StringConcat(%1, %2)", "ret %3"]);
    }
    let one = interp(vec![expr(interp(vec![expr(s(0))]))]);
    assert_eq!(lines(one), ["let %1 = global0", "ret %1"]);
    let with_literals = interp(vec![literal(0), expr(joined(s(0), s(1))), literal(1)]);
    let want = [
        "let %1 = c0",
        "let %2 = global0",
        "let %3 = global1",
        "let %4 = c1",
        "let %5 = StringConcatMany(%1, %2, %3, %4)",
        "ret %5",
    ];
    assert_eq!(lines(with_literals), want);
}

/// A part that gets no drop is shown by the join, and so is the number that a built-in
/// would make a string of. One that gets a drop is made a string of where it was, and so is
/// one of a type that is not known.
#[test]
fn a_part_with_no_drop_is_shown_by_its_join() {
    let parts = [INT, FLOAT, COLOUR, STRING, ANY, UNKNOWN];
    let parts: Vec<_> = (0..)
        .zip(parts)
        .map(|(i, ty)| expr(global(i, ty)))
        .collect();
    let want = [
        "let %1 = global0",
        "let %2 = global1",
        "let %3 = global2",
        "let %4 = global3",
        "let %5 = global4",
        "let %6 = ToString(%5)",
        "let %7 = global5",
        "let %8 = ToString(%7)",
        "let %9 = StringConcatMany(%1, %2, %3, %4, %6, %8)",
        "ret %9",
    ];
    assert_eq!(lines(interp(parts)), want);
    let numbers = joined(
        built_in(Intrinsic::IntToString, global(0, INT)),
        joined(
            built_in(Intrinsic::FloatToString, global(1, FLOAT)),
            built_in(Intrinsic::StringTrim, global(2, STRING)),
        ),
    );
    let want = [
        "let %1 = global0",
        "let %2 = global1",
        "let %3 = global2",
        "let %4 = StringTrim(%3)",
        "let %5 = StringConcatMany(%1, %2, %4)",
        "ret %5",
    ];
    assert_eq!(lines(numbers), want);
    // One alone is a string of its own.
    for ty in [INT, FLOAT, COLOUR, ANY, UNKNOWN] {
        let core = lines(interp(vec![expr(global(0, ty))]));
        assert_eq!(
            core,
            ["let %1 = global0", "let %2 = ToString(%1)", "ret %2"]
        );
    }
    let one = interp(vec![expr(built_in(Intrinsic::IntToString, global(0, INT)))]);
    assert_eq!(lines(one)[1..], ["let %2 = ToString(%1)", "ret %2"]);
}

/// Only a `+` of two strings is a join. One whose type is not known may be a sum, so what
/// is around it joins what it gives, and what is in it stays in it.
#[test]
fn a_plus_of_an_unknown_type_is_no_join() {
    let u = |slot| global(slot, UNKNOWN);
    let sum = |l, r| plus(PrimOp::Add, UNKNOWN, l, r);
    let want = [
        "let %1 = global0",
        "let %2 = global1",
        "let %3 = Add(%1, %2)",
        "let %4 = global2",
        "let %5 = Add(%3, %4)",
        "ret %5",
    ];
    assert_eq!(lines(sum(sum(u(0), u(1)), u(2))), want);
    let shown = interp(vec![literal(0), expr(sum(u(0), u(1))), literal(1)]);
    let want = [
        "let %1 = c0",
        "let %2 = global0",
        "let %3 = global1",
        "let %4 = Add(%2, %3)",
        "let %5 = ToString(%4)",
        "let %6 = c1",
        "let %7 = StringConcatMany(%1, %5, %6)",
        "ret %7",
    ];
    assert_eq!(lines(shown), want);
    let int = |slot| global(slot, INT);
    let ints = interp(vec![
        literal(0),
        expr(plus(PrimOp::IntAdd, INT, int(0), int(1))),
    ]);
    let want = [
        "let %1 = c0",
        "let %2 = global0",
        "let %3 = global1",
        "let %4 = IntAdd(%2, %3)",
        "let %5 = StringConcatMany(%1, %4)",
        "ret %5",
    ];
    assert_eq!(lines(ints), want);
}

/// A join that has a name is made there, and is one part of what reads it.
#[test]
fn a_join_with_a_name_is_made() {
    let s = |slot| global(slot, STRING);
    let string = |id| TypedBind {
        ty: STRING,
        ..named(id)
    };
    let name = |id| TypedExpr::Var {
        ty: STRING,
        place: ValueRef::Local(BindingId(id)),
    };
    let once = block(string(1), joined(s(0), s(1)), joined(name(1), s(2)));
    let want = [
        "let %1 = global0",
        "let %2 = global1",
        "let %3 = StringConcat(%1, %2)",
        "let %4 = global2",
        "let %5 = StringConcat(%3, %4)",
        "ret %5",
    ];
    assert_eq!(lines(once), want);
    let twice = block(
        string(1),
        joined(s(0), s(1)),
        joined(name(1), joined(s(2), name(1))),
    );
    let want = [
        "let %1 = global0",
        "let %2 = global1",
        "let %3 = StringConcat(%1, %2)",
        "let %4 = global2",
        "let %5 = StringConcatMany(%3, %4, %3)",
        "ret %5",
    ];
    assert_eq!(lines(twice), want);
    // A block in a part does what it does where it is written.
    let part = block(string(1), s(1), seq(global(2, INT), joined(name(1), s(3))));
    let want = [
        "let %1 = global0",
        "let %2 = global1",
        "let %3 = global2",
        "let %4 = global3",
        "let %5 = StringConcatMany(%1, %2, %4)",
        "ret %5",
    ];
    assert_eq!(lines(joined(s(0), part)), want);
}

/// A chain of any length is gone along in a loop, and its parts are in order.
#[test]
fn a_long_chain_needs_no_stack() {
    let s = |slot| global(slot, STRING);
    let n = 20_000;
    let mut left = s(0);
    let mut right = s(n - 1);
    for i in 1..n {
        left = joined(left, s(i));
        right = joined(s(n - 1 - i), right);
    }
    for e in [left, right] {
        // Only the lowering has a small stack. A `Box` drops what is in it from inside.
        let large = std::thread::Builder::new().stack_size(64 << 20);
        let join = large.spawn(move || {
            let f = function(e);
            let lowered = std::thread::scope(|threads| {
                let small = std::thread::Builder::new().stack_size(512 * 1024);
                let small = small.spawn_scoped(threads, || lowered_fn(&f).ok());
                small.expect("a thread").join().expect("it ends")
            });
            let core = lowered.expect("it is lowered").core;
            let lines = untyped(&core.body.to_string());
            lines[lines.len() - 2].clone()
        });
        let join = join.expect("a thread").join().expect("it ends");
        let parts: Vec<String> = (1..=n).map(|i| format!("%{i}")).collect();
        let want = format!("let %{} = StringConcatMany({})", n + 1, parts.join(", "));
        assert_eq!(join, want);
    }
}
