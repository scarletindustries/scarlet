use super::*;
use crate::code::PIECE;
use crate::code::tests::{copied, program};
use scarlet_ir::core_ir::{LoweredFn, ProbeOp, Program, verify};

/// Some types.
fn pool() -> ResolvedPool {
    program("pub fn main() { Nil }\n").pool
}

fn function<'p>(program: &'p Program, name: &str) -> &'p LoweredFn {
    let mut all = (&program.fns).into_iter();
    all.find(|f| f.name == name).expect("the function")
}

/// The right-hand sides of `e`'s straight run that make an array or a text,
/// with how many operands each has, and where a local is dropped.
fn made(e: &CoreExpr) -> Vec<String> {
    let mut out = Vec::new();
    let mut e = e;
    loop {
        match e {
            CoreExpr::Let { rhs, body, .. } => {
                if let Atom::PrimOp { op, args } = rhs {
                    out.push(format!("{op:?} {}", args.len()));
                }
                e = body;
            }
            CoreExpr::Drop { body, .. } => {
                out.push("drop".to_string());
                e = body;
            }
            CoreExpr::SetGlobal { body, .. }
            | CoreExpr::LetParts { body, .. }
            | CoreExpr::Open { body, .. }
            | CoreExpr::Join { cont: body, .. } => e = body,
            CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::If { .. }
            | CoreExpr::Probe { .. }
            | CoreExpr::Switch { .. }
            | CoreExpr::NoArm
            | CoreExpr::Jump { .. } => {
                return out;
            }
        }
    }
}

fn pieces(src: &str, name: &str) -> Option<Vec<String>> {
    cut_up(src, name).map(|core| made(&core.body))
}

/// The function `name` with its literals in pieces, where every count balances.
fn cut_up(src: &str, name: &str) -> Option<CoreFn> {
    let mut program = program(src);
    let core = in_pieces(&function(&program, name).core, &program.pool, PIECE)?;
    program.fns = program
        .fns
        .into_iter()
        .map(|mut f| {
            if f.name == name {
                f.core = core.clone();
            }
            f
        })
        .collect();
    verify(&program).unwrap_or_else(|why| panic!("{why}\n{core}"));
    Some(core)
}

fn count(of: &[String], what: &str) -> usize {
    of.iter().filter(|s| *s == what).count()
}

fn ints(n: usize) -> String {
    (0..n).map(|i| i.to_string()).collect::<Vec<_>>().join(", ")
}

/// A literal of one piece is left as it is, and a function with no other is
/// not changed.
#[test]
fn a_short_literal_is_left_alone() {
    let src = |n| {
        format!(
            "fn f() Array(Int) {{ [{}] }}\npub fn main() {{ println(f()) }}\n",
            ints(n)
        )
    };
    assert_eq!(pieces(&src(32), "f"), None);
    let found = pieces(&src(33), "f").expect("two pieces");
    assert_eq!(found, ["MakeArray 32", "ArrayAppend 2"]);
}

/// Every element is in exactly one piece, in order, and each piece but the
/// last has as many as a leaf holds. What was made so far is given to the next.
#[test]
fn a_long_array_is_made_a_piece_at_a_time() {
    let src = format!(
        "fn f() Array(Int) {{ [{}] }}\npub fn main() {{ println(f()) }}\n",
        ints(100)
    );
    let found = pieces(&src, "f").expect("four pieces");
    let want = [
        "MakeArray 32",
        "ArrayAppend 33",
        "ArrayAppend 33",
        "ArrayAppend 5",
    ];
    assert_eq!(found, want);
    let text = cut_up(&src, "f").expect("pieces").to_string();
    assert!(!text.contains("copy"), "{text}");
}

/// The elements after a spread go on its end a piece at a time. Those before
/// one are made into an array a piece at a time, which is joined to it.
#[test]
fn the_elements_beside_a_spread_are_made_a_piece_at_a_time() {
    let src = |literal: String| {
        format!(
            "fn f(xs Array(Int)) Array(Int) {{ {literal} }}\n\
             pub fn main() {{ println(f([1])) }}\n"
        )
    };
    let after = |n| pieces(&src(format!("[..xs, {}]", ints(n))), "f");
    let before = |n| pieces(&src(format!("[{}, ..xs]", ints(n))), "f");
    assert_eq!(after(32), None);
    assert_eq!(before(32), None);
    let found = after(33).expect("two pieces");
    assert_eq!(found, ["ArrayAppend 33", "ArrayAppend 2"]);
    let found = before(33).expect("two pieces");
    assert_eq!(found, ["MakeArray 32", "ArrayAppend 2", "ArrayConcat 2"]);
    let found = after(96).expect("three pieces");
    let next = "ArrayAppend 33";
    assert_eq!(found, [next, next, next]);
    let found = before(96).expect("three pieces");
    assert_eq!(found, ["MakeArray 32", next, next, "ArrayConcat 2"]);
}

/// Each element of an array of tuples is given to its piece, so that its register is free for
/// the next. One that is read again is copied there and ends where it did.
#[test]
fn what_a_piece_holds_is_given_up_with_it() {
    let pairs: Vec<String> = (0..64).map(|i| format!(r#"({i}, "x")"#)).collect();
    let src = format!(
        "fn f(n Int) Array((Int, String)) {{\n\
         \txs = [{}]\n\
         \tprintln(n)\n\
         \txs\n\
         }}\n\
         pub fn main() {{ println(f(1)) }}\n",
        pairs.join(", ")
    );
    let text = |src: &str| cut_up(src, "f").expect("pieces").to_string();
    let found = pieces(&src, "f").expect("two pieces");
    assert_eq!(count(&found, "MakeTuple 2"), 64);
    assert_eq!(count(&found, "drop"), 0, "{found:?}");
    assert!(!text(&src).contains("copy"), "{}", text(&src));
    // The first piece is made before the next tuple.
    let first = found.iter().position(|s| s == "MakeArray 32");
    assert_eq!(first, Some(32));

    // One that is read again is copied to its piece.
    let again = src
        .replace("println(n)", "println(t)")
        .replace("xs = [", "t = (n, \"y\")\n\txs = [t, ");
    let got = text(&again);
    assert_eq!(got.matches("copy").count(), 1, "{got}");
    assert!(got.contains("MakeArray(copy"), "{got}");

    // Here one is in every piece, and ends in the last.
    let parts = "${n} ".repeat(70);
    let src = format!("fn f(n Int) String {{ \"{parts}\" }}\npub fn main() {{ println(f(1)) }}\n",);
    let found = pieces(&src, "f").expect("some pieces");
    let joins = found.iter().filter(|s| s.starts_with("StringConcatMany"));
    assert!(joins.count() > 3, "{found:?}");
    let got = text(&src);
    assert_eq!(got.matches("give %0").count(), 1, "{got}");
}

/// Every local a function's straight run reads or drops has its value by then.
#[test]
fn a_piece_goes_after_its_last_element() {
    let pairs: Vec<String> = (0..100).map(|i| format!(r#"(n, "{i}")"#)).collect();
    let src = format!(
        "fn f(n Int) Array((Int, String)) {{\n\
         \txs = [{}]\n\
         \tprintln(n)\n\
         \txs\n\
         }}\n\
         pub fn main() {{ println(f(1)) }}\n",
        pairs.join(", ")
    );
    assert!(in_order(&src) > 200);
    // The elements here have their values from the start, and what they go
    // beside does not.
    for literal in ["[..array::reverse(xs), {}]", "[{}, ..array::reverse(xs)]"] {
        let src = format!(
            "import scarlet/array\n\
             fn f(xs Array(Int), n Int) Array(Int) {{ {} }}\n\
             pub fn main() {{ println(f([1], 2)) }}\n",
            literal.replace("{}", &["n"; 70].join(", "))
        );
        assert!(in_order(&src) > 3);
    }
}

/// Check that every local `f`'s straight run reads or drops has its value by
/// then, once its literals are in pieces. Gives how many locals it binds.
fn in_order(src: &str) -> usize {
    let program = program(src);
    let core = in_pieces(&function(&program, "f").core, &program.pool, PIECE).expect("some pieces");
    let mut bound: std::collections::BTreeSet<u32> = core.params.iter().map(|p| p.id.0).collect();
    let mut e = &core.body;
    let mut lets = 0;
    loop {
        match e {
            CoreExpr::Let { bind, rhs, body } => {
                rhs.for_each_operand(|l| assert!(bound.contains(&l.0), "{l} in {bind} = {rhs}"));
                assert!(bound.insert(bind.id.0), "{bind} is bound once");
                lets += 1;
                e = body;
            }
            CoreExpr::Drop { locals, body, .. } => {
                let there = locals.iter().all(|l| bound.contains(&l.0));
                assert!(there, "{locals:?} dropped");
                e = body;
            }
            CoreExpr::LetParts {
                binds, args, body, ..
            } => {
                assert!(args.iter().all(|x| bound.contains(&x.local.0)));
                binds
                    .iter()
                    .for_each(|b| assert!(bound.insert(b.id.0), "{b} is bound once"));
                e = body;
            }
            CoreExpr::Ret(_) | CoreExpr::RetParts(_) | CoreExpr::TailCall { .. } => break,
            CoreExpr::SetGlobal { .. }
            | CoreExpr::Join { .. }
            | CoreExpr::If { .. }
            | CoreExpr::Probe { .. }
            | CoreExpr::Switch { .. }
            | CoreExpr::Open { .. }
            | CoreExpr::NoArm
            | CoreExpr::Jump { .. } => panic!("a straight run: {e}"),
        }
    }
    lets
}

/// A literal inside a branch, and one inside another, are made in pieces where
/// they are.
#[test]
fn a_literal_is_cut_wherever_it_is() {
    let src = format!(
        "fn f(c Bool) Array(Array(Int)) {{\n\
         \txs = if c {{ [{a}] }} else {{ [1] }}\n\
         \tmatch xs {{\n\
         \t\t[] -> [[{a}], xs]\n\
         \t\t[_, ..] -> [xs]\n\
         \t}}\n\
         }}\n\
         pub fn main() {{ println(f(True)) }}\n",
        a = ints(40)
    );
    let program = program(&src);
    let core = in_pieces(&function(&program, "f").core, &program.pool, PIECE).expect("some pieces");
    let text = core.to_string();
    assert_eq!(text.matches("ArrayAppend(").count(), 2, "{text}");
    let mut names = Locals::default();
    names.walk(&core.body);
    assert!(names.highest > 80);
}

/// A literal in either arm of a probe is made in pieces there. What the probe reads and
/// what it finds have their numbers and are counted.
#[test]
fn a_literal_in_the_arms_of_a_probe_is_cut() {
    let ty = RTy(0);
    let local = LocalId;
    let literal = |first: u32| CoreExpr::Let {
        bind: CoreBind::new(local(3), ty),
        rhs: Atom::PrimOp {
            op: PrimOp::MakeArray,
            args: [&[copied(first)][..], &[copied(0); 39]].concat(),
        },
        body: Box::new(CoreExpr::Ret(copied(3))),
    };
    let body = CoreExpr::Probe {
        op: ProbeOp::ArrayGet,
        args: vec![copied(0), copied(1)],
        binds: vec![Some(CoreBind::new(local(90), ty))],
        hit: Box::new(literal(90)),
        miss: Box::new(literal(1)),
    };
    let mut names = Locals::default();
    names.walk(&body);
    assert_eq!(names.highest, 90);
    let times = [(local(0), 79), (local(1), 2), (local(90), 1), (local(3), 2)];
    assert_eq!(names.times, HashMap::from(times));
    let core = CoreFn {
        params: vec![CoreBind::new(local(0), ty), CoreBind::new(local(1), ty)],
        body,
        ret_ty: ty,
        results: scarlet_ir::core_ir::Results::One,
    };
    let text = in_pieces(&core, &pool(), PIECE)
        .expect("some pieces")
        .body
        .to_string();
    assert_eq!(text.matches("ArrayAppend(").count(), 2, "{text}");
    assert!(text.contains("let %91:0 = MakeArray(copy %90"), "{text}");
}

/// What a piece needs may have its value before a join that every way comes past,
/// and then the piece goes in front of it. It does not go in front of one that
/// some way leaves, where it would be made for nothing, but straight after.
#[test]
fn a_piece_goes_past_a_join_that_is_always_reached() {
    let ty = RTy(0);
    let local = LocalId;
    let jump = || CoreExpr::Jump {
        to: JoinId(0),
        args: vec![copied(0)],
    };
    let first = |other: CoreExpr| {
        let bind = CoreBind::new(local(2), ty);
        let literal = CoreExpr::Let {
            bind,
            rhs: Atom::PrimOp {
                op: PrimOp::MakeArray,
                args: vec![copied(0); 40],
            },
            body: Box::new(CoreExpr::Ret(copied(bind.id.0))),
        };
        let body = CoreExpr::If {
            cond: copied(0),
            then: Box::new(jump()),
            els: Box::new(other),
        };
        let core = CoreFn {
            params: vec![CoreBind::new(local(0), ty)],
            body: CoreExpr::Join {
                id: JoinId(0),
                params: vec![CoreBind::new(local(9), ty)],
                cont: Box::new(literal),
                body: Box::new(body),
            },
            ret_ty: ty,
            results: scarlet_ir::core_ir::Results::One,
        };
        let text = in_pieces(&core, &pool(), PIECE)
            .expect("two pieces")
            .body
            .to_string();
        let at = |what: &str| text.find(what).expect("it is there");
        assert!(at("MakeArray") < at("ArrayAppend"), "{text}");
        // It has a number that no local has.
        assert!(text.contains("let %10:0 = MakeArray"), "{text}");
        at("MakeArray") < at("join")
    };
    assert!(first(jump()));
    assert!(!first(CoreExpr::Ret(copied(0))));
}

/// A local of a type with no cells is in no drop, however often a piece has it.
#[test]
fn what_has_no_cells_is_not_given_up_behind_a_literal() {
    let src = format!(
        "fn f(a Bool, b String) Array((Bool, String)) {{ [{}] }}\n\
         pub fn main() {{ println(f(True, \"x\")) }}\n",
        vec!["(a, b)"; 40].join(", ")
    );
    assert!(cut_up(&src, "f").is_some());
    let src = format!(
        "fn f(a Bool) Array(Bool) {{ [{}, False, True] }}\n\
         pub fn main() {{ println(f(True)) }}\n",
        vec!["a"; 34].join(", ")
    );
    let core = cut_up(&src, "f").expect("two pieces");
    assert_eq!(count(&made(&core.body), "drop"), 0, "{core}");
}
