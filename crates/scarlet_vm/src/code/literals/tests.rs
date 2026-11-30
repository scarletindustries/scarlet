use super::*;
use crate::code::tests::program;
use scarlet_ir::core_ir::{LoweredFn, ProbeOp, Program};

fn function<'p>(program: &'p Program, name: &str) -> &'p LoweredFn {
    let mut all = (&program.fns).into_iter();
    all.find(|f| f.name == name).expect("the function")
}

/// The right-hand sides of `e`'s straight run that make an array or a text,
/// with how many operands each has, and where each local is dropped.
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
            | CoreExpr::Open { body, .. }
            | CoreExpr::Join { cont: body, .. } => e = body,
            CoreExpr::Ret(_)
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
    cut(src, name, Cuts::Long)
}

fn cut(src: &str, name: &str, cuts: Cuts) -> Option<Vec<String>> {
    let program = program(src);
    in_pieces(&function(&program, name).core, cuts).map(|core| made(&core.body))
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
    assert_eq!(found, ["MakeArray 32", "ArrayAppend 2", "drop"]);
}

/// Every element is in exactly one piece, in order, and each piece but the
/// last has as many as a leaf holds. What was made so far is dropped once the next
/// piece is on its end, though that has taken it.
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
        "drop",
        "ArrayAppend 33",
        "drop",
        "ArrayAppend 5",
        "drop",
    ];
    assert_eq!(found, want);
}

/// The elements after a spread go on its end a piece at a time. Those before
/// one are made into an array a piece at a time, which is joined to it and then
/// given up.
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
    // The spread's own drop is the last thing in each.
    let found = after(33).expect("two pieces");
    assert_eq!(found, ["ArrayAppend 33", "ArrayAppend 2", "drop", "drop"]);
    let found = before(33).expect("two pieces");
    let made = ["MakeArray 32", "ArrayAppend 2", "drop", "ArrayConcat 2"];
    assert_eq!(found[..4], made);
    assert_eq!(found[4..], ["drop", "drop"]);
    let found = after(96).expect("three pieces");
    let (next, drop) = ("ArrayAppend 33", "drop");
    assert_eq!(found, [next, next, drop, next, drop, drop]);
    let found = before(96).expect("three pieces");
    assert_eq!(found[..5], ["MakeArray 32", next, drop, next, drop]);
    assert_eq!(found[5..], ["ArrayConcat 2", "drop", "drop"]);
}

/// Each element of an array of tuples dies where its piece is made, so that
/// its register is free for the next, and is dropped nowhere else. Each piece is
/// dropped too, once the next one is made.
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
    let before = made(&function(&program(&src), "f").core.body);
    let found = pieces(&src, "f").expect("two pieces");
    assert!(count(&before, "drop") >= 64, "{before:?}");
    assert_eq!(count(&found, "drop"), count(&before, "drop") + 1);
    assert_eq!(count(&found, "MakeTuple 2"), 64);
    // The first piece's elements are dropped before the next tuple is made.
    let first = found.iter().position(|s| s == "MakeArray 32");
    let after = &found[first.expect("a piece") + 1..];
    let next = after.iter().position(|s| s == "MakeTuple 2");
    assert_eq!(count(&after[..next.expect("a tuple")], "drop"), 32);

    // One that is read again is dropped where it was.
    let src = src
        .replace("println(n)", "println(xs)")
        .replace("xs = [", "t = (n, \"y\")\n\txs = [t, ");
    let src = src.replace("println(xs)", "println(t)");
    let found = pieces(&src, "f").expect("three pieces");
    let first = found.iter().position(|s| s == "MakeArray 32");
    let after = &found[first.expect("a piece") + 1..];
    let next = after.iter().position(|s| s == "MakeTuple 2");
    assert_eq!(count(&after[..next.expect("a tuple")], "drop"), 31);

    let parts = "${n} ".repeat(70);
    let src = format!("fn f(n Int) String {{ \"{parts}\" }}\npub fn main() {{ println(f(1)) }}\n",);
    let found = pieces(&src, "f").expect("some pieces");
    let joins = found.iter().filter(|s| s.starts_with("StringConcatMany"));
    let joins: Vec<_> = joins.collect();
    assert!(joins.len() > 3, "{found:?}");
    assert_eq!(count(&found, "drop"), joins.len() - 1, "{found:?}");
}

/// When every join is cut, each part of one is joined to those before it as soon as it
/// is there, and what that was joined from is given up. A join of two is as it was, and so
/// is an array of one piece.
#[test]
fn a_join_is_cut_a_part_at_a_time() {
    let src = |body: &str| {
        format!(
            "fn g(n Int) String {{ if n == 0 {{ \"a\" }} else {{ if n < -9 {{ g(0) }} else {{ \"b\" }} }} }}\n\
             fn f(n Int) Array(String) {{ [{body}] }}\n\
             pub fn main() {{ println(f(1)) }}\n"
        )
    };
    let all = |body: &str| cut(&src(body), "f", Cuts::EveryJoin);
    assert_eq!(all("g(n) + g(2)"), None);
    assert_eq!(all("\"${n}a\""), None);
    let (first, next) = ("StringConcatMany 2", "StringConcatMany 2");
    let found = all("g(n) + g(2) + g(3)").expect("two pieces");
    assert_eq!(found, [first, next, "drop", "MakeArray 1"]);
    let found = all("g(1) + \"${n}, ${n}\", \"${g(7)}\"").expect("pieces");
    let want = [first, next, "drop", next, "drop", "MakeArray 2"];
    assert_eq!(found, want);
    assert_eq!(pieces(&src("g(n) + g(2) + g(3)"), "f"), None);

    // The first two are joined before the third is computed.
    let program = program(&src("g(n) + g(2) + g(3)"));
    let core = in_pieces(&function(&program, "f").core, Cuts::EveryJoin).expect("pieces");
    let text = core.to_string();
    let place = |what: &str, n: usize| text.match_indices(what).nth(n).expect("it is there").0;
    assert!(place("StringConcatMany", 0) < place("call", 2), "{text}");
    assert!(place("call", 1) < place("StringConcatMany", 0), "{text}");

    // Long ones are cut no more than that, and arrays as they are without.
    let many = vec!["g(n)"; 40].join(" + ");
    let found = all(&many).expect("pieces");
    assert_eq!((count(&found, next), count(&found, "drop")), (39, 38));
    let ints = vec!["g(n)"; 40].join(", ");
    let found = all(&ints).expect("two pieces");
    assert_eq!(found[..], ["MakeArray 32", "ArrayAppend 9", "drop"]);
}

/// When nested joins are cut, one is joined up to where another is made between two of its
/// parts, and is otherwise cut only when it is long.
#[test]
fn a_join_is_cut_where_another_is_made() {
    let src = |body: &str| {
        format!(
            "fn g(n Int) String {{ if n == 0 {{ \"a\" }} else {{ if n < -9 {{ g(0) }} else {{ \"b\" }} }} }}\n\
             fn h(s String) String {{ s }}\n\
             fn f(n Int, s String) Array(String) {{ [{body}, g(n), s] }}\n\
             pub fn main() {{ println(f(1, \"a\")) }}\n"
        )
    };
    let cut = |body: &str| cut(&src(body), "f", Cuts::Nested);
    let many = |n: usize| format!("StringConcatMany {n}");
    let two = "StringConcat 2";
    let wants = |body: &str, want: &[&str]| assert_eq!(cut(body).expect("pieces"), want, "{body}");

    // Neither a call nor a name nor a number has a join in it.
    assert_eq!(cut("g(n) + g(2) + s + \"a\" + g(3) + \"${n}\""), None);
    // A join behind the parts, or in front of them, is none between them.
    assert_eq!(cut("g(n) + g(2) + s, s + h(s + \"a\")"), None);
    assert_eq!(cut("h(s + \"a\") + g(n) + g(2) + s"), None);
    assert_eq!(cut("h(s + \"a\") + s + g(n) + s"), None);
    assert_eq!(cut("h(s + \"a\") + h(s + \"b\")"), None);

    let (end, three, four) = ("MakeArray 3", &*many(3), &*many(4));
    wants(
        "g(1) + g(2) + s + h(s + \"a\")",
        &[three, two, &many(2), "drop", end],
    );
    // There is no piece of one part.
    wants(
        "s + h(s + \"a\") + g(1) + h(s + \"b\")",
        &[two, three, two, &many(2), "drop", end],
    );
    let after = "s + \"c\" + h(s + \"a\") + g(1) + \"b\" + h(s + \"b\") + s";
    wants(
        after,
        &[&many(2), two, four, "drop", two, three, "drop", end],
    );
    // What a branch does may be a join.
    wants(
        "s + \"c\" + { if n == 1 { g(1) } else { s } } + s",
        &[&many(2), three, "drop", end],
    );
    // One that has a name is made where it is named.
    let named = "s + \"c\" + { x = s + \"a\"\n h(x) + g(1) }";
    wants(named, &[&many(2), two, three, "drop", end]);
    // Long ones are cut as they are without.
    let long = vec!["g(n)"; 40].join(" + ");
    wants(&long, &[&many(32), &many(9), "drop", end]);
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
    let core = in_pieces(&function(&program, "f").core, Cuts::Long).expect("some pieces");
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
            CoreExpr::Drop { local, body, .. } => {
                assert!(bound.contains(&local.0), "{local} dropped");
                e = body;
            }
            CoreExpr::Ret(_) | CoreExpr::TailCall { .. } => break,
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
    let core = in_pieces(&function(&program, "f").core, Cuts::Long).expect("some pieces");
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
        rhs: Atom::prim(
            PrimOp::MakeArray,
            [&[local(first)][..], &[local(0); 39]].concat(),
        ),
        body: Box::new(CoreExpr::Ret(local(3))),
    };
    let body = CoreExpr::Probe {
        op: ProbeOp::ArrayGet,
        args: vec![local(0), local(1)],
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
    };
    let text = in_pieces(&core, Cuts::Long)
        .expect("some pieces")
        .body
        .to_string();
    assert_eq!(text.matches("ArrayAppend(").count(), 2, "{text}");
    assert!(text.contains("let %91:0 = MakeArray(%90"), "{text}");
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
        args: vec![local(0)],
    };
    let first = |other: CoreExpr| {
        let bind = CoreBind::new(local(2), ty);
        let literal = CoreExpr::Let {
            bind,
            rhs: Atom::prim(PrimOp::MakeArray, vec![local(0); 40]),
            body: Box::new(CoreExpr::Ret(bind.id)),
        };
        let body = CoreExpr::If {
            cond: local(0),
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
        };
        let text = in_pieces(&core, Cuts::Long)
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
    assert!(!first(CoreExpr::Ret(local(0))));
}
