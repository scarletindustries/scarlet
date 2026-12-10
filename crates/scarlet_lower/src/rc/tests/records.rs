//! Cells that are taken apart because their type has one constructor, and the reads of a cell that
//! are moved together.

use super::*;
use crate::testkit::Dice;
use scarlet_ir::intrinsic::Intrinsic;

/// What the pass makes of `f`, as lines, when each value of a type in `loud` may be seen to end.
/// Both checkers have to pass it.
pub(super) fn moved(pool: &ResolvedPool, loud: &[RTy], f: &CoreFn) -> Vec<String> {
    let f = quietly(pool, loud, f);
    checked(pool, &f, Body::Function);
    assert_eq!(Ways::check(pool, &fields, &f), Ok(()), "{f}");
    untyped(&f)
}

pub(super) fn quietly(pool: &ResolvedPool, loud: &[RTy], f: &CoreFn) -> CoreFn<Counted> {
    let types = Types {
        pool,
        any: ANY,
        shapes: &shapes(),
        quiet: &mut |ty| Ok(!loud.contains(&ty)),
    };
    let reached = f.body.always_reached();
    count_of(types, &types_of(f), &reached, f.clone()).expect("every local is typed")
}

/// `let` each of `lines`, in front of `end`.
pub(super) fn spine(lines: Vec<(CoreBind, Atom)>, end: CoreExpr) -> CoreExpr {
    let lines = lines.into_iter().rev();
    lines.fold(end, |rest, (bind, rhs)| bound(bind, rhs, rest))
}

pub(super) fn read(cell: u32, i: u16) -> Atom {
    Atom::prim(PrimOp::Field(i), vec![local(cell)])
}

/// A function of one `t`, %0, that reads those `fields` of it one after another and gives a tuple
/// of them.
fn reads(t: RTy, int: RTy, fields: &[u16]) -> CoreFn {
    let mut lines: Vec<(CoreBind, Atom)> = Vec::new();
    for (i, id) in fields.iter().zip(1..) {
        lines.push((bind(id, int), read(0, *i)));
    }
    let args = lines.iter().map(|(b, _)| b.id).collect();
    lines.push((bind(90, t), Atom::prim(PrimOp::MakeTuple, args)));
    func(vec![bind(0, t)], spine(lines, ret(90)), t)
}

/// A record is taken apart for half of its fields, and one of more than eight for nine or more. A
/// field that is read twice counts once.
#[test]
fn a_record_is_taken_apart_for_enough_of_its_fields() {
    let mut p = pool();
    let int = int_ty(&mut p);
    let sizes = [
        (50, 4, 2),
        (51, 8, 4),
        (54, 9, 9),
        (52, 12, 9),
        (55, 20, 10),
    ];
    for (id, all, least) in sizes {
        let t = con(&mut p, id);
        for n in 1..=all {
            let fields: Vec<u16> = (0..n).collect();
            let got = moved(&p, &[], &reads(t, int, &fields));
            let open = got.iter().any(|l| l.starts_with("open %0"));
            assert_eq!(open, n >= least, "{n} of {all}: {got:?}");
            let given = got.iter().filter(|l| l.contains("(give %0)")).count();
            assert_eq!(given, usize::from(n < least), "{got:?}");
            // It is left as it is when its end may be seen.
            let got = moved(&p, &[t], &reads(t, int, &fields));
            assert!(!got.iter().any(|l| l.contains("open")), "{got:?}");
        }
    }
    let t = con(&mut p, 50);
    assert_eq!(
        moved(&p, &[], &reads(t, int, &[3, 3]))[..2],
        ["let %1 = Field(3)(%0)", "let %2 = Field(3)(give %0)"]
    );
    assert_eq!(
        moved(&p, &[], &reads(t, int, &[3, 0, 3]))[..2],
        ["open %0 50.0(0: %2, 3: %1)", "let %3 = copy %1"]
    );
    // One of two constructors may be either, and what is read again is not over.
    let two = con(&mut p, 53);
    assert_eq!(
        moved(&p, &[], &reads(two, int, &[0, 1]))[1],
        "let %2 = Field(1)(give %0)"
    );
    let kept = func(
        vec![bind(0, t)],
        spine(
            vec![(bind(1, int), read(0, 0)), (bind(2, int), read(0, 1))],
            ret(0),
        ),
        t,
    );
    let got = moved(&p, &[], &kept);
    assert!(!got.iter().any(|l| l.contains("open")), "{got:?}");
}

/// A tuple of up to eight is taken apart for more than half of it.
#[test]
fn a_tuple_is_taken_apart_for_more_than_half_of_it() {
    let mut p = pool();
    let int = int_ty(&mut p);
    for len in 2..=10u16 {
        let t = p.mk_tuple(&vec![int; usize::from(len)]).unwrap();
        for n in 1..=len {
            let of = |i| Atom::prim(PrimOp::TupleField(i), vec![local(0)]);
            let mut lines: Vec<(CoreBind, Atom)> = Vec::new();
            for (id, i) in (1..).zip(0..n) {
                lines.push((bind(id, int), of(i)));
            }
            let args = lines.iter().map(|(b, _)| b.id).collect();
            lines.push((bind(90, t), Atom::prim(PrimOp::MakeArray, args)));
            let f = func(vec![bind(0, t)], spine(lines, ret(90)), t);
            let got = moved(&p, &[], &f);
            let whole = format!("open %0 tuple{len}(0: %1");
            let open = got.iter().any(|l| l.starts_with(&whole));
            assert_eq!(open, n * 2 > len && len <= 8, "{n} of {len}: {got:?}");
            assert_eq!(
                got.iter().any(|l| l.contains("TupleField")),
                !open,
                "{got:?}"
            );
            // It is left as it is when its end may be seen.
            let got = moved(&p, &[t], &f);
            assert!(!got.iter().any(|l| l.contains("open")), "{got:?}");
        }
    }
    // Reads that are moved together are still of a tuple.
    let pair = p.mk_tuple(&[int, int]).unwrap();
    let part = |i| Atom::prim(PrimOp::TupleField(i), vec![local(0)]);
    let lines = |kept: u32| {
        vec![
            (bind(2, int), part(0)),
            (bind(3, int), tuple(&[kept])),
            (bind(4, int), part(1)),
            (bind(5, pair), tuple(&[2, 3, 4])),
        ]
    };
    let of = |kept| {
        let params = vec![bind(0, pair), bind(1, pair)];
        func(params, spine(lines(kept), ret(5)), pair)
    };
    assert_eq!(
        moved(&p, &[], &of(1))[..2],
        ["open %0 tuple2(0: %2, 1: %4)", "let %3 = MakeTuple(%1)"]
    );
    assert_eq!(
        moved(&p, &[], &of(0))[1..4],
        [
            "let %2 = TupleField(0)(%0)",
            "let %3 = MakeTuple(copy %0)",
            "let %4 = TupleField(1)(give %0)",
        ]
    );
}

/// A tuple that is a part of something is taken apart when that is over, and otherwise it is left to be read
/// without a count.
#[test]
fn a_tuple_that_something_goes_on_holding_is_left_whole() {
    let mut p = pool();
    let (int, t) = (int_ty(&mut p), con(&mut p, 50));
    let pair = p.mk_tuple(&[int, int]).unwrap();
    let outer = p.mk_tuple(&[pair, int]).unwrap();
    let part = |of: u32, i| Atom::prim(PrimOp::TupleField(i), vec![local(of)]);
    // %0 is a record, %1 is something else, %2 is a tuple of the record, and %7 is all that is read. `behind` is
    // what is read behind those.
    let of = |behind: &[u32], between: Vec<(CoreBind, Atom)>| {
        let mut lines = vec![(bind(2, pair), read(0, 0))];
        lines.extend(between);
        lines.extend([(bind(3, int), part(2, 0)), (bind(4, int), part(2, 1))]);
        lines.push((bind(7, int), tuple(&[3, 4])));
        lines.push((bind(90, t), tuple(behind)));
        func(vec![bind(0, t), bind(1, t)], spine(lines, ret(90)), t)
    };
    let opened = |got: &[String], cell: &str| {
        let open = format!("open {cell} tuple2");
        got.iter().any(|l| l.contains(&open))
    };
    let goes = |f: &CoreFn| opened(&moved(&p, &[], f), "%2");
    assert!(goes(&of(&[7, 1], vec![])));
    assert!(!goes(&of(&[7, 0], vec![])));
    // It does not matter where the record is read, and the tuple is not over either.
    let other = || vec![(bind(5, int), tuple(&[1]))];
    assert!(goes(&of(&[7, 5], other())));
    assert!(!goes(&of(&[7, 5, 0], other())));
    assert!(!goes(&of(&[7, 2], vec![])));
    // Reads that stand apart are not moved together for it.
    let apart = |behind: &[u32]| {
        let lines = vec![
            (bind(2, pair), read(0, 0)),
            (bind(3, int), part(2, 0)),
            (bind(5, int), tuple(&[1])),
            (bind(4, int), part(2, 1)),
            (bind(90, t), tuple(behind)),
        ];
        func(vec![bind(0, t), bind(1, t)], spine(lines, ret(90)), t)
    };
    assert!(goes(&apart(&[3, 4, 5])));
    assert!(!goes(&apart(&[3, 4, 5, 0])));
    // A tuple in a tuple.
    let nested = |behind: &[u32]| {
        let lines = vec![
            (bind(2, outer), read(0, 0)),
            (bind(3, pair), part(2, 0)),
            (bind(4, int), part(2, 1)),
            (bind(5, int), part(3, 0)),
            (bind(6, int), part(3, 1)),
            (bind(90, t), tuple(behind)),
        ];
        let f = func(vec![bind(0, t), bind(1, t)], spine(lines, ret(90)), t);
        let got = moved(&p, &[], &f);
        (opened(&got, "%2"), opened(&got, "%3"))
    };
    assert_eq!(nested(&[4, 5, 6]), (true, true));
    assert_eq!(nested(&[4, 5, 6, 0]), (false, false));
    // A record in a record is taken apart as it was.
    let lines = vec![
        (bind(5, int), part(1, 0)),
        (bind(2, t), read(0, 0)),
        (bind(3, int), read(2, 0)),
        (bind(4, int), read(2, 1)),
        (bind(90, t), tuple(&[3, 4, 5, 0])),
    ];
    let f = func(vec![bind(0, t), bind(1, pair)], spine(lines, ret(90)), t);
    let got = moved(&p, &[], &f);
    assert!(
        got.iter().any(|l| l.starts_with("open %2 50.0")),
        "{got:#?}"
    );
}

/// A part of a record that is read twice, and taken apart each time, is whole when it is read again.
#[test]
fn a_part_that_is_read_again_is_still_there() {
    let mut p = pool();
    let int = int_ty(&mut p);
    let t = con(&mut p, 50);
    let lines = vec![
        (bind(1, t), read(0, 0)),
        (bind(2, int), read(1, 0)),
        (bind(3, int), read(1, 1)),
        (bind(4, t), read(0, 0)),
        (bind(5, int), read(4, 0)),
        (bind(6, int), read(4, 2)),
        (bind(7, int), read(0, 3)),
        (bind(8, t), tuple(&[2, 3, 5, 6, 7])),
    ];
    let f = func(vec![bind(0, t)], spine(lines, ret(8)), t);
    assert_eq!(
        moved(&p, &[], &f)[..4],
        [
            "open %0 50.0(0: %1, 3: %7)",
            "let %4 = copy %1",
            "open %1 50.0(0: %2, 1: %3)",
            "open %4 50.0(0: %5, 2: %6)",
        ]
    );
}

/// Two records that end in one run of reads end in the order of their last reads when their ends
/// may be seen. What a case says of one is no reason to end it in front of another.
#[test]
fn what_may_be_seen_ends_in_the_order_it_did() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 50), int_ty(&mut p));
    let cased = con(&mut p, 0);
    let body = |first: u32| {
        let lines = vec![
            (bind(2, int), read(first, 0)),
            (bind(3, int), read(1, 0)),
            (bind(4, int), read(first, 2)),
            (bind(5, t), ctor(&[2, 3, 4])),
        ];
        spine(lines, ret(5))
    };
    let f = func(vec![bind(0, t), bind(1, t)], body(0), t);
    assert_eq!(
        moved(&p, &[t], &f)[..3],
        [
            "let %2 = Field(0)(%0)",
            "let %3 = Field(0)(give %1)",
            "let %4 = Field(2)(give %0)",
        ]
    );
    assert_eq!(
        moved(&p, &[], &f)[..2],
        ["open %0 50.0(0: %2, 2: %4)", "let %3 = Field(0)(give %1)",]
    );
    let arms = vec![(vec![0], body(0)), (vec![1, 2, 3], ret(1))];
    let f = func(vec![bind(0, cased), bind(1, t)], switch(0, arms, None), t);
    let got = moved(&p, &[t, cased], &f);
    assert_eq!(
        got[2..5],
        [
            "    let %2 = Field(0)(%0)",
            "    let %3 = Field(0)(give %1)",
            "    open %0 0.0(2: %4)",
        ],
        "{got:#?}"
    );
}

/// What says whether a type is quiet may fail, and so may a local have no type.
#[test]
fn what_cannot_be_asked_is_an_error() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 50), int_ty(&mut p));
    let f = reads(t, int, &[0, 1]);
    let asked = |locals: &TiVec<LocalId, RTy>, lost: bool| {
        let foreign = InternalLinkError::NotAround(JoinId(7));
        let types = Types {
            pool: &p,
            any: ANY,
            shapes: &shapes(),
            quiet: &mut |_| match lost {
                true => Err(foreign.clone()),
                false => Ok(true),
            },
        };
        let reached = BTreeSet::new();
        count_of(types, locals, &reached, f.clone()).map(|_| ())
    };
    assert_eq!(asked(&types_of(&f), false), Ok(()));
    let lost = InternalLinkError::NotAround(JoinId(7));
    assert_eq!(asked(&types_of(&f), true), Err(lost.clone()));
    let untyped = InternalLinkError::UntypedLocal(local(0));
    assert_eq!(asked(&TiVec::new(), false), Err(untyped));
    // What a case says of is asked about when its reads might be moved.
    let cased = con(&mut p, 0);
    let body = spine(
        vec![
            (bind(2, int), read(0, 0)),
            (bind(3, t), call(&[1])),
            (bind(4, int), read(0, 1)),
            (bind(5, t), ctor(&[3, 4, 1])),
        ],
        ret(5),
    );
    let arms = vec![(vec![0], body), (vec![1, 2, 3], ret(1))];
    let f = func(vec![bind(0, cased), bind(1, t)], switch(0, arms, None), t);
    let types = Types {
        pool: &p,
        any: ANY,
        shapes: &shapes(),
        quiet: &mut |_| Err(InternalLinkError::NotAround(JoinId(7))),
    };
    let got = count_of(types, &types_of(&f), &BTreeSet::new(), f.clone());
    assert_eq!(got.map(|_| ()), Err(lost));
}

/// What a case says goes before what the type says, whatever is read.
#[test]
fn a_case_takes_its_record_apart_for_one_field() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 50), int_ty(&mut p));
    let ty = TypeId(50);
    let arms = vec![(vec![0], field(bind(1, int), 0, 3, ret(1)))];
    let f = func(
        vec![bind(0, t)],
        switch_on(0, Cases::Variant { ty, arms }, None),
        int,
    );
    assert_eq!(
        lines(&p, f),
        [
            "switch %0",
            "  | 50.0 ->",
            "    open %0 50.0(3: %1)",
            "    ret %1"
        ]
    );
}

/// `S(..s, v: set(s.v), n: s.n + 1)`: the last read of `s` is moved in front of the write.
#[test]
fn a_read_behind_a_write_is_moved_to_the_one_in_front() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 50), int_ty(&mut p));
    let f = func(
        vec![bind(0, t)],
        spine(
            vec![
                (bind(1, int), read(0, 1)),
                (bind(2, t), read(0, 0)),
                (bind(3, t), call(&[2])),
                (bind(4, int), read(0, 2)),
                (bind(5, int), Atom::prim(PrimOp::IntAdd, vec![local(4); 2])),
                (bind(6, t), ctor(&[3, 1, 5])),
            ],
            ret(6),
        ),
        t,
    );
    assert_eq!(
        moved(&p, &[], &f),
        [
            "open %0 50.0(0: %2, 1: %1, 2: %4)",
            "let %3 = call fn#0(%2)",
            "let %5 = IntAdd(%4, give %4)",
            "let %6 = ctor 0.0(%3, %1, %5)",
            "ret %6",
        ]
    );
    // Where its end may be seen, it ends where it did.
    assert_eq!(
        moved(&p, &[t], &f)[..5],
        [
            "let %1 = Field(1)(%0)",
            "let %2 = Field(0)(%0)",
            "let %3 = call fn#0(%2)",
            "let %4 = Field(2)(give %0)",
            "let %5 = IntAdd(%4, give %4)",
        ]
    );
}

/// An update of %`base`, a record of type 50, that sets its first field to %`to`.
fn update(base: u32, to: u32) -> Atom {
    update_of(TypeId(50), base, to)
}

fn update_of(of: TypeId, base: u32, to: u32) -> Atom {
    Atom::Update {
        base: local(base),
        variant: VariantRef {
            type_id: of,
            variant_idx: 0,
        },
        sets: vec![(0, local(to))],
    }
}

/// Up to three reads that are the last of a record are moved to in front of an update of it, which is
/// then given it. They are moved over no call.
#[test]
fn a_read_behind_an_update_is_moved_in_front_of_it() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 52), int_ty(&mut p));
    // A record of so many fields is not made again.
    let update = |base, to| update_of(TypeId(52), base, to);
    // What is done to %0 in front of the reads of it that are the last, and what is behind.
    let f = |between: Vec<(CoreBind, Atom)>, more: u32| {
        let mut lines = between;
        let last = 60..60 + more;
        for (id, i) in last.clone().zip(0..) {
            lines.push((bind(id, int), read(0, i % 3 + 1)));
        }
        let args = [3].into_iter().chain(last).map(LocalId).collect();
        lines.push((bind(90, t), Atom::prim(PrimOp::MakeTuple, args)));
        func(vec![bind(0, t), bind(1, t)], spine(lines, ret(90)), t)
    };
    let set = || (bind(3, t), update(0, 1));
    assert_eq!(
        moved(&p, &[], &f(vec![set()], 1)),
        [
            "let %60 = Field(1)(%0)",
            "let %3 = update 52.0(..%0, 0: %1)",
            "let %90 = MakeTuple(%3, %60)",
            "ret %90",
        ]
    );
    // Where its end may be seen it stays, and ends where it did.
    assert_eq!(
        moved(&p, &[t], &f(vec![set()], 1))[..2],
        [
            "let %3 = update 52.0(..copy %0, 0: %1)",
            "let %60 = Field(1)(give %0)",
        ]
    );
    let given = |got: &[String]| got.iter().any(|l| l.contains("update 52.0(..%0,"));
    let called = || (bind(40, int), call(&[]));
    for more in 1..=5 {
        let got = moved(&p, &[], &f(vec![set()], more));
        assert_eq!(given(&got), more <= 3, "{more}: {got:#?}");
        // They are held over no call.
        let got = moved(&p, &[], &f(vec![called(), set()], more));
        assert_eq!(given(&got), more <= 3, "{more}: {got:#?}");
        let got = moved(&p, &[], &f(vec![set(), called()], more));
        assert!(!given(&got), "{more}: {got:#?}");
    }
    // Nothing is moved in a function of a great many locals.
    for (id, goes) in [(199, true), (200, false)] {
        let wide = vec![(bind(id, t), tuple(&[1])), set()];
        assert_eq!(given(&moved(&p, &[], &f(wide, 1))), goes, "{id}");
    }
    // A read between counts, and they keep their order.
    let between = vec![
        set(),
        (bind(50, int), read(0, 2)),
        (bind(51, int), tuple(&[50])),
    ];
    let got = moved(&p, &[], &f(between.clone(), 1));
    assert_eq!(
        got[..3],
        [
            "let %50 = Field(2)(%0)",
            "let %60 = Field(1)(%0)",
            "let %3 = update 52.0(..%0, 0: %1)",
        ]
    );
    assert!(given(&moved(&p, &[], &f(between.clone(), 2))));
    assert!(!given(&moved(&p, &[], &f(between, 3))));
    // Of two updates the last is given it.
    let two = vec![(bind(4, t), update(0, 1)), set()];
    let got = moved(&p, &[], &f(two, 1));
    assert_eq!(
        got[..4],
        [
            "let %4 = update 52.0(..copy %0, 0: copy %1)",
            "drop %4",
            "let %60 = Field(1)(%0)",
            "let %3 = update 52.0(..%0, 0: %1)",
        ]
    );
    // An update that stores it too, one of another record and a line that keeps it do not let them by.
    let stored = vec![(bind(3, t), update(0, 0))];
    let other = vec![(bind(3, t), update(1, 0))];
    let kept = vec![set(), (bind(4, t), call(&[0]))];
    for lines in [stored, other, kept] {
        let got = moved(&p, &[], &f(lines, 1));
        let ends = got.iter().any(|l| l.contains("Field(1)(give %0)"));
        assert!(ends, "{got:#?}");
    }
    // Nor does a join whose body reads it, or that may not be come to.
    let around = |other: CoreExpr| {
        let ends = spine(
            vec![(bind(60, int), read(0, 1)), (bind(90, t), tuple(&[3, 60]))],
            ret(90),
        );
        let body = iff(9, jump(0, &[]), other);
        let body = bound(bind(3, t), update(0, 1), join(0, Vec::new(), body, ends));
        func(vec![bind(0, t), bind(1, t), bind(9, int)], body, t)
    };
    let names = || bound(bind(20, int), read(0, 2), jump(0, &[]));
    let calls = || bound(bind(20, int), call(&[]), jump(0, &[]));
    let ways = [
        (jump(0, &[]), true),
        (names(), false),
        (calls(), false),
        (ret(1), false),
    ];
    for (other, goes) in ways {
        // What is set is read on one of the ways.
        let got = untyped(&quietly(&p, &[], &around(other)));
        assert_eq!(given(&got), goes, "{got:#?}");
    }
}

/// A function of two records that reads %0, does `between`, and reads %0 `more` times.
fn apart(t: RTy, int: RTy, between: Vec<(CoreBind, Atom)>, more: u32) -> CoreFn {
    let mut lines = vec![(bind(2, t), read(0, 0))];
    lines.extend(between);
    let last = 60..60 + more;
    for (id, i) in last.clone().zip(0..) {
        lines.push((bind(id, int), read(0, i % 3 + 1)));
    }
    let args = [2].into_iter().chain(last).map(LocalId).collect();
    lines.push((bind(90, t), Atom::prim(PrimOp::MakeTuple, args)));
    func(vec![bind(0, t), bind(1, t)], spine(lines, ret(90)), t)
}

/// A tuple of `of`, which calls nothing.
pub(super) fn tuple(of: &[u32]) -> Atom {
    let of = of.iter().copied().map(LocalId).collect();
    Atom::prim(PrimOp::MakeTuple, of)
}

/// Where the first line that is no read of %0 is, and where %0 ends.
fn places(got: &[String]) -> (usize, usize) {
    let first = got
        .iter()
        .position(|l| !l.contains("(%0)") && !l.contains("open %0"));
    let ends = |l: &String| {
        ["open %0", "(give %0)", "drop %0"]
            .iter()
            .any(|e| l.contains(e))
    };
    let end = got.iter().position(ends);
    (first.unwrap(), end.unwrap())
}

/// Whether a line with `a` in it is in front of the first with `b`.
fn in_order(got: &[String], a: &str, b: &str) -> bool {
    let at = |what: &str| got.iter().position(|l| l.contains(what));
    at(a).is_some_and(|a| at(b).is_some_and(|b| a < b))
}

/// Over anything that does not name the cell one read is moved, or up to three in a function that
/// makes no call, in front of them or behind.
#[test]
fn a_few_reads_are_moved_over_what_names_another() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 50), int_ty(&mut p));
    let other = || vec![(bind(3, t), tuple(&[1])), (bind(4, t), tuple(&[3]))];
    let called = || vec![(bind(3, t), call(&[1])), (bind(4, t), tuple(&[3]))];
    for (more, goes, over_a_call) in [
        (1, true, true),
        (2, true, false),
        (3, true, false),
        (4, false, false),
    ] {
        let of = |between| {
            let f = apart(t, int, between, more);
            let (first, end) = places(&moved(&p, &[], &f));
            end <= first
        };
        assert_eq!(of(other()), goes, "{more}");
        assert_eq!(of(called()), over_a_call, "{more}");
        // The call is in front of the reads, or in a body.
        let mut f = apart(t, int, other(), more);
        f.body = bound(bind(95, t), call(&[1]), f.body);
        let got = moved(&p, &[], &f);
        assert_eq!(in_order(&got, "open %0", "let %3"), over_a_call, "{got:#?}");
        let mut f = apart(t, int, other(), more);
        let body = bound(bind(95, t), call(&[1]), jump(0, &[]));
        f.body = join(0, Vec::new(), body, f.body);
        let got = moved(&p, &[], &f);
        assert_eq!(in_order(&got, "open %0", "let %3"), over_a_call, "{got:#?}");
    }
    // A call in tail position leaves no frame behind.
    let tail = spine(
        vec![
            (bind(2, t), read(0, 0)),
            (bind(3, t), tuple(&[1])),
            (bind(4, int), read(0, 1)),
            (bind(5, int), read(0, 2)),
            (bind(6, t), ctor(&[2, 4, 5])),
        ],
        tail_call(Callee::Self_, &[6, 3]),
    );
    let f = func(vec![bind(0, t), bind(1, t)], tail, t);
    let got = moved(&p, &[], &f);
    assert_eq!(got[0], "open %0 50.0(0: %2, 1: %4, 2: %5)", "{got:#?}");
    // A line that names it stays in front of them.
    for names in [call(&[0]), ctor(&[0, 1, 1]), Atom::Local(local(0))] {
        let between = vec![(bind(3, t), names), (bind(4, t), call(&[3]))];
        let got = moved(&p, &[], &apart(t, int, between, 1));
        let (first, end) = places(&got);
        assert!(end > first + 1, "{got:#?}");
    }
    // Where there is no read in front, nothing is moved.
    let f = func(
        vec![bind(0, t), bind(1, t)],
        spine(
            vec![
                (bind(3, t), call(&[1])),
                (bind(4, int), read(0, 0)),
                (bind(5, int), read(0, 1)),
                (bind(6, t), ctor(&[3, 4, 5])),
            ],
            ret(6),
        ),
        t,
    );
    assert_eq!(
        moved(&p, &[], &f)[..2],
        ["let %3 = call fn#0(%1)", "open %0 50.0(0: %4, 1: %5)"]
    );
    // Nor over the line that the cell itself comes from.
    let f = func(
        vec![bind(0, t), bind(1, t)],
        spine(
            vec![
                (bind(2, int), read(0, 0)),
                (bind(3, t), read(0, 1)),
                (bind(4, t), call(&[1, 2])),
                (bind(5, int), read(3, 0)),
                (bind(6, int), read(3, 1)),
                (bind(7, t), ctor(&[4, 5, 6])),
            ],
            ret(7),
        ),
        t,
    );
    assert_eq!(
        moved(&p, &[], &f)[..3],
        [
            "open %0 50.0(0: %2, 1: %3)",
            "let %4 = call fn#0(%1, %2)",
            "open %3 50.0(0: %5, 1: %6)",
        ]
    );
}

/// They keep their order, behind the read that they are moved to.
#[test]
fn reads_that_are_moved_keep_their_order() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 52), int_ty(&mut p));
    let push = Atom::prim(PrimOp::ArrayAppend, vec![local(2), local(1)]);
    let got = moved(&p, &[], &apart(t, int, vec![(bind(3, t), push)], 3));
    assert_eq!(
        got[..5],
        [
            "let %2 = Field(0)(%0)",
            "let %60 = Field(1)(%0)",
            "let %61 = Field(2)(%0)",
            "let %62 = Field(3)(give %0)",
            "let %3 = ArrayAppend(copy %2, %1)",
        ]
    );
}

/// Reads in three places come together in the first, where nothing is called. Where something is,
/// two stay together.
#[test]
fn reads_are_moved_one_run_after_another() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 50), int_ty(&mut p));
    let of = |line: &dyn Fn(u32) -> Atom| {
        let mut lines = Vec::new();
        for (id, i) in [(10, 0), (20, 1), (30, 2)] {
            lines.push((bind(id, int), read(0, i)));
            lines.push((bind(id + 1, t), line(id)));
        }
        lines.push((bind(40, t), ctor(&[11, 21, 31])));
        func(vec![bind(0, t)], spine(lines, ret(40)), t)
    };
    assert_eq!(
        moved(&p, &[], &of(&|id| tuple(&[id]))),
        [
            "open %0 50.0(0: %10, 1: %20, 2: %30)",
            "let %11 = MakeTuple(%10)",
            "let %21 = MakeTuple(%20)",
            "let %31 = MakeTuple(%30)",
            "let %40 = ctor 0.0(%11, %21, %31)",
            "ret %40",
        ]
    );
    assert_eq!(
        moved(&p, &[], &of(&|id| call(&[id]))),
        [
            "let %10 = Field(0)(%0)",
            "let %11 = call fn#0(%10)",
            "open %0 50.0(1: %20, 2: %30)",
            "let %21 = call fn#0(%20)",
            "let %31 = call fn#0(%30)",
            "let %40 = ctor 0.0(%11, %21, %31)",
            "ret %40",
        ]
    );
}

/// Reads in three places are moved in their order, and all of them count for what is taken apart.
#[test]
fn reads_in_several_places_are_moved_together() {
    let mut p = pool();
    let int = int_ty(&mut p);
    let of = |t: RTy, first: Atom| {
        let mut lines = vec![(bind(2, t), read(0, 0)), (bind(3, t), first)];
        for (id, i) in [(10, 1), (20, 2)] {
            lines.push((bind(id, int), read(0, i)));
            lines.push((bind(id + 1, t), tuple(&[id])));
        }
        lines.push((bind(30, int), read(0, 3)));
        lines.push((bind(40, t), tuple(&[2, 11, 21, 30])));
        func(vec![bind(0, t), bind(1, t)], spine(lines, ret(40)), t)
    };
    let push = || Atom::prim(PrimOp::ArrayAppend, vec![local(2), local(1)]);
    let (long, eight) = (con(&mut p, 52), con(&mut p, 51));
    let got = moved(&p, &[], &of(long, push()));
    assert_eq!(
        got[..5],
        [
            "let %2 = Field(0)(%0)",
            "let %10 = Field(1)(%0)",
            "let %20 = Field(2)(%0)",
            "let %30 = Field(3)(give %0)",
            "let %3 = ArrayAppend(copy %2, %1)",
        ]
    );
    let got = moved(&p, &[], &of(eight, tuple(&[1])));
    assert_eq!(
        got[0], "open %0 51.0(0: %2, 1: %10, 2: %20, 3: %30)",
        "{got:#?}"
    );
}

/// What is taken apart is told by the reads of the cell itself that stand together, and by the
/// lines that the reads go over.
#[test]
fn only_what_is_together_counts() {
    let mut p = pool();
    let (four, long, int) = (con(&mut p, 50), con(&mut p, 52), int_ty(&mut p));
    let gone = |t: RTy, lines: Vec<(CoreBind, Atom)>, last: u16| {
        let mut lines = lines;
        lines.push((bind(40, t), tuple(&[1])));
        lines.push((bind(60, int), read(0, last)));
        lines.push((bind(90, t), tuple(&[60, 40])));
        let f = func(vec![bind(0, t), bind(1, t)], spine(lines, ret(90)), t);
        let got = moved(&p, &[], &f);
        assert!(in_order(&got, "(give %0)", "ret") || in_order(&got, "open %0", "ret"));
        !in_order(&got, "let %40", "%60 =")
            && !in_order(&got, "let %40", "open %0")
            && !in_order(&got, "let %40", "copy")
    };
    let push = || Atom::prim(PrimOp::ArrayAppend, vec![local(10), local(1)]);
    let names = || (bind(20, four), tuple(&[0]));
    // Another field, or the same.
    assert!(gone(four, vec![(bind(10, int), read(0, 1))], 0));
    assert!(!gone(four, vec![(bind(10, int), read(0, 0))], 0));
    // A read of another cell is none of this one's.
    let other = vec![(bind(11, int), read(1, 1)), (bind(10, int), read(0, 0))];
    assert!(!gone(four, other, 0));
    // Nor is one further up.
    let apart = vec![
        (bind(10, int), read(0, 1)),
        names(),
        (bind(11, int), read(0, 0)),
    ];
    assert!(!gone(four, apart, 0));
    // What is written in front of where they go to.
    let written = |t, names| {
        vec![
            (bind(10, t), read(0, 0)),
            (bind(11, t), push()),
            names,
            (bind(12, int), read(0, 1)),
        ]
    };
    assert!(gone(long, written(long, (bind(20, long), tuple(&[1]))), 2));
    assert!(!gone(long, written(long, (bind(20, long), tuple(&[0]))), 2));
    // And so for a body.
    let around = |named: u32| {
        let ends = spine(
            vec![
                (bind(12, int), read(0, 1)),
                (bind(40, long), tuple(&[1])),
                (bind(60, int), read(0, 2)),
                (bind(90, long), tuple(&[60, 40])),
            ],
            ret(90),
        );
        let body = bound(bind(21, long), tuple(&[10]), jump(0, &[]));
        let body = join(0, Vec::new(), body, ends);
        let lines = vec![
            (bind(10, long), read(0, 0)),
            (bind(20, long), tuple(&[named])),
        ];
        let f = func(vec![bind(0, long), bind(1, long)], spine(lines, body), long);
        in_order(&moved(&p, &[], &f), "let %60", "let %40")
    };
    assert!(around(1));
    assert!(!around(0));
    // A case says it of one field too.
    let cased = con(&mut p, 0);
    let body = spine(
        vec![
            (bind(2, int), read(0, 0)),
            (bind(3, cased), tuple(&[1])),
            (bind(4, int), read(0, 0)),
            (bind(5, cased), tuple(&[2, 3, 4])),
        ],
        ret(5),
    );
    let arms = vec![(vec![0], body), (vec![1, 2, 3], ret(1))];
    let params = vec![bind(0, cased), bind(1, cased)];
    let f = func(params, switch(0, arms, None), cased);
    let got = moved(&p, &[], &f);
    assert_eq!(
        got[2..4],
        ["    open %0 0.0(0: %2)", "    let %4 = copy %2"],
        "{got:#?}"
    );
}

/// A call anywhere in a function but in tail position is one.
#[test]
fn a_call_is_found_wherever_it_is() {
    let quiet = || bound(bind(5, RTy(0)), tuple(&[0]), ret(5));
    let calls = || bound(bind(5, RTy(0)), call(&[0]), ret(5));
    let set = |body| CoreExpr::SetGlobal {
        slot: GlobalSlot(0),
        value: local(0),
        body: Box::new(body),
    };
    let arms = |a, b| vec![(vec![0], a), (vec![1], b)];
    let found = |op, a, b| probe(op, &[0, 1], Some(bind(6, RTy(0))), a, b);
    let of = |e: &dyn Fn(CoreExpr) -> CoreExpr| {
        assert!(!calls_one(&e(quiet())));
        assert!(calls_one(&e(calls())));
    };
    of(&|e| e);
    of(&|e| bound(bind(4, RTy(0)), tuple(&[0]), e));
    of(&set);
    of(&|e| join(0, Vec::new(), e, ret(0)));
    of(&|e| join(0, Vec::new(), jump(0, &[]), e));
    of(&|e| iff(0, e, ret(0)));
    of(&|e| iff(0, ret(0), e));
    of(&|e| switch(0, arms(ret(0), e), None));
    of(&|e| switch(0, arms(e, ret(0)), None));
    of(&|e| switch(0, arms(ret(0), ret(0)), Some(e)));
    of(&|e| found(ProbeOp::ArrayGet, e, ret(0)));
    of(&|e| found(ProbeOp::ArrayGet, ret(0), e));
    assert!(!calls_one(&tail_call(Callee::Self_, &[0])));
}

/// Reads that do not take the cell apart are moved only where a line they go over may write to a
/// part of it: one that keeps the part, or a part of the part, and does more than store it, or a
/// body that names it. An Int is never written to, nor is what is no cell.
#[test]
fn reads_are_moved_where_there_is_something_to_gain() {
    let mut p = pool();
    let int = int_ty(&mut p);
    let (t, flag) = (con(&mut p, 52), word(&mut p, 70));
    let goes = |part: RTy, between: Vec<(CoreBind, Atom)>| {
        let mut lines = vec![(bind(2, part), read(0, 0))];
        lines.extend(between);
        lines.push((bind(60, int), read(0, 1)));
        lines.push((bind(90, t), tuple(&[60])));
        let f = func(vec![bind(0, t), bind(1, t)], spine(lines, ret(90)), t);
        let got = moved(&p, &[], &f);
        in_order(&got, "let %60 = Field(1)(give %0)", "let %3 =")
    };
    let prim = |op, of: &[u32]| Atom::prim(op, of.iter().copied().map(LocalId).collect());
    let of = |rhs: Atom| vec![(bind(3, t), rhs)];
    let set = Atom::Intrinsic {
        intrinsic: Intrinsic::MapSet,
        args: [2, 1, 1].map(LocalId).to_vec(),
    };
    let update = Atom::Update {
        variant: variant(),
        base: local(2),
        sets: vec![(0, local(1))],
    };
    let closure = Atom::Closure {
        func_idx: FuncIdx(0),
        captures: vec![local(2)],
    };
    for rhs in [
        call(&[2]),
        set,
        update,
        prim(PrimOp::ArrayAppend, &[2, 1]),
        prim(PrimOp::ArrayConcat, &[2, 1]),
    ] {
        assert!(goes(t, of(rhs.clone())), "{rhs}");
        assert!(!goes(int, of(rhs.clone())), "{rhs}");
        assert!(!goes(flag, of(rhs.clone())), "{rhs}");
    }
    for rhs in [
        tuple(&[2]),
        prim(PrimOp::MakeArray, &[2]),
        ctor(&[2, 1, 1]),
        closure,
        Atom::Local(local(2)),
        prim(PrimOp::ArrayLen, &[2]),
        prim(PrimOp::ToString, &[2]),
        call(&[1]),
    ] {
        assert!(!goes(t, of(rhs.clone())), "{rhs}");
    }
    // A part of the part, and another name for it.
    let inner = |ty, write| {
        let mut lines = vec![
            (bind(3, ty), read(2, 0)),
            (bind(4, t), Atom::Local(local(3))),
        ];
        lines.push((bind(5, t), call(&[write])));
        lines
    };
    assert!(goes(t, inner(t, 3)));
    assert!(goes(t, inner(t, 4)));
    assert!(!goes(t, inner(t, 1)));
    assert!(!goes(t, inner(int, 3)));
    // A body.
    let around = |part: RTy, named: u32| {
        let body = bound(bind(20, t), call(&[named]), jump(0, &[]));
        let ends = spine(
            vec![(bind(60, int), read(0, 1)), (bind(90, t), tuple(&[60]))],
            ret(90),
        );
        let body = field(bind(2, part), 0, 0, join(0, Vec::new(), body, ends));
        let f = func(vec![bind(0, t), bind(1, t)], body, t);
        in_order(&moved(&p, &[], &f), "let %60 = Field(1)(give %0)", "join")
    };
    assert!(around(t, 2));
    assert!(!around(t, 1));
    assert!(!around(int, 2));
}

/// A case says what a cell of many constructors is, and its reads are moved as well. Nothing is
/// moved over a join that may not be come to or whose body names the cell, or where a global is
/// set, or in a function with a great many locals.
#[test]
fn some_lines_hold_reads_back() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 99), int_ty(&mut p));
    let record = con(&mut p, 50);
    let body = spine(
        vec![
            (bind(2, int), read(0, 0)),
            (bind(3, t), call(&[2])),
            (bind(4, int), read(0, 1)),
            (bind(5, t), ctor(&[3, 4, 1])),
        ],
        ret(5),
    );
    let f = func(
        vec![bind(0, t), bind(1, t)],
        switch(0, vec![(vec![0], body)], Some(ret(1))),
        t,
    );
    let got = moved(&p, &[], &f);
    assert_eq!(got[2], "    open %0 0.0(0: %2, 1: %4)", "{got:#?}");

    let after = |between: &dyn Fn(CoreExpr) -> CoreExpr| {
        let ends = spine(
            vec![(bind(4, int), read(0, 1)), (bind(5, t), ctor(&[2, 4, 1]))],
            ret(5),
        );
        let body = field(bind(2, int), 0, 0, between(ends));
        func(vec![bind(0, record), bind(1, t), bind(9, int)], body, t)
    };
    let stops = || CoreExpr::NoArm;
    let names = || bound(bind(20, t), call(&[0]), jump(0, &[]));
    let twice = || {
        join(
            1,
            Vec::new(),
            iff(9, jump(1, &[]), jump(0, &[])),
            jump(0, &[]),
        )
    };
    let past = || join(1, Vec::new(), iff(9, jump(1, &[]), jump(0, &[])), names());
    for (other, goes) in [
        (jump(0, &[]), true),
        (stops(), true),
        (twice(), true),
        (ret(1), false),
        (names(), false),
        (past(), false),
    ] {
        let body = |rest| join(0, Vec::new(), iff(9, jump(0, &[]), other.clone()), rest);
        let got = moved(&p, &[], &after(&body));
        let open = got[0] == "open %0 50.0(0: %2, 1: %4)";
        assert_eq!(open, goes, "{got:#?}");
        assert_eq!(got.iter().any(|l| l.contains("open")), goes, "{got:#?}");
    }
    // What a body reads of it stays in front of them.
    let body = |rest| join(0, Vec::new(), iff(9, jump(0, &[]), names()), rest);
    let got = moved(&p, &[], &after(&body));
    assert!(
        got.iter().any(|l| l == "let %4 = Field(1)(give %0)"),
        "{got:#?}"
    );
    // The cell comes out of the join.
    let cell = |arg| {
        let ends = spine(
            vec![(bind(4, int), read(8, 1)), (bind(5, t), ctor(&[4, 4, 1]))],
            ret(5),
        );
        let params = vec![bind(8, record)];
        let body = join(0, params, jump(0, &[arg]), ends);
        func(vec![bind(0, record), bind(1, t)], body, t)
    };
    let got = moved(&p, &[], &cell(0));
    assert!(
        got.iter().any(|l| l.contains("Field(1)(give %8)")),
        "{got:#?}"
    );
    let set = after(&|rest| CoreExpr::SetGlobal {
        slot: GlobalSlot(0),
        value: local(1),
        body: Box::new(rest),
    });
    let got = untyped(&quietly(&p, &[], &set));
    assert!(!got.iter().any(|l| l.contains("open")), "{got:#?}");

    for (id, goes) in [(199, true), (200, false)] {
        let wide = apart(record, int, vec![(bind(id, t), tuple(&[1]))], 1);
        let (first, end) = places(&moved(&p, &[], &wide));
        assert_eq!(end <= first, goes);
    }
}

/// In a version that a record is lent to, it is not taken apart and its reads stay.
#[test]
fn what_is_lent_is_left_whole() {
    let mut p = pool();
    let (t, int) = (con(&mut p, 50), int_ty(&mut p));
    let walk = Atom::Call {
        callee: Callee::Self_,
        args: vec![local(1), local(1)],
    };
    let body = spine(
        vec![
            (bind(2, int), read(0, 0)),
            (bind(3, int), walk),
            (bind(4, int), read(0, 1)),
            (
                bind(5, int),
                Atom::prim(PrimOp::IntAdd, vec![local(2), local(4)]),
            ),
        ],
        ret(5),
    );
    let f = func(vec![bind(0, t), bind(1, t)], body, int);
    let lending = &mut Lending::new(&p, [&f].map(Ok).into_iter(), &Default::default())
        .expect("they are well made");
    let lent = crate::Lent::NONE.with(0);
    let (at, version) = lending.lend(FuncIdx(0), lent);
    assert_eq!((at, version.lent), (FuncIdx(1), lent));
    let calls = Calls {
        lending,
        this: Some(version),
    };
    let types = Types {
        pool: &p,
        any: ANY,
        shapes: &shapes(),
        quiet: &mut |_| Ok(true),
    };
    let reached = BTreeSet::new();
    let got = count(types, types_of(&f), &reached, f.clone(), calls).expect("it is typed");
    let got = untyped(&got);
    assert!(!got.iter().any(|l| l.contains("open")), "{got:#?}");
    let of = |l: &str| got.iter().position(|line| line.contains(l)).unwrap();
    assert!(of("Field(0)") < of("call"), "{got:#?}");
    assert!(of("call") < of("Field(1)"), "{got:#?}");
}

/// Over straight lines made at random, both checkers pass what the pass makes, a loud type is as it
/// was, and with every type quiet each value ends where it did or before and the other lines stand
/// as they stood.
#[test]
fn nothing_ends_later_for_being_moved() {
    let mut p = pool();
    let int = int_ty(&mut p);
    let records = [50, 51, 52, 53, 99].map(|id| con(&mut p, id));
    let [
        mut opened,
        mut earlier,
        mut over_calls,
        mut freed,
        mut again,
    ] = [0; 5];
    for seed in 0..9_000 {
        let mut dice = Dice(seed);
        let params: Vec<CoreBind> = (0..3).map(|id| bind(id, *dice.pick(&records))).collect();
        let mut cells = params.clone();
        let mut lines = Vec::new();
        let mut ids = 3..;
        for _ in 0..3 + dice.below(14) {
            let of = *dice.pick(&cells);
            let fields = match records.iter().position(|t| *t == of.ty) {
                Some(0) => 4,
                Some(1) => 8,
                Some(2) => 12,
                Some(3) => 2,
                _ => 0,
            };
            let id = ids.next().unwrap();
            if fields > 0 && !dice.one_in(3) {
                let ty = match dice.one_in(3) {
                    true => *dice.pick(&records),
                    false => int,
                };
                let i = u16::try_from(dice.below(fields)).unwrap();
                lines.push((bind(id, ty), read(of.id.0, i)));
                if ty != int {
                    cells.push(bind(id, ty));
                }
            } else {
                let ty = *dice.pick(&records);
                let rhs = match dice.below(3) {
                    0 => call(&[of.id.0]),
                    1 if of.ty == records[0] => update(of.id.0, dice.pick(&cells).id.0),
                    _ => Atom::Local(of.id),
                };
                let ty = match rhs {
                    Atom::Local(_) | Atom::Update { .. } => of.ty,
                    _ => ty,
                };
                lines.push((bind(id, ty), rhs));
                cells.push(bind(id, ty));
            }
        }
        let last = *dice.pick(&cells);
        let f = func(params, spine(lines, ret(last.id.0)), last.ty);
        let before = moved(&p, &records, &f);
        assert_eq!(before, lines_of(&p, &f), "{seed}");
        let after = moved(&p, &[], &f);
        let other = |got: &[String]| -> Vec<String> {
            let lines = got.iter().filter_map(|l| match l.split_once(" = ") {
                // It may be made again in the place of an update.
                Some((bind, rhs)) if rhs.starts_with("update") || rhs.starts_with("ctor") => {
                    Some(bind.to_string())
                }
                _ if l.contains("call") || l.starts_with("ret") => Some(named_only(l)),
                _ => None,
            });
            lines.collect()
        };
        assert_eq!(other(&before), other(&after), "{seed}\n{f}");
        let ends = |got: &[String], cell: LocalId| {
            let text = cell.to_string();
            let gone = got.iter().position(|l| gives_up(l, &text))?;
            Some(other(&got[..gone]).len())
        };
        for cell in &cells {
            // What goes back to a record that is made again was in it all the time.
            let goes_back = |l: &&String| l.contains("ctor") && gives_up(l, &cell.id.to_string());
            if after.iter().any(|l| goes_back(&l)) {
                again += 1;
                continue;
            }
            // A field that nothing reads may not be there at all.
            let (Some(was), Some(is)) = (ends(&before, cell.id), ends(&after, cell.id)) else {
                continue;
            };
            assert!(is <= was, "{seed} {}\n{before:#?}\n{after:#?}", cell.id);
            earlier += usize::from(is < was);
        }
        opened += after.iter().filter(|l| l.starts_with("open")).count();
        // No frame holds more behind a call that it makes.
        let (was, is) = (held(&before), held(&after));
        assert!(
            was.iter().zip(&is).all(|(was, is)| is <= was),
            "{seed}\n{before:#?}\n{after:#?}"
        );
        over_calls += usize::from(!was.is_empty() && before != after);
        let copies = |got: &[String]| got.iter().filter(|l| l.contains("(..copy")).count();
        assert!(copies(&after) <= copies(&before), "{seed}");
        freed += usize::from(copies(&after) < copies(&before));
    }
    let found = [opened, earlier, over_calls, freed, again];
    let enough = found.iter().zip([300, 500, 300, 100, 50]);
    assert!(enough.into_iter().all(|(n, least)| *n > least), "{found:?}");
}

/// How many locals are held while each call of `got` runs.
fn held(got: &[String]) -> Vec<usize> {
    let calls = got.iter().enumerate().filter(|(_, l)| l.contains("call"));
    let held = calls.map(|(at, _)| {
        let (front, rest) = got.split_at(at);
        let mut made = words(front);
        made.extend((0..3).map(|id| LocalId(id).to_string()));
        made.intersection(&words(&rest[1..])).count()
    });
    held.collect()
}

/// The locals that `lines` name.
pub(super) fn words(lines: &[String]) -> BTreeSet<String> {
    let split = |l: &String| -> Vec<String> {
        let words = l.split(|c: char| !(c.is_alphanumeric() || c == '%'));
        let named = words.filter(|w| w.starts_with('%'));
        named.map(str::to_string).collect()
    };
    lines.iter().flat_map(split).collect()
}

fn lines_of(pool: &ResolvedPool, f: &CoreFn) -> Vec<String> {
    lines(pool, f.clone())
}

/// `line` without what becomes of each operand.
fn named_only(line: &str) -> String {
    line.replace("copy ", "")
        .replace("give ", "")
        .replace("lend ", "")
}

/// Whether `line` is where the frame's reference to `cell` goes.
fn gives_up(line: &str, cell: &str) -> bool {
    let words: Vec<&str> = line
        .split(|c: char| !(c.is_alphanumeric() || c == '%' || c == '#'))
        .filter(|w| !w.is_empty())
        .collect();
    match words.as_slice() {
        ["open", of, ..] | ["ret", of] => *of == cell,
        ["drop", of @ ..] => of.contains(&cell),
        ["let", _, what @ ..] => what.iter().enumerate().any(|(i, w)| {
            let mark = i.checked_sub(1).and_then(|i| what.get(i)).copied();
            let field = what.first() == Some(&"Field");
            *w == cell && mark != Some("copy") && (!field || mark == Some("give"))
        }),
        _ => false,
    }
}
