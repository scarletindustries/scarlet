//! Records that are taken apart in front of an update of them and made again.

use super::records::{moved, quietly, read, spine, tuple};
use super::*;

/// An update of %`base`, a record of type `id`, that sets each of `sets`, a field and a local.
pub(super) fn update(id: i32, base: u32, sets: &[(u16, u32)]) -> Atom {
    Atom::Update {
        base: local(base),
        variant: VariantRef {
            type_id: TypeId(id),
            variant_idx: 0,
        },
        sets: sets.iter().map(|(i, l)| (*i, local(*l))).collect(),
    }
}

pub(super) fn int_add(a: u32, b: u32) -> Atom {
    Atom::prim(PrimOp::IntAdd, vec![local(a), local(b)])
}

/// A function of a record, %0, and another, %1, that is `lines`, in front of giving %90.
fn lines_of(t: RTy, lines: Vec<(CoreBind, Atom)>) -> CoreFn {
    func(vec![bind(0, t), bind(1, t)], spine(lines, ret(90)), t)
}

fn is_made_again(got: &[String]) -> bool {
    let update = got.iter().any(|l| l.contains("let %90 = update"));
    let ctor = got.iter().any(|l| l.contains("let %90 = ctor"));
    assert_ne!(update, ctor, "{got:#?}");
    let open = got.iter().any(|l| l.contains("open %0 "));
    assert!(open || !ctor, "{got:#?}");
    ctor
}

/// The reads go to where the first is, with one of each field that nothing reads and that is kept.
/// What is kept and read is read once.
#[test]
fn a_record_that_is_read_and_updated_is_made_again() {
    let mut p = pool();
    let (int, t) = (int_ty(&mut p), con(&mut p, 50));
    let lines = vec![
        (bind(2, int), tuple(&[1])),
        (bind(3, int), read(0, 1)),
        (bind(4, int), int_add(3, 2)),
        (bind(5, int), read(0, 2)),
        (bind(6, int), int_add(4, 5)),
        (bind(90, t), update(50, 0, &[(0, 6)])),
    ];
    let f = lines_of(t, lines);
    assert_eq!(
        moved(&p, &[], &f),
        [
            "let %2 = MakeTuple(%1)",
            "open %0 50.0(1: %3, 2: %5, 3: %91)",
            "let %4 = IntAdd(%3, give %2)",
            "let %6 = IntAdd(give %4, %5)",
            "let %90 = ctor 50.0(%6, %3, %5, %91)",
            "ret %90",
        ]
    );
    // Reads that nothing else would move are moved too.
    let lines = vec![
        (bind(2, t), call(&[1])),
        (bind(3, int), read(0, 1)),
        (bind(4, int), int_add(3, 3)),
        (bind(5, int), read(0, 2)),
        (bind(6, int), int_add(4, 5)),
        (bind(7, int), read(0, 3)),
        (bind(8, int), int_add(6, 7)),
        (bind(9, int), tuple(&[2, 8])),
        (bind(90, t), update(50, 0, &[(0, 9)])),
    ];
    assert_eq!(
        moved(&p, &[], &lines_of(t, lines))[..3],
        [
            "let %2 = call fn#0(%1)",
            "open %0 50.0(1: %3, 2: %5, 3: %7)",
            "let %4 = IntAdd(%3, %3)",
        ]
    );
    // Where its end may be seen it is updated.
    assert!(!is_made_again(&moved(&p, &[t], &f)));
}

/// It is done where the price says so: how many reads it takes for a record of so many fields, of which
/// so many are set.
#[test]
fn it_takes_so_many_reads() {
    let mut p = pool();
    let int = int_ty(&mut p);
    let never = u16::MAX;
    let least = [
        (56, 2, [2, never, never]),
        (57, 3, [2, 2, never]),
        (50, 4, [2, 1, 2]),
        (58, 7, [3, 2, 1]),
        (51, 8, [4, 3, 2]),
        (54, 9, [never, never, never]),
    ];
    for (id, all, least) in least {
        let t = con(&mut p, id);
        for (sets, least) in (1..).zip(least) {
            for reads in 0..=all {
                if sets >= all {
                    continue;
                }
                let each = (0..reads).rev();
                let each = each.map(|i| (bind(10 + u32::from(i), int), read(0, all - 1 - i)));
                let mut lines: Vec<(CoreBind, Atom)> = each.collect();
                let used: Vec<u32> = (0..reads).map(|i| 10 + u32::from(i)).collect();
                let set: Vec<(u16, u32)> = (0..sets).zip(80..).collect();
                lines.extend(set.iter().map(|(_, l)| (bind(*l, int), tuple(&used))));
                lines.push((bind(90, t), update(id, 0, &set)));
                let got = moved(&p, &[], &lines_of(t, lines));
                let goes = reads >= least;
                assert_eq!(
                    is_made_again(&got),
                    goes,
                    "{reads} reads and {sets} sets of {all}: {got:#?}"
                );
            }
        }
    }
}

/// Reads of %0, a record of four, and an update of it, with `before` in front of them, `between` in front
/// of the update and `behind` behind it.
fn around(
    t: RTy,
    int: RTy,
    before: Vec<(CoreBind, Atom)>,
    between: Vec<(CoreBind, Atom)>,
    behind: Vec<(CoreBind, Atom)>,
) -> CoreFn {
    let mut lines = before;
    lines.extend((1..4).map(|i| (bind(10 + u32::from(i), int), read(0, i))));
    lines.push((bind(20, int), tuple(&[11, 12, 13])));
    lines.extend(between);
    lines.push((bind(90, t), update(50, 0, &[(0, 20)])));
    lines.extend(behind);
    lines_of(t, lines)
}

/// What is read again or kept is not over. No field is held over a call or past a join, and nothing is done in
/// a function that has a great many locals.
#[test]
fn some_records_are_left_to_be_updated() {
    let mut p = pool();
    let (int, t) = (int_ty(&mut p), con(&mut p, 50));
    let goes = |before, between, behind| {
        is_made_again(&moved(&p, &[], &around(t, int, before, between, behind)))
    };
    let one = |id, rhs| vec![(bind(id, t), rhs)];
    assert!(goes(vec![], vec![], vec![]));
    assert!(goes(one(30, call(&[1])), vec![], vec![]));
    assert!(goes(vec![], vec![], one(30, call(&[1]))));
    assert!(goes(vec![], one(30, tuple(&[1])), vec![]));
    assert!(!goes(vec![], one(30, call(&[1])), vec![]));
    assert!(!goes(vec![], one(30, tuple(&[0])), vec![]));
    assert!(goes(one(30, tuple(&[0])), vec![], vec![]));
    assert!(!goes(vec![], vec![], one(30, tuple(&[0]))));
    for (id, done) in [(199, true), (200, false)] {
        assert_eq!(goes(one(id, tuple(&[1])), vec![], vec![]), done, "{id}");
    }
    // It is stored in itself.
    let mut own = around(t, int, vec![], vec![], vec![]);
    let set = |e: &mut CoreExpr| {
        if let CoreExpr::Let {
            rhs: Atom::Update { sets, .. },
            ..
        } = e
        {
            *sets = vec![(0, local(0))];
        }
    };
    crate::nodes::each(&mut own.body, &mut |e| set(e));
    assert!(!is_made_again(&moved(&p, &[], &own)));
    // The record comes out of a call or a join, and what is in front of those does not count.
    let first = |i: u16| (bind(40 + u32::from(i), int), read(0, i));
    let called = vec![first(1), first(2), first(3), (bind(30, t), call(&[1]))];
    let mut lines = called;
    lines.push((bind(31, int), tuple(&[41, 42, 43])));
    lines.push((bind(90, t), update(50, 0, &[(0, 31)])));
    assert!(!is_made_again(&moved(&p, &[], &lines_of(t, lines))));
    let behind = spine(
        vec![
            (bind(31, int), tuple(&[41, 42, 43])),
            (bind(90, t), update(50, 0, &[(0, 31)])),
        ],
        ret(90),
    );
    let body = join(0, vec![], jump(0, &[]), behind);
    let f = func(
        vec![bind(0, t), bind(1, t)],
        spine(vec![first(1), first(2), first(3)], body),
        t,
    );
    assert!(!is_made_again(&moved(&p, &[], &f)));
    // One of two constructors may be the other, though a case says which it is.
    let two = con(&mut p, 53);
    let ty = TypeId(53);
    let body = spine(
        vec![
            (bind(10, int), read(0, 0)),
            (bind(11, int), read(0, 1)),
            (bind(12, int), int_add(10, 11)),
            (bind(90, two), update(53, 0, &[(0, 12)])),
        ],
        ret(90),
    );
    let arms = vec![(vec![0], body), (vec![1], ret(1))];
    let cases = Cases::Variant { ty, arms };
    let f = func(
        vec![bind(0, two), bind(1, two)],
        switch_on(0, cases, None),
        two,
    );
    assert!(!is_made_again(&moved(&p, &[], &f)));
}

/// A record is not made again of what is also somewhere else then, for which there is no short way: what it is
/// set to, or a field of it that was read, is read behind it or goes to two of its fields.
#[test]
fn a_record_that_would_share_a_part_is_updated() {
    let mut p = pool();
    let (int, t) = (int_ty(&mut p), con(&mut p, 50));
    let plain = word(&mut p, 70);
    let with = |ty: RTy, set: u32, behind: &[u32]| {
        let mut lines: Vec<(CoreBind, Atom)> = (1..4)
            .map(|i| (bind(10 + u32::from(i), ty), read(0, i)))
            .collect();
        lines.push((bind(20, ty), tuple(&[11, 12, 13])));
        lines.push((bind(90, t), update(50, 0, &[(0, set)])));
        lines.push((bind(91, t), tuple(behind)));
        is_made_again(&moved(&p, &[], &lines_of(t, lines)))
    };
    assert!(with(int, 20, &[90]));
    assert!(with(t, 20, &[90]));
    for ty in [int, t] {
        assert!(!with(ty, 20, &[90, 20]), "it is read behind");
        assert!(!with(ty, 12, &[90]), "it is in two fields");
        assert!(!with(ty, 20, &[90, 13]), "a field is read behind");
    }
    // The other record is read behind too, and what has no count is in as many places as it likes.
    assert!(with(t, 1, &[90]));
    assert!(!with(t, 1, &[90, 1]));
    assert!(with(plain, 20, &[90, 20]));
    assert!(with(plain, 12, &[90, 13]));
}

/// A record that is lent is not taken apart, and one is not made again of a value that is.
#[test]
fn what_is_lent_is_not_in_a_record_that_is_made_again() {
    let mut p = pool();
    let (int, t) = (int_ty(&mut p), con(&mut p, 50));
    let lines = || {
        let mut lines: Vec<(CoreBind, Atom)> = (1..4)
            .map(|i| (bind(10 + u32::from(i), int), read(0, i)))
            .collect();
        lines.push((bind(20, int), tuple(&[11, 12, 13])));
        lines.push((bind(21, int), call(&[20])));
        lines
    };
    let of = |set: u32, lent: &[usize]| {
        // %0 is read in front of a call, and then again.
        let mut lines = lines();
        lines.extend((1..4).map(|i| (bind(30 + u32::from(i), int), read(0, i))));
        lines.push((bind(40, int), tuple(&[31, 32, 33])));
        lines.push((bind(90, t), update(50, 0, &[(0, set), (1, 40)])));
        let f = lines_of(t, lines);
        let lending = &mut Lending::new(&p, [&f].map(Ok).into_iter(), &Default::default())
            .expect("they are well made");
        let lent = lent.iter().fold(crate::Lent::NONE, |all, i| all.with(*i));
        let this = Some(Version {
            of: FuncIdx(0),
            lent,
        });
        let types = Types {
            pool: &p,
            any: ANY,
            shapes: &shapes(),
            quiet: &mut |_| Ok(true),
        };
        let calls = Calls { lending, this };
        let got = count(types, types_of(&f), &BTreeSet::new(), f.clone(), calls);
        is_made_again(&untyped(&got.expect("it is typed")))
    };
    assert!(of(21, &[]));
    assert!(of(1, &[]));
    assert!(!of(21, &[0]));
    assert!(of(21, &[1]));
    assert!(!of(1, &[1]));
}

/// `%0` is a record of four. Its first field, %2, is a list that a case takes apart, with `lines` in the
/// case.
fn list_in(t: RTy, lines: Vec<(CoreBind, Atom)>) -> CoreFn {
    let arms = vec![(vec![0], spine(lines, ret(90))), (vec![1, 2, 3], ret(1))];
    let body = field(bind(2, t), 0, 0, switch(2, arms, None));
    func(vec![bind(0, t), bind(1, t)], body, t)
}

/// What an update replaces is taken apart in front of it. The record is first, and gives up what it
/// held of that, so nothing else may hold it.
#[test]
fn what_is_replaced_is_taken_apart_as_what_nothing_holds() {
    let mut p = pool();
    let (int, list, t) = (int_ty(&mut p), con(&mut p, 0), con(&mut p, 50));
    let fields = || vec![(bind(3, int), read(2, 0)), (bind(4, list), read(2, 1))];
    let with = |more: Vec<(CoreBind, Atom)>, set: (u16, u32)| {
        let mut lines = fields();
        lines.extend(more);
        lines.push((bind(90, t), update(50, 0, &[set])));
        let mut f = list_in(t, lines);
        crate::nodes::each(&mut f.body, &mut |e| {
            crate::nodes::binds_mut(e, &mut |b| {
                if b.id == local(2) {
                    b.ty = list;
                }
            });
        });
        f
    };
    let used = || vec![(bind(5, int), tuple(&[3, 4]))];
    let f = with(used(), (0, 5));
    assert_eq!(
        moved(&p, &[], &f)[..9],
        [
            "let %2 = Field(0)(%0)",
            "switch %2",
            "  | 0.0 ->",
            "    drop %1",
            "    open %0 50.0(0: %91, 1: %92, 2: %93, 3: %94)",
            "    drop %91",
            "    open %2 0.0(0: %3, 1: %4)",
            "    let %5 = MakeTuple(%3, %4)",
            "    let %90 = ctor 50.0(%5, %92, %93, %94)",
        ]
    );
    let goes = |f: &CoreFn| is_made_again(&untyped(&quietly(&p, &[], f)));
    assert!(goes(&f));
    // It is another field that is set.
    assert!(!goes(&with(used(), (1, 5))));
    // What was taken apart is what it is set to, is kept, or is read further on.
    assert!(!goes(&with(vec![], (0, 2))));
    let kept = || vec![(bind(5, int), tuple(&[3, 4])), (bind(6, int), tuple(&[2]))];
    assert!(!goes(&with(kept(), (0, 5))));
    let mut lines = fields();
    lines.extend(used());
    lines.push((bind(90, t), update(50, 0, &[(0, 5)])));
    lines.push((bind(7, int), tuple(&[2, 90])));
    let later = list_in(t, lines);
    let got = untyped(&quietly(&p, &[], &later));
    assert!(
        got.iter().any(|l| l.contains("let %90 = update")),
        "{got:#?}"
    );
    // It is in another record, or only one field of it is read and it is not taken apart.
    let part = |of: u32, ty: RTy, reads: u16| {
        let mut lines = vec![(bind(2, ty), read(of, 0))];
        let each = (0..reads).map(|i| (bind(3 + u32::from(i), int), read(2, i)));
        lines.extend(each);
        lines.push((bind(8, int), tuple(&[3])));
        lines.push((bind(90, t), update(50, 0, &[(0, 8)])));
        lines.push((bind(91, t), tuple(&[1, 90])));
        func(vec![bind(0, t), bind(1, t)], spine(lines, ret(91)), t)
    };
    assert!(goes(&part(0, t, 2)));
    assert!(!goes(&part(1, t, 2)));
    assert!(!goes(&part(0, t, 1)));
    // A call is in between.
    let called = vec![(bind(5, int), call(&[3, 4]))];
    assert!(!goes(&with(called, (0, 5))));
    // It is read in the case too, so it is read there once and for all.
    let mut lines = vec![(bind(8, list), read(0, 0))];
    lines.extend([
        (bind(3, int), read(8, 0)),
        (bind(4, int), read(8, 1)),
        (bind(5, int), tuple(&[3, 4])),
        (bind(90, t), update(50, 0, &[(0, 5)])),
    ]);
    let one = con(&mut p, 57);
    lines[0].0.ty = one;
    let f = func(vec![bind(0, t), bind(1, t)], spine(lines, ret(90)), t);
    assert_eq!(
        moved(&p, &[], &f)[..4],
        [
            "drop %1",
            "open %0 50.0(0: %8, 1: %91, 2: %92, 3: %93)",
            "open %8 57.0(0: %3, 1: %4)",
            "let %5 = MakeTuple(%3, %4)",
        ]
    );
}
