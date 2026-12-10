//! Records that are taken apart in front of a branch.

use super::again::{int_add, update};
use super::records::{moved, quietly, read, spine, tuple, words};
use super::*;
use crate::testkit::Dice;

type Lines = Vec<(CoreBind, Atom)>;

/// The types that these tests have: an Int, a list, a record of four and what is no cell.
struct Has {
    pool: ResolvedPool,
    int: RTy,
    list: RTy,
    t: RTy,
    flag: RTy,
}

fn has() -> Has {
    let mut pool = pool();
    let (int, list, t) = (int_ty(&mut pool), con(&mut pool, 0), con(&mut pool, 50));
    let flag = word(&mut pool, 70);
    Has {
        pool,
        int,
        list,
        t,
        flag,
    }
}

impl Has {
    /// A function of a record, %0, another, %1, an Int, %2, and a flag, %3.
    fn of(&self, body: CoreExpr) -> CoreFn {
        let params = vec![
            bind(0, self.t),
            bind(1, self.t),
            bind(2, self.int),
            bind(3, self.flag),
        ];
        func(params, body, self.t)
    }

    /// The list %4 is taken apart, with `between` behind that, and what is made of it is in the place of the
    /// list in the record %8.
    fn pops(&self, between: Lines) -> Lines {
        let mut lines = vec![
            (bind(5, self.int), read(4, 0)),
            (bind(6, self.list), read(4, 1)),
        ];
        lines.extend(between);
        lines.push((bind(7, self.list), tuple(&[5, 6])));
        lines.push((bind(8, self.t), update(50, 0, &[(0, 7)])));
        lines
    }

    /// The last field is set to what it was and something, in the record %12.
    fn counts(&self) -> Lines {
        vec![
            (bind(10, self.int), read(0, 3)),
            (bind(11, self.int), int_add(10, 2)),
            (bind(12, self.t), update(50, 0, &[(3, 11)])),
        ]
    }

    fn counted(&self) -> CoreExpr {
        spine(self.counts(), ret(12))
    }

    /// The list %4 is the first field. Where it is a cell `cell` is done, and otherwise `other`.
    fn list(&self, cell: CoreExpr, other: CoreExpr) -> CoreExpr {
        let arms = vec![(vec![2], cell), (vec![0, 1, 3], other)];
        field(bind(4, self.list), 0, 0, switch(4, arms, None))
    }

    /// Whether that is done ahead of the branch.
    fn goes(&self, cell: CoreExpr, other: CoreExpr) -> bool {
        self.is_ahead(&self.of(self.list(cell, other)))
    }

    fn is_ahead(&self, f: &CoreFn) -> bool {
        ahead(&moved(&self.pool, &[], f))
    }

    /// The same when the list is taken apart and put back as in [`Self::pops`], and then there is `end`.
    fn popped(&self, between: Lines, end: CoreExpr) -> bool {
        self.goes(spine(self.pops(between), end), self.counted())
    }

    /// The same when the other way is this one.
    fn other(&self, other: CoreExpr) -> bool {
        self.goes(spine(self.pops(vec![]), ret(8)), other)
    }

    /// `f` as a function that calls itself, with those parameters lent to it.
    fn itself(&self, f: &CoreFn, lent: &[usize]) -> Vec<String> {
        let lending = &mut Lending::new(&self.pool, [f].map(Ok).into_iter(), &Default::default())
            .expect("they are well made");
        let lent = lent.iter().fold(crate::Lent::NONE, |all, i| all.with(*i));
        let this = Some(Version {
            of: FuncIdx(0),
            lent,
        });
        let types = Types {
            pool: &self.pool,
            any: ANY,
            shapes: &shapes(),
            quiet: &mut |_| Ok(true),
        };
        let calls = Calls { lending, this };
        let reached = f.body.always_reached();
        let got = count(types, types_of(f), &reached, f.clone(), calls);
        untyped(&got.expect("it is typed"))
    }
}

/// Whether the record %0 is taken apart in front of the first branch.
fn opens_first(got: &[String]) -> bool {
    let first = |what: &str| got.iter().position(|l| l.trim_start().starts_with(what));
    let branch = ["switch", "if", "probe"].into_iter().filter_map(first);
    let open = first("open %0 ");
    open.is_some() && open < branch.min()
}

/// The same of a function with one branch. Otherwise each record that is made anew there is taken apart on its
/// way, and any other is updated.
fn ahead(got: &[String]) -> bool {
    let ahead = opens_first(got);
    let count = |what: &str| got.iter().filter(|l| l.contains(what)).count();
    let alone = count("= ctor 5") <= count("open %0 ");
    assert!(ahead || alone, "{got:#?}");
    ahead
}

#[test]
fn a_record_is_taken_apart_in_front_of_a_branch() {
    let has = has();
    let f = has.of(has.list(spine(has.pops(vec![]), ret(8)), has.counted()));
    assert_eq!(
        moved(&has.pool, &[], &f),
        [
            "drop %1",
            "open %0 50.0(0: %4, 1: %13, 2: %14, 3: %15)",
            "switch %4",
            "  | 0.2 ->",
            "    drop %2",
            "    open %4 0.2(0: %5, 1: %6)",
            "    let %7 = MakeTuple(%5, %6)",
            "    let %8 = ctor 50.0(%7, %13, %14, %15)",
            "    ret %8",
            "  | 0.0, 0.1, 0.3 ->",
            "    let %11 = IntAdd(give %15, give %2)",
            "    let %12 = ctor 50.0(%4, %13, %14, %11)",
            "    ret %12",
        ]
    );
    // Where its end may be seen it is left to the ways.
    assert!(!ahead(&moved(&has.pool, &[has.t], &f)));
}

/// It is taken apart where it is first read, over lines that do not name it, for all of the branches that
/// follow. A field that no way reads is taken out too and given up.
#[test]
fn it_is_taken_apart_where_it_is_first_read() {
    let has = has();
    let switch = switch(
        4,
        vec![
            (vec![2], spine(has.pops(vec![]), ret(8))),
            (vec![0, 1, 3], has.counted()),
        ],
        None,
    );
    let sets = vec![
        (bind(30, has.int), read(0, 2)),
        (bind(31, has.int), int_add(30, 2)),
        (bind(32, has.t), update(50, 0, &[(2, 31)])),
    ];
    let lines = vec![
        (bind(20, has.int), read(0, 1)),
        (bind(21, has.int), int_add(20, 2)),
        (bind(4, has.list), read(0, 0)),
    ];
    let f = has.of(spine(lines, iff(3, switch, spine(sets, ret(32)))));
    let got = moved(&has.pool, &[], &f);
    assert_eq!(
        got[1..5],
        [
            "open %0 50.0(0: %4, 1: %20, 2: %33, 3: %34)",
            "let %21 = IntAdd(%20, %2)",
            "drop %21",
            "if %3",
        ],
        "{got:#?}"
    );
    let made = got.iter().filter(|l| l.contains("= ctor 50.0"));
    assert_eq!(made.count(), 3, "{got:#?}");
    // So it is in a function that calls, where fewer reads would be moved.
    let called = vec![(bind(40, has.t), call(&[1]))];
    let mut pops = has.pops(vec![]);
    pops.extend(called);
    let arms = vec![
        (vec![2], spine(pops, ret(8))),
        (vec![0, 1, 3], has.counted()),
    ];
    let lines = vec![
        (bind(4, has.list), read(0, 0)),
        (bind(21, has.int), int_add(2, 2)),
        (bind(22, has.t), tuple(&[21])),
    ];
    let f = has.of(spine(lines, crate::testkit::switch(4, arms, None)));
    assert_eq!(
        moved(&has.pool, &[], &f)[0],
        "open %0 50.0(0: %4, 1: %41, 2: %42, 3: %43)"
    );
    // Every way sets the last field.
    let all = |first: u16| {
        vec![
            (bind(10, has.int), read(0, 1)),
            (bind(11, has.int), int_add(10, 2)),
            (bind(12, has.t), update(50, 0, &[(first, 11), (3, 2)])),
        ]
    };
    let mut pops = has.pops(vec![]);
    pops[3].1 = update(50, 0, &[(0, 7), (3, 2)]);
    let f = has.of(has.list(spine(pops, ret(8)), spine(all(1), ret(12))));
    let got = moved(&has.pool, &[], &f);
    let at = got.iter().position(|l| l.starts_with("open %0"));
    assert_eq!(
        got[at.unwrap()..][..3],
        [
            "open %0 50.0(0: %4, 1: %13, 2: %14, 3: %15)",
            "drop %15",
            "switch %4",
        ]
    );
}

/// The record has to be over on every way: it is updated or not read any more, and nothing is
/// called in front of that.
#[test]
fn it_has_to_be_over_on_every_way() {
    let has = has();
    let calls = |l: u32| vec![(bind(40, has.t), call(&[l]))];
    let one = |rhs: Atom| vec![(bind(40, has.t), rhs)];
    let then = |lines: Lines| spine(lines, ret(8));
    assert!(has.popped(vec![], ret(8)));
    // What is called.
    assert!(!has.popped(calls(1), ret(8)));
    assert!(has.popped(one(tuple(&[1])), ret(8)));
    assert!(has.popped(vec![], then(calls(1))));
    let parts = CoreExpr::LetParts {
        binds: vec![bind(40, has.t), bind(41, has.t)],
        callee: Callee::Known(FuncIdx(0)),
        args: vec![local(1)],
        body: Box::new(has.counted()),
    };
    let f = has.of(has.list(spine(has.pops(vec![]), ret(8)), parts));
    assert!(!ahead(&untyped(&quietly(&has.pool, &[], &f))));
    // It is kept.
    assert!(!has.popped(one(tuple(&[0])), ret(8)));
    assert!(!has.popped(calls(0), ret(8)));
    assert!(!has.other(ret(0)));
    assert!(!has.other(tail_call(Callee::Self_, &[0, 1, 2, 3])));
    assert!(!has.other(spine(has.counts(), ret(0))));
    assert!(!has.other(spine(one(tuple(&[0])), ret(40))));
    let reads = || {
        vec![
            (bind(10, has.int), read(0, 3)),
            (bind(13, has.int), read(0, 2)),
        ]
    };
    let mut kept = reads();
    assert!(has.other(spine(kept.clone(), ret(1))));
    kept.extend(one(tuple(&[0])));
    assert!(!has.other(spine(kept, ret(1))));
    let mut own = has.pops(vec![]);
    own[3].1 = update(50, 0, &[(0, 0)]);
    assert!(!has.goes(spine(own, ret(8)), has.counted()));
    // It is read behind the update.
    assert!(!has.popped(vec![], then(vec![(bind(40, has.int), read(0, 1))])));
    // A way that stops the run is none.
    assert!(has.other(CoreExpr::NoArm));
    // A probe is of it.
    let asks = |l: u32| {
        let lines = |id: u32| {
            let mut lines = has.counts();
            lines.iter_mut().for_each(|(b, _)| b.id.0 += id);
            lines[1].1 = int_add(10 + id, 2);
            lines[2].1 = update(50, 0, &[(3, 11 + id)]);
            spine(lines, ret(12 + id))
        };
        probe(ProbeOp::MapGet, &[l, 2], None, lines(0), lines(50))
    };
    assert!(has.other(asks(1)));
    assert!(!has.other(asks(0)));
}

/// What is in front of a call or a join that it is read behind is too far up, and so is what is not in
/// front of the branch at all.
#[test]
fn it_is_read_straight_in_front_of_the_branch() {
    let has = has();
    let branch = || {
        let CoreExpr::Let { body, .. } = has.list(spine(has.pops(vec![]), ret(8)), has.counted())
        else {
            unreachable!("it reads the list");
        };
        *body
    };
    let first = || (bind(4, has.list), read(0, 0));
    let goes = |lines: Lines| has.is_ahead(&has.of(spine(lines, branch())));
    assert!(goes(vec![first()]));
    assert!(goes(vec![first(), (bind(40, has.t), tuple(&[1]))]));
    assert!(goes(vec![(bind(40, has.t), call(&[1])), first()]));
    assert!(goes(vec![(bind(40, has.t), tuple(&[0])), first()]));
    assert!(!goes(vec![first(), (bind(40, has.t), call(&[1]))]));
    assert!(!goes(vec![first(), (bind(40, has.t), tuple(&[0]))]));
    let joined = has.of(spine(
        vec![first()],
        join(0, vec![], jump(0, &[]), branch()),
    ));
    assert!(!has.is_ahead(&joined));
    // A function of very many locals is left alone.
    for (id, done) in [(199, true), (200, false)] {
        let lines = vec![(bind(id, has.t), tuple(&[1])), first()];
        assert_eq!(goes(lines), done, "{id}");
    }
}

/// A record goes on behind a join that reads it, and not behind another. It is taken apart over a join on a way
/// that every way through its body comes to, that calls nothing and that does not read it.
#[test]
fn a_join_may_stand_in_the_way() {
    let has = has();
    let list = |end: &dyn Fn(u32) -> CoreExpr| {
        has.list(
            spine(has.pops(vec![]), end(8)),
            spine(has.counts(), end(12)),
        )
    };
    let behind = |lines: Lines| {
        let body = list(&|l| jump(0, &[l]));
        let f = has.of(join(0, vec![bind(50, has.t)], body, spine(lines, ret(50))));
        has.is_ahead(&f)
    };
    assert!(behind(vec![]));
    assert!(!behind(vec![(bind(51, has.int), read(0, 1))]));
    // The body may go past the join, so what is behind it is not on every way.
    let past = |lines: Lines| {
        let body = iff(3, ret(1), list(&|l| jump(0, &[l])));
        let f = has.of(join(0, vec![bind(50, has.t)], body, spine(lines, ret(50))));
        let got = moved(&has.pool, &[], &f);
        let opened = got.iter().any(|l| l.contains("open %0 "));
        assert_ne!(
            opened,
            got.iter().any(|l| l.contains("= update")),
            "{got:#?}"
        );
        opened
    };
    assert!(past(vec![]));
    assert!(!past(vec![(bind(51, has.int), read(0, 1))]));
    let with = |body: CoreExpr| {
        let other = join(0, vec![bind(50, has.t)], body, has.counted());
        has.other(other)
    };
    let makes = |rhs: Atom| bound(bind(51, has.t), rhs, jump(0, &[51]));
    assert!(with(makes(tuple(&[1]))));
    assert!(!with(makes(tuple(&[0]))));
    assert!(!with(makes(read(0, 1))));
    assert!(!with(makes(call(&[1]))));
    assert!(!with(iff(3, makes(tuple(&[1])), ret(1))));
    // What a body keeps is kept, and what it names is not over.
    let over = |named: u32| {
        let reads = vec![
            (bind(10, has.int), read(0, 3)),
            (bind(13, has.int), read(0, 2)),
        ];
        let body = makes(tuple(&[named]));
        let joined = join(0, vec![bind(50, has.t)], body, ret(1));
        has.other(spine(reads, joined))
    };
    assert!(over(1));
    assert!(!over(0));
    let sets = |named: u32| {
        let field = (bind(13, has.int), read(0, 2));
        let body = makes(tuple(&[named]));
        let joined = join(0, vec![bind(50, has.t)], body, has.counted());
        has.other(spine(vec![field], joined))
    };
    assert!(sets(2));
    assert!(!sets(13));
    let parts = |named: u32| {
        let mut lines = has.pops(vec![]);
        let rest = spine(lines.split_off(2), ret(8));
        let body = makes(tuple(&[named]));
        let joined = join(0, vec![bind(50, has.t)], body, rest);
        has.goes(spine(lines, joined), has.counted())
    };
    assert!(parts(1));
    assert!(!parts(4));
}

/// It is not made again of what is also somewhere else then, for which a backend has no short way.
#[test]
fn what_shares_a_part_is_not_made_again() {
    let has = has();
    let then = |of: &[u32]| spine(vec![(bind(40, has.t), tuple(of))], ret(40));
    // %9 is a field that is kept, and %7 is what the first field is set to.
    let of = |ty: RTy, front: &[u32], behind: &[u32]| {
        let mut between = vec![(bind(9, ty), read(0, 1))];
        between.push((bind(41, has.t), tuple(front)));
        has.popped(between, then(behind))
    };
    assert!(of(has.int, &[1], &[8]));
    assert!(!of(has.int, &[1], &[8, 7]), "it is set to it");
    assert!(!of(has.int, &[1], &[8, 9]), "it is read behind");
    assert!(!of(has.int, &[9], &[8]), "it is kept in front");
    assert!(of(has.flag, &[9], &[8, 9]), "it has no count");
    assert!(of(has.int, &[2], &[8]), "it is no field");
    // The same for what was read in front of the branch, when it is not what is set.
    let kept = |of: &[u32]| {
        let mut lines = has.counts();
        lines.push((bind(40, has.t), tuple(of)));
        has.other(spine(lines, ret(40)))
    };
    assert!(kept(&[12]));
    assert!(!kept(&[12, 4]));
    // What is lent has to be shared, and what is lent itself is not taken apart.
    let sets = vec![
        (bind(10, has.int), read(0, 3)),
        (bind(13, has.int), read(0, 2)),
        (bind(14, has.int), int_add(10, 13)),
        (bind(12, has.t), update(50, 0, &[(2, 14), (3, 1)])),
    ];
    let f = has.of(has.list(spine(has.pops(vec![]), ret(8)), spine(sets, ret(12))));
    assert!(ahead(&has.itself(&f, &[])));
    assert!(!ahead(&has.itself(&f, &[1])));
    assert!(!ahead(&has.itself(&f, &[0])));
}

/// A record of `all` fields, of which the first is read in front of a branch. On each way so many of its last fields
/// are read, and so many of its first are set or, with none, it is given up.
fn branch_of(has: &Has, id: i32, t: RTy, all: u16, ways: [(u16, u16); 2]) -> CoreFn {
    let ways = [20, 50].into_iter().zip(ways);
    let ways = ways.map(|(ids, (reads, sets))| {
        let used: Vec<u32> = (0..u32::from(reads)).map(|i| ids + i).collect();
        let each = used.iter().zip((0..all).rev());
        let mut lines: Lines = each.map(|(l, i)| (bind(*l, has.int), read(0, i))).collect();
        let sum = Atom::prim(PrimOp::IntAdd, used.into_iter().map(local).collect());
        let set: Vec<(u16, u32)> = (0..sets).zip(ids + 10..).collect();
        lines.extend(set.iter().map(|(_, l)| (bind(*l, has.int), sum.clone())));
        lines.push(match sets {
            0 => (bind(ids + 20, t), sum),
            _ => (bind(ids + 20, t), update(id, 0, &set)),
        });
        spine(lines, ret(ids + 20))
    });
    let ways: Vec<CoreExpr> = ways.collect();
    let [then, els] = ways.try_into().expect("there are two");
    let body = field(bind(4, has.flag), 0, 0, iff(4, then, els));
    func(vec![bind(0, t)], body, t)
}

/// How many reads it takes on each of two ways that set one, two or three fields, and on a way that gives the
/// record up.
#[test]
fn no_way_is_dearer() {
    let mut has = has();
    let goes_for: [(i32, u16, [&[u16]; 3], u16); 6] = [
        (56, 2, [&[], &[], &[]], 1),
        (57, 3, [&[1], &[], &[]], 1),
        (50, 4, [&[1, 2], &[1], &[]], 2),
        (58, 7, [&[2, 3, 4, 5], &[2, 3, 4], &[]], 4),
        (51, 8, [&[3, 4, 5, 6], &[2, 3, 4, 5], &[1]], 4),
        (54, 9, [&[], &[], &[]], u16::MAX),
    ];
    for (id, all, updated, dropped) in goes_for {
        let t = con(&mut has.pool, id);
        for (sets, goes_for) in (1..).zip(updated) {
            for reads in 0..all - sets.min(all) {
                let f = branch_of(&has, id, t, all, [(reads, sets); 2]);
                let goes = goes_for.contains(&reads);
                assert_eq!(has.is_ahead(&f), goes, "{reads} and {sets} of {all}\n{f}");
            }
        }
        // One way has all the reads that it can have.
        let way = (all - 1, 1);
        for reads in 0..all {
            let f = branch_of(&has, id, t, all, [way, (reads, 0)]);
            let goes = has.is_ahead(&f);
            assert_eq!(goes, reads >= dropped, "{reads} of {all}\n{f}");
        }
        // Nothing is gained when no way updates it.
        let f = branch_of(&has, id, t, all, [(all - 1, 0); 2]);
        assert!(!has.is_ahead(&f), "{f}");
    }
    // One of two constructors may be the other.
    let two = con(&mut has.pool, 53);
    let f = branch_of(&has, 53, two, 2, [(1, 1); 2]);
    assert!(!has.is_ahead(&f));
}

/// What a case takes apart and the record holds too is what it is for, when it is over there and the
/// record is updated in its place.
#[test]
fn what_it_is_for_is_what_a_way_takes_apart() {
    let mut has = has();
    let three = con(&mut has.pool, 57);
    let pops = |change: &dyn Fn(&mut Lines)| {
        let mut lines = has.pops(vec![]);
        change(&mut lines);
        has.goes(spine(lines, ret(8)), has.counted())
    };
    assert!(pops(&|_| {}));
    // It is worth giving up three other fields that are set.
    assert!(pops(&|lines| {
        lines.insert(3, (bind(23, has.int), int_add(2, 2)));
        lines[4].1 = update(50, 0, &[(0, 7), (1, 1), (2, 2), (3, 23)]);
    }));
    // Another field is set, or what was taken apart is kept or set again.
    assert!(!pops(&|lines| lines[3].1 = update(50, 0, &[(1, 7)])));
    assert!(!pops(&|lines| lines[2].1 = tuple(&[4, 5])));
    assert!(!pops(&|lines| lines[3].1 = update(50, 0, &[(0, 4)])));
    assert!(!has.popped(vec![], spine(vec![(bind(40, has.t), tuple(&[4]))], ret(8))));
    // Nothing of it is read.
    assert!(!pops(&|lines| {
        lines[2].1 = tuple(&[2]);
        lines.drain(..2);
    }));
    // What is taken apart may be a record, when enough of it is read.
    for (n, goes) in [(1, false), (2, true)] {
        let mut lines: Lines = (0..n)
            .map(|i| (bind(20 + u32::from(i), has.int), read(4, i)))
            .collect();
        lines.push((bind(7, has.list), tuple(&[20])));
        lines.push((bind(8, has.t), update(50, 0, &[(0, 7)])));
        let branch = iff(3, spine(lines, ret(8)), has.counted());
        let f = has.of(field(bind(4, three), 0, 0, branch));
        assert_eq!(has.is_ahead(&f), goes, "{n}");
    }
    // The record may be put together again with no update. What is taken apart is so in front of the last read of
    // the record then.
    let made = |first: bool| {
        let parts = has.pops(vec![]);
        let reads = (1..4).map(|i| (bind(20 + u32::from(i), has.int), read(0, i)));
        let mut lines: Lines = reads.collect();
        let at = if first { 0 } else { 3 };
        lines.splice(at..at, parts[..3].to_vec());
        lines.push((bind(8, has.t), tuple(&[7, 21, 22, 23])));
        has.goes(spine(lines, ret(8)), has.counted())
    };
    assert!(made(true));
    assert!(made(false), "the other way is an update");
    let drops = |first: bool| {
        let parts = has.pops(vec![]);
        let reads = (1..4).map(|i| (bind(20 + u32::from(i), has.int), read(0, i)));
        let mut lines: Lines = reads.collect();
        let at = if first { 0 } else { 3 };
        lines.splice(at..at, parts[..3].to_vec());
        lines.push((bind(8, has.t), tuple(&[7, 21, 22, 23])));
        has.goes(spine(lines, ret(8)), CoreExpr::NoArm)
    };
    assert!(drops(true));
    assert!(!drops(false));
}

/// An array that a probe cuts is copied when the record holds it too.
#[test]
fn an_array_is_cut_as_what_nothing_holds() {
    let has = has();
    let of = |op: ProbeOp, arg: u32, set: (u16, u32), behind: &[u32]| {
        let hit = spine(
            vec![
                (bind(8, has.t), update(50, 0, &[set])),
                (bind(40, has.t), tuple(behind)),
            ],
            ret(40),
        );
        let binds = vec![Some(bind(20, has.int)), Some(bind(21, has.list))];
        let n = if op == ProbeOp::ArrayUncons { 1 } else { 2 };
        let asks = CoreExpr::Probe {
            op,
            args: [arg, 2].into_iter().take(n).map(local).collect(),
            binds: binds.into_iter().take(3 - n).collect(),
            hit: Box::new(hit),
            miss: Box::new(has.counted()),
        };
        has.is_ahead(&has.of(field(bind(4, has.list), 0, 0, asks)))
    };
    let cut = ProbeOp::ArrayUncons;
    assert!(of(cut, 4, (0, 21), &[8, 20]));
    assert!(!of(cut, 1, (0, 21), &[8, 20]), "it is another");
    assert!(!of(cut, 4, (1, 21), &[8, 20]), "it is not replaced");
    assert!(!of(cut, 4, (0, 21), &[8, 20, 4]), "it is read again");
    assert!(!of(cut, 4, (0, 4), &[8, 20, 21]), "it is put back");
    assert!(!of(ProbeOp::ArrayGet, 4, (0, 20), &[8]), "it is looked at");
    // The record is put together again with no update.
    let made = |cut: bool, of: u32| {
        let reads = (1..4).map(|i| (bind(20 + u32::from(i), has.int), read(0, i)));
        let mut lines: Lines = reads.collect();
        lines.push((bind(30, has.t), tuple(&[25, 21, 22, 23])));
        let hit = Box::new(spine(lines, ret(30)));
        let miss = Box::new(CoreExpr::NoArm);
        let binds = vec![None, Some(bind(25, has.list))];
        let probe = match cut {
            true => CoreExpr::Probe {
                op: ProbeOp::ArrayUncons,
                args: vec![local(of)],
                binds,
                hit,
                miss,
            },
            false => CoreExpr::Probe {
                op: ProbeOp::ArrayGet,
                args: vec![local(4), local(2)],
                binds: vec![Some(bind(25, has.list))],
                hit,
                miss,
            },
        };
        has.is_ahead(&has.of(field(bind(4, has.list), 0, 0, probe)))
    };
    assert!(made(true, 4));
    assert!(!made(true, 1));
    assert!(!made(false, 4));
    // A turn that cuts one is worth a way out that gives up every field.
    let cuts = |op: ProbeOp, args: &[u32]| {
        let next = tail_call(Callee::Self_, &[8, 1, 2, 3]);
        let hit = bound(bind(8, has.t), update(50, 0, &[(0, 21)]), next);
        let found = bind(21, has.list);
        let binds = match op == ProbeOp::ArrayUncons {
            true => vec![None, Some(found)],
            false => vec![Some(found)],
        };
        let args = args.iter().copied().map(local).collect();
        let asks = CoreExpr::Probe {
            op,
            args,
            binds,
            hit: Box::new(hit),
            miss: Box::new(ret(1)),
        };
        let f = has.of(field(bind(4, has.list), 0, 0, asks));
        ahead(&has.itself(&f, &[]))
    };
    assert!(cuts(ProbeOp::ArrayUncons, &[4]));
    assert!(!cuts(ProbeOp::ArrayGet, &[4, 2]));
}

/// A way out of a loop may be dearer by what one turn is cheaper.
#[test]
fn a_way_out_of_a_loop_may_be_dearer() {
    let has = has();
    let of = |turn: CoreExpr, out: CoreExpr| {
        let f = has.of(has.list(turn, out));
        ahead(&has.itself(&f, &[]))
    };
    let pops = |end| spine(has.pops(vec![]), end);
    let turn = || tail_call(Callee::Self_, &[8, 1, 2, 3]);
    let reads = |n: u16| {
        let each = (1..=n).map(|i| (bind(20 + u32::from(i), has.int), read(0, i)));
        let mut lines: Lines = each.collect();
        lines.push((bind(30, has.t), tuple(&[2])));
        lines.extend((1..=n).map(|i| {
            let l = 20 + u32::from(i);
            (bind(30 + u32::from(i), has.t), tuple(&[l]))
        }));
        lines
    };
    for (n, round, straight) in [(0, false, false), (1, true, false), (2, true, true)] {
        let out = || spine(reads(n), ret(1));
        assert_eq!(of(pops(turn()), out()), round, "{n}");
        assert_eq!(of(pops(ret(8)), out()), straight, "{n}");
        let known = tail_call(Callee::Known(FuncIdx(0)), &[8, 1, 2, 3]);
        assert_eq!(of(pops(known), out()), round, "{n}");
        let another = tail_call(Callee::Known(FuncIdx(7)), &[8, 1, 2, 3]);
        assert_eq!(of(pops(another), out()), straight, "{n}");
        // One that goes round may not.
        let again = spine(reads(n), tail_call(Callee::Self_, &[1, 1, 2, 3]));
        assert_eq!(of(pops(turn()), again), straight, "{n}");
    }
    // Neither may one that updates it.
    let sets = vec![(bind(40, has.t), update(50, 0, &[(3, 2)]))];
    assert!(!of(pops(turn()), spine(sets, ret(40))));
}

/// What a local stands for on one way.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Term {
    Is(String),
    Made(Vec<Term>),
}

impl Term {
    fn part(&self, i: usize) -> Term {
        match self {
            Term::Is(of) => Term::Is(format!("{of}.{i}")),
            Term::Made(parts) => parts[i].clone(),
        }
    }
}

type Joins<'e> = BTreeMap<JoinId, (&'e [CoreBind], &'e Expr)>;

/// What every way through `e` does: which way it is, each call, and what it ends in.
fn done<'e>(
    mut e: &'e Expr,
    mut env: BTreeMap<LocalId, Term>,
    mut joins: Joins<'e>,
    mut so_far: String,
    all: &mut Vec<String>,
) {
    loop {
        let is = |x: &Use| env[&x.local].clone();
        let each = |xs: &[Use]| xs.iter().map(is).collect::<Vec<Term>>();
        match e {
            CoreExpr::Let { bind, rhs, body } => {
                let term = match rhs {
                    Atom::Local(x) => is(x),
                    Atom::PrimOp {
                        op: PrimOp::Field(i),
                        args,
                    } => is(&args[0]).part(usize::from(*i)),
                    Atom::Ctor { fields, .. } => Term::Made(each(fields)),
                    Atom::Update {
                        base,
                        variant,
                        sets,
                    } => {
                        let n = fields(variant.type_id)[0];
                        let mut parts: Vec<Term> = (0..n).map(|i| is(base).part(i)).collect();
                        sets.iter()
                            .for_each(|(i, x)| parts[usize::from(*i)] = is(x));
                        Term::Made(parts)
                    }
                    Atom::PrimOp { args, .. } | Atom::Call { args, .. } => {
                        let what = format!("{}{:?}", bind.id, each(args));
                        if matches!(rhs, Atom::Call { .. }) {
                            so_far += &format!(" call {what}");
                        }
                        Term::Is(what)
                    }
                    rhs => unreachable!("none is made: {rhs}"),
                };
                env.insert(bind.id, term);
                e = body;
            }
            CoreExpr::Open {
                cell, fields, body, ..
            } => {
                let cell = env[cell].clone();
                for (i, b) in fields {
                    env.insert(b.id, cell.part(usize::from(*i)));
                }
                e = body;
            }
            CoreExpr::Drop { body, .. } => e = body,
            CoreExpr::Join {
                id,
                params,
                cont,
                body,
            } => {
                joins.insert(*id, (params, cont));
                e = body;
            }
            CoreExpr::Jump { to, args } => {
                let (params, cont) = joins[to];
                let args = each(args);
                env.extend(params.iter().map(|p| p.id).zip(args));
                e = cont;
            }
            CoreExpr::If { then, els, .. } => {
                for (i, e) in [then, els].into_iter().enumerate() {
                    let so_far = format!("{so_far} {i}");
                    done(e, env.clone(), joins.clone(), so_far, all);
                }
                return;
            }
            CoreExpr::Switch {
                scrut,
                cases,
                default,
            } => {
                so_far += &format!(" of {:?}", is(scrut));
                for (i, e) in cases
                    .arms()
                    .into_iter()
                    .chain(default.as_deref())
                    .enumerate()
                {
                    let so_far = format!("{so_far} {i}");
                    done(e, env.clone(), joins.clone(), so_far, all);
                }
                return;
            }
            CoreExpr::Probe {
                args,
                binds,
                hit,
                miss,
                ..
            } => {
                let asked = format!("{:?}", each(args));
                let mut found = env.clone();
                for (i, b) in binds.iter().enumerate() {
                    let found_there = Term::Is(format!("found {i} {asked}"));
                    found.extend(b.map(|b| (b.id, found_there)));
                }
                let hits = format!("{so_far} hit {asked}");
                done(hit, found, joins.clone(), hits, all);
                so_far += &format!(" miss {asked}");
                e = miss;
            }
            CoreExpr::Ret(x) => {
                all.push(format!("{so_far} ret {:?}", is(x)));
                return;
            }
            CoreExpr::TailCall { args, .. } => {
                all.push(format!("{so_far} goes {:?}", each(args)));
                return;
            }
            CoreExpr::NoArm => return all.push(format!("{so_far} stops")),
            CoreExpr::LetParts { .. } | CoreExpr::SetGlobal { .. } | CoreExpr::RetParts(_) => {
                unreachable!("none is made")
            }
        }
    }
}

/// How many locals are held while each call of `e` runs, by what it binds. `names` is what is named behind
/// the joins that `e` is in.
fn held(e: &Expr, bound: &BTreeSet<String>, names: &BTreeSet<String>) -> BTreeMap<LocalId, usize> {
    let named = |e: &Expr| {
        let lines: Vec<String> = e.to_string().lines().map(str::to_string).collect();
        let mut named = words(&lines);
        named.extend(names.iter().cloned());
        named
    };
    let with = |more: &[CoreBind]| {
        let mut bound = bound.clone();
        bound.extend(more.iter().map(|b| b.id.to_string()));
        bound
    };
    match e {
        CoreExpr::Let { bind, rhs, body } => {
            let mut all = held(body, &with(&[*bind]), names);
            if matches!(rhs, Atom::Call { .. }) {
                all.insert(bind.id, bound.intersection(&named(body)).count());
            }
            all
        }
        CoreExpr::Open { fields, body, .. } => {
            let binds: Vec<CoreBind> = fields.iter().map(|(_, b)| *b).collect();
            held(body, &with(&binds), names)
        }
        CoreExpr::Drop { body, .. } => held(body, bound, names),
        CoreExpr::Join {
            params, cont, body, ..
        } => {
            let mut all = held(cont, &with(params), names);
            all.extend(held(body, bound, &named(cont)));
            all
        }
        CoreExpr::If { then, els, .. } => {
            let mut all = held(then, bound, names);
            all.extend(held(els, bound, names));
            all
        }
        CoreExpr::Probe {
            binds, hit, miss, ..
        } => {
            let found: Vec<CoreBind> = binds.iter().copied().flatten().collect();
            let mut all = held(hit, &with(&found), names);
            all.extend(held(miss, bound, names));
            all
        }
        CoreExpr::Switch { cases, default, .. } => {
            let arms = cases.arms().into_iter().chain(default.as_deref());
            arms.flat_map(|arm| held(arm, bound, names)).collect()
        }
        CoreExpr::Ret(_)
        | CoreExpr::RetParts(_)
        | CoreExpr::TailCall { .. }
        | CoreExpr::Jump { .. }
        | CoreExpr::LetParts { .. }
        | CoreExpr::SetGlobal { .. }
        | CoreExpr::NoArm => BTreeMap::new(),
    }
}

/// Makes a function of records and branches at random.
struct Maker<'h> {
    has: &'h Has,
    dice: Dice,
    next: u32,
    joins: u32,
    /// The records, with how many fields each has.
    records: Vec<(RTy, i32, u16)>,
}

impl Maker<'_> {
    fn bind(&mut self, ty: RTy) -> CoreBind {
        self.next += 1;
        bind(self.next, ty)
    }

    fn of(&mut self, scope: &[CoreBind], is: impl Fn(RTy) -> bool) -> Option<u32> {
        let fit: Vec<u32> = scope.iter().filter(|b| is(b.ty)).map(|b| b.id.0).collect();
        // What was bound last is named the most.
        let last = fit.len().saturating_sub(4);
        match fit.is_empty() {
            true => None,
            false if self.dice.one_in(3) => Some(*self.dice.pick(&fit)),
            false => Some(*self.dice.pick(&fit[last..])),
        }
    }

    /// The type of a field of a record, which is the same each time.
    fn field(&self, id: i32, i: u16) -> RTy {
        match (id + i32::from(i)) % 4 {
            0 => self.has.list,
            1 => self.has.flag,
            2 => self.records[0].0,
            _ => self.has.int,
        }
    }

    fn line(&mut self, scope: &[CoreBind], mut record: u32) -> (CoreBind, Atom) {
        if self.dice.one_in(4) {
            let records = self.records.clone();
            let is = |ty| records.iter().any(|(t, ..)| *t == ty);
            record = self.of(scope, is).unwrap_or(record);
        }
        let ty = scope.iter().find(|b| b.id.0 == record).map(|b| b.ty);
        let found = self.records.iter().find(|(t, ..)| Some(*t) == ty);
        let (t, id, n) = *found.expect("it is a record");
        let i = u16::try_from(self.dice.below(usize::from(n))).unwrap();
        let part = self.field(id, i);
        match self.dice.below(16) {
            0..10 => (self.bind(part), read(record, i)),
            10..13 => {
                let to = self.of(scope, |ty| ty == part);
                match to {
                    Some(to) => (self.bind(t), update(id, record, &[(i, to)])),
                    None => (self.bind(part), read(record, i)),
                }
            }
            13 => {
                let int = self.has.int;
                let a = self.of(scope, |ty| ty == int).unwrap_or(2);
                (self.bind(int), int_add(a, 2))
            }
            14 => {
                let any = self.of(scope, |_| true).unwrap_or(0);
                (self.bind(self.has.list), tuple(&[any]))
            }
            _ => {
                let any = self.of(scope, |_| true).unwrap_or(0);
                (self.bind(self.has.int), call(&[any]))
            }
        }
    }

    fn expr(
        &mut self,
        size: usize,
        scope: &[CoreBind],
        record: u32,
        joins: &[(u32, RTy)],
    ) -> CoreExpr {
        let mut scope = scope.to_vec();
        let mut lines = Lines::new();
        for _ in 0..self.dice.below(5) {
            let line = self.line(&scope, record);
            scope.push(line.0);
            lines.push(line);
        }
        let end = self.end(size, &scope, record, joins);
        spine(lines, end)
    }

    fn end(
        &mut self,
        size: usize,
        scope: &[CoreBind],
        record: u32,
        joins: &[(u32, RTy)],
    ) -> CoreExpr {
        let has = self.has;
        if size == 0 {
            if !joins.is_empty() && !self.dice.one_in(4) {
                let (to, ty) = *self.dice.pick(joins);
                if let Some(arg) = self.of(scope, |t| t == ty) {
                    return jump(to, &[arg]);
                }
            }
            let t = has.t;
            // Mostly the record is updated.
            let i = u16::try_from(self.dice.below(4)).unwrap();
            let part = self.field(50, i);
            if let Some(to) = self.of(scope, |ty| ty == part)
                && !self.dice.one_in(4)
            {
                let new = self.bind(t);
                let set = update(50, record, &[(i, to)]);
                return bound(new, set, ret(new.id.0));
            }
            let last = self.of(scope, |ty| ty == t).unwrap_or(1);
            return match self.dice.one_in(4) {
                true => tail_call(Callee::Self_, &[last, 1, 2, 3]),
                false => ret(last),
            };
        }
        let half = size - 1;
        match self.dice.below(6) {
            0 => iff(
                3,
                self.expr(half, scope, record, joins),
                self.expr(half, scope, record, joins),
            ),
            1..4 => {
                let Some(on) = self.of(scope, |ty| ty == has.list) else {
                    return self.end(0, scope, record, joins);
                };
                let parts = [self.bind(has.int), self.bind(has.list)];
                let inner = [scope, &parts].concat();
                let cell = self.expr(half, &inner, record, joins);
                let reads = parts.into_iter().zip([read(on, 0), read(on, 1)]);
                let cell = spine(reads.collect(), cell);
                let other = match self.dice.one_in(8) {
                    true => CoreExpr::NoArm,
                    false => self.expr(half, scope, record, joins),
                };
                switch(on, vec![(vec![2], cell), (vec![0, 1, 3], other)], None)
            }
            4 => {
                let Some(on) = self.of(scope, |ty| ty == has.list) else {
                    return self.end(0, scope, record, joins);
                };
                let parts = [self.bind(has.int), self.bind(has.list)];
                let inner = [scope, &parts].concat();
                CoreExpr::Probe {
                    op: ProbeOp::ArrayUncons,
                    args: vec![local(on)],
                    binds: parts.map(Some).to_vec(),
                    hit: Box::new(self.expr(half, &inner, record, joins)),
                    miss: Box::new(self.expr(half, scope, record, joins)),
                }
            }
            _ => {
                self.joins += 1;
                let id = self.joins;
                let param = self.bind(has.t);
                let inner = [joins, &[(id, has.t)]].concat();
                let body = self.expr(half, scope, record, &inner);
                let behind = [scope, &[param]].concat();
                let cont = self.expr(half / 2, &behind, record, joins);
                join(id, vec![param], body, cont)
            }
        }
    }
}

/// Over functions made at random, both checkers pass what the pass makes, each way calls and gives what it did, and
/// no frame holds more while it calls.
#[test]
fn every_way_does_what_it_did() {
    let mut has = has();
    let mut records = vec![(has.t, 50, 4)];
    for (id, n) in [(56, 2), (57, 3), (58, 7)] {
        records.push((con(&mut has.pool, id), id, n));
    }
    let all: Vec<RTy> = records.iter().map(|(t, ..)| *t).collect();
    let [mut found, mut of_calls] = [0usize; 2];
    for seed in 0..12_000 {
        let mut maker = Maker {
            has: &has,
            dice: Dice(seed),
            next: 3,
            joins: 0,
            records: records.clone(),
        };
        let params = has.of(ret(0)).params;
        let size = 1 + maker.dice.below(3);
        let first = u16::try_from(maker.dice.below(4)).unwrap();
        // It starts with a read, so there is something to find.
        let part = maker.field(50, first);
        let read_first = maker.bind(part);
        let scope = [&params[..], &[read_first]].concat();
        let body = maker.expr(size, &scope, 0, &[]);
        let f = has.of(spine(vec![(read_first, read(0, first))], body));
        // What is behind a join that nothing jumps to is no way.
        let text = f.body.to_string();
        let is_come_to = |id: u32| text.contains(&format!("jump {}(", JoinId(id)));
        if !(1..=maker.joins).all(is_come_to) {
            continue;
        }
        let loud = quietly(&has.pool, &all, &f);
        let quiet = quietly(&has.pool, &[], &f);
        let got = moved(&has.pool, &[], &f);
        let ways = |f: &CoreFn<Counted>| {
            let is = |p: &CoreBind| (p.id, Term::Is(p.id.to_string()));
            let env = f.params.iter().map(is).collect();
            let mut all = Vec::new();
            done(&f.body, env, BTreeMap::new(), String::new(), &mut all);
            all
        };
        assert_eq!(ways(&loud), ways(&quiet), "{seed}\n{loud}\n{quiet}");
        let held = |f: &CoreFn<Counted>| {
            let params = f.params.iter().map(|p| p.id.to_string()).collect();
            held(&f.body, &params, &BTreeSet::new())
        };
        let (was, is) = (held(&loud), held(&quiet));
        for (call, n) in &is {
            assert!(was.get(call) >= Some(n), "{seed} {call}\n{loud}\n{quiet}");
        }
        if opens_first(&got) {
            found += 1;
            of_calls += usize::from(!is.is_empty());
        }
    }
    assert!(found > 200 && of_calls > 15, "{found} {of_calls}");
}
