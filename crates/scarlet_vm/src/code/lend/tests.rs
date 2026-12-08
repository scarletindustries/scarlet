use scarlet_ir::core_ir::GlobalSlot;

use super::super::ins::{Arg, FieldAt, Taken};
use super::super::tests::{draft, of};
use super::*;

fn field(dst: u32, src: u32) -> Ins<VReg> {
    Ins::Field {
        dst: Dst(VReg(dst)),
        src: Src(VReg(src)),
        at: FieldAt::new(0),
    }
}

fn global(dst: u32) -> Ins<VReg> {
    Ins::GetGlobal {
        dst: Dst(VReg(dst)),
        slot: GlobalSlot(0),
    }
}

/// The values that `draft` reads without a reference.
fn lent(draft: &Draft) -> Vec<u32> {
    let lent = draft.steps.iter().filter_map(|step| match step {
        Step::Ins(Ins::FieldLent { dst, .. } | Ins::GetGlobalLent { dst, .. }) => Some(dst.0.0),
        _ => None,
    });
    lent.collect()
}

/// The values that `draft` drops, in order.
fn dropped(draft: &Draft) -> Vec<u32> {
    let dropped = draft.steps.iter().filter_map(|step| match step {
        Step::Ins(Ins::Drop { reg }) => Some(reg.0.0),
        _ => None,
    });
    dropped.collect()
}

/// What is lent of a function of these steps that holds %0 and %1. A value from 20 on is a number.
fn of_steps(steps: &[Ins<VReg>], labels: &[usize]) -> Draft {
    let mut d = draft(30, 2, steps.iter().copied(), labels);
    for v in 20..30 {
        d.kinds[v] = Some(Makes::NoCell);
    }
    lend(&mut d);
    d
}

/// A field that is only looked at while what it is read of is held is lent, and has no end. One
/// that is taken, or that outlives what it is read of, is not.
#[test]
fn a_field_that_is_only_looked_at_is_lent() {
    use of::{drop, len, mv, push, ret};
    let d = of_steps(&[field(2, 0), len(20, 2), drop(2), drop(0), ret(1)], &[]);
    assert_eq!((lent(&d), dropped(&d)), (vec![2], vec![0]));
    assert_eq!(d.kinds[2], Some(Makes::Lent));
    assert_eq!(d.kinds[0], Some(Makes::Any));
    // A reference that is made of it is another.
    let d = of_steps(
        &[
            field(2, 0),
            mv(3, 2),
            push(4, 1, 2),
            drop(2),
            drop(0),
            drop(1),
            drop(3),
            ret(4),
        ],
        &[],
    );
    assert_eq!((lent(&d), dropped(&d)), (vec![2], vec![0, 1, 3]));
    // What it is read of may be shared as well.
    let d = of_steps(
        &[
            field(2, 0),
            push(3, 1, 0),
            len(20, 2),
            drop(2),
            drop(0),
            drop(1),
            ret(3),
        ],
        &[],
    );
    assert_eq!(lent(&d), [2]);

    let moved = Ins::Move {
        dst: Dst(VReg(3)),
        src: Arg::moved(VReg(2)),
    };
    let kept = [
        vec![field(2, 0), drop(0), drop(1), ret(2)],
        vec![field(2, 0), len(20, 2), moved, drop(0), drop(1), ret(3)],
        // It is looked at once its cell is gone.
        vec![field(2, 0), drop(0), len(20, 2), drop(2), ret(1)],
        vec![field(2, 0), ret(0), len(20, 2), drop(2)],
    ];
    for steps in kept {
        let d = of_steps(&steps, &[]);
        assert_eq!(lent(&d), [0; 0], "{steps:?}");
        assert_eq!(d.steps.len(), steps.len());
        assert_eq!(d.kinds[2], Some(Makes::Any));
    }
}

/// What is no cell, may be a big Int, or is lent to the frame already is left as it is, and so is
/// what is read of that.
#[test]
fn only_what_has_a_reference_is_lent() {
    use of::{drop, len, ret};
    for (v, kind) in [0, 2].into_iter().flat_map(|v| {
        [
            Some(Makes::NoCell),
            Some(Makes::Int),
            Some(Makes::Lent),
            None,
        ]
        .map(|kind| (v, kind))
    }) {
        let steps = [field(2, 0), len(20, 2), drop(2), drop(0), ret(1)];
        let mut d = draft(30, 2, steps, &[]);
        d.kinds[v] = kind;
        lend(&mut d);
        assert_eq!(lent(&d), [0; 0], "{v} {kind:?}");
        assert_eq!(d.kinds[v], kind);
    }
}

/// Where a cell and a field of it are dropped together, the field is lent when it comes first, and
/// otherwise when it holds nothing whose end can be seen.
#[test]
fn a_field_that_ends_with_its_cell() {
    use of::{drop, len, ret};
    for (first, second, quiet, goes) in [
        (2, 0, false, true),
        (2, 0, true, true),
        (0, 2, false, false),
        (0, 2, true, true),
    ] {
        let steps = [field(2, 0), len(20, 2), drop(first), drop(second), ret(1)];
        let mut d = draft(30, 2, steps, &[]);
        d.quiet[2] = quiet;
        lend(&mut d);
        assert_eq!(lent(&d).len(), usize::from(goes), "{first} {quiet}");
        // With something else between they do not end together.
        let between = [field(2, 0), drop(first), len(20, 1), drop(second), ret(1)];
        let mut d = draft(30, 2, between, &[]);
        d.quiet[2] = quiet;
        lend(&mut d);
        assert_eq!(lent(&d).len(), usize::from(first == 2), "{first} {quiet}");
        // Nor where a jump comes between.
        let test = of::unless(1, 0);
        let jumped = [test, field(2, 0), drop(first), drop(second), ret(1)];
        let mut d = draft(30, 2, jumped, &[3]);
        d.quiet[2] = quiet;
        lend(&mut d);
        assert_eq!(lent(&d).len(), usize::from(first == 2), "{first} {quiet}");
    }
}

/// A field of a lent field is lent by the cell of that, for as long as the cell is there. It is not
/// when the first is not lent after all.
#[test]
fn a_field_of_a_lent_field_is_lent_too() {
    use of::{drop, len, ret};
    // The first ends where the second is read.
    let inner = [field(2, 0), field(3, 2), drop(2), len(20, 3), drop(3)];
    let mut steps = inner.to_vec();
    steps.extend([drop(0), ret(1)]);
    let d = of_steps(&steps, &[]);
    assert_eq!((lent(&d), dropped(&d)), (vec![2, 3], vec![0]));
    // Its cell is gone.
    let d = of_steps(
        &[
            field(2, 0),
            field(3, 2),
            drop(2),
            drop(0),
            len(20, 3),
            drop(3),
            ret(1),
        ],
        &[],
    );
    assert_eq!((lent(&d), dropped(&d)), (vec![2], vec![0, 3]));
    // The first is kept, and is there for as long as the second.
    let d = of_steps(
        &[
            field(2, 0),
            field(3, 2),
            len(20, 3),
            drop(3),
            drop(0),
            drop(1),
            ret(2),
        ],
        &[],
    );
    assert_eq!(lent(&d), [0; 0]);
    // One that is known not to be lent lends like any other.
    let d = of_steps(
        &[
            field(2, 0),
            drop(0),
            field(3, 2),
            len(20, 3),
            drop(3),
            drop(1),
            ret(2),
        ],
        &[],
    );
    assert_eq!((lent(&d), dropped(&d)), (vec![3], vec![0, 1]));
}

/// A field is lent when it can be on every way on from where it is read. The labels stand where they
/// did.
#[test]
fn a_field_is_lent_on_every_way_or_on_none() {
    use of::{drop, jump, len, ret, unless};
    // It ends on both ways, with a look at it on one of them.
    let steps = |then: Vec<Ins<VReg>>, els: Vec<Ins<VReg>>| {
        let mut all = vec![field(2, 0), unless(1, 0)];
        all.extend(then);
        all.push(jump(1));
        let at = all.len();
        all.extend(els);
        let on = all.len();
        all.extend([drop(0), ret(1)]);
        (all, [at, on])
    };
    let (all, labels) = steps(vec![len(20, 2), drop(2)], vec![drop(2)]);
    let d = of_steps(&all, &labels);
    assert_eq!((lent(&d), dropped(&d)), (vec![2], vec![0]));
    assert_eq!(
        d.labels,
        [4, 4],
        "where the second way started, and where they meet"
    );
    // Where it is no cell nothing gives it up.
    let (all, labels) = steps(vec![drop(2)], vec![len(20, 1)]);
    let d = of_steps(&all, &labels);
    assert_eq!((lent(&d), d.labels), (vec![2], vec![3, 4]));
    // On one way it is kept.
    let own = Ins::Move {
        dst: Dst(VReg(3)),
        src: Arg::moved(VReg(2)),
    };
    let kept = vec![own, drop(3)];
    let (all, labels) = steps(kept, vec![len(20, 2), drop(2)]);
    let d = of_steps(&all, &labels);
    assert_eq!((lent(&d), d.labels), (vec![], labels.to_vec()));
    // On one way what it is of ends first.
    let first = vec![drop(0), len(20, 2), drop(2), ret(1)];
    let (all, labels) = steps(first, vec![drop(2)]);
    assert_eq!(lent(&of_steps(&all, &labels)), [0; 0]);
    // It ends where the ways have met.
    let meets = [
        field(2, 0),
        unless(1, 0),
        len(20, 2),
        len(21, 2),
        drop(2),
        drop(0),
        ret(1),
    ];
    let d = of_steps(&meets, &[3]);
    assert_eq!((lent(&d), d.labels), (vec![2], vec![3]));
    // So does one that a jump brings to where nothing else comes.
    let far = [
        field(2, 0),
        unless(1, 0),
        drop(2),
        drop(0),
        ret(1),
        len(20, 2),
        drop(2),
        drop(0),
        ret(1),
    ];
    let d = of_steps(&far, &[5]);
    assert_eq!((lent(&d), dropped(&d)), (vec![2], vec![0, 0]));
    assert_eq!(d.labels, [4]);
    let mut far = far;
    (far[6], far[8]) = (of::drop(1), ret(2));
    assert_eq!(lent(&of_steps(&far, &[5])), [0; 0], "it is kept there");
}

/// What a tail call passes is taken, and so is what lends.
#[test]
fn a_tail_call_is_lent_nothing() {
    use super::super::translate::TailTo;
    let tail = |args: &[u32]| Step::TailCall {
        to: TailTo::Own,
        args: args.iter().copied().map(VReg).collect(),
    };
    for (args, goes) in [(vec![0, 1], true), (vec![2, 1], false), (vec![1, 1], false)] {
        let mut steps: Vec<Step> = vec![field(2, 0).into(), of::len(20, 2).into()];
        match args[0] {
            0 => steps.push(of::drop(2).into()),
            2 => steps.push(of::drop(0).into()),
            _ => steps.push(
                Ins::Halt {
                    src: Taken(VReg(2)),
                }
                .into(),
            ),
        }
        steps.push(tail(&args));
        let mut d = draft(30, 2, steps, &[]);
        lend(&mut d);
        assert_eq!(!lent(&d).is_empty(), goes, "{args:?}");
    }
}

/// So many fields are looked at at once and no more, and the rest keep their references.
#[test]
fn there_is_an_end_to_what_is_lent_at_once() {
    let n = u32::try_from(MOST).expect("small") + 10;
    let mut steps: Vec<Ins<VReg>> = (2..2 + n).map(|v| field(v, 0)).collect();
    steps.extend((2..2 + n).map(of::drop));
    steps.extend([of::drop(0), of::ret(1)]);
    let mut d = draft(2 + n, 2, steps, &[]);
    lend(&mut d);
    assert_eq!(lent(&d).len(), MOST);
    assert_eq!(dropped(&d).len(), 11);
}

/// A global that is only looked at is lent, and has no end. A field of it is lent by the frame's
/// reference to it, or with it.
#[test]
fn a_global_that_is_only_looked_at_is_lent() {
    use of::{drop, len, mv, push, ret};
    let d = of_steps(&[global(2), len(20, 2), drop(2), ret(1)], &[]);
    assert_eq!((lent(&d), dropped(&d)), (vec![2], vec![]));
    assert_eq!(d.kinds[2], Some(Makes::Lent));
    // A reference that is made of it is another.
    let d = of_steps(
        &[global(2), mv(3, 2), push(4, 1, 2), drop(2), drop(3), ret(4)],
        &[],
    );
    assert_eq!((lent(&d), dropped(&d)), (vec![2], vec![3]));
    // One that is taken is not.
    let d = of_steps(&[global(2), ret(2)], &[]);
    assert_eq!(lent(&d), []);
    let d = of_steps(&[global(2), global(3), len(20, 3), drop(3), ret(2)], &[]);
    assert_eq!((lent(&d), dropped(&d)), (vec![3], vec![]));
    // Nor is one that may be taken on a way on from there.
    let steps = [
        global(2),
        len(20, 2),
        of::unless(20, 0),
        drop(2),
        ret(1),
        drop(1),
        ret(2),
    ];
    assert_eq!(lent(&of_steps(&steps, &[5])), []);
    // What is read of it is lent, whether it is or not.
    let steps = [global(2), field(3, 2), len(20, 3), drop(3), drop(2), ret(1)];
    let d = of_steps(&steps, &[]);
    assert_eq!((lent(&d), dropped(&d)), (vec![2, 3], vec![]));
    let steps = [global(2), field(3, 2), len(20, 3), drop(3), drop(1), ret(2)];
    assert_eq!(lent(&of_steps(&steps, &[])), [3]);
    // It is read where the global is there no more.
    let steps = [global(2), field(3, 2), drop(2), len(20, 3), drop(3), ret(1)];
    assert_eq!(lent(&of_steps(&steps, &[])), [2]);
    // A number is left as it is.
    let d = of_steps(&[global(20), ret(1)], &[]);
    assert_eq!(lent(&d), []);
}
