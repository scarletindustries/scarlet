use super::*;

/// What a slot may be, stale among them.
const ALL: [Option<Holds>; 5] = [
    None,
    Some(Holds::NoCell),
    Some(Holds::Lent),
    Some(Holds::Counted),
    Some(Holds::Torn),
];

/// What a slot holds at a place come to with `a` and with `b`.
fn either(a: Option<Holds>, b: Option<Holds>) -> Option<Holds> {
    use Holds::{Counted, Lent, NoCell, Torn};
    match (a, b) {
        (Some(Torn), _) | (_, Some(Torn)) => Some(Torn),
        (Some(Counted), Some(Counted | NoCell)) | (Some(NoCell), Some(Counted)) => Some(Counted),
        // One way alone has a reference, or is lent what the other holds.
        (Some(Counted), None | Some(Lent)) | (None | Some(Lent), Some(Counted)) => Some(Torn),
        (Some(Lent), Some(Lent | NoCell)) | (Some(NoCell), Some(Lent)) => Some(Lent),
        (Some(NoCell), Some(NoCell)) => Some(NoCell),
        (None, Some(Lent | NoCell) | None) | (Some(Lent | NoCell), None) => None,
    }
}

#[test]
fn a_slot_holds_what_was_set_and_no_other_does() {
    let mut slots = Slots::new(200);
    for at in [0, 1, 63, 64, 127, 128, 191] {
        for what in ALL {
            slots.set(Slot(at), what);
            assert_eq!(slots.get(Slot(at)), what);
            let others = (0..200).filter(|s| *s != at);
            assert!(others.map(Slot).all(|s| slots.get(s).is_none()));
        }
        slots.set(Slot(at), None);
    }
    // One that the frame has not holds nothing.
    slots.set(Slot(300), Some(Holds::Counted));
    assert_eq!(slots.get(Slot(300)), None);
    assert_eq!(slots, Slots::new(200));
    assert_eq!(Slots::new(0), Slots::default());
}

#[test]
fn two_ways_come_together_in_each_slot() {
    let (mut a, mut b) = (Slots::new(64 * 3), Slots::new(64 * 3));
    let pairs: Vec<_> = ALL
        .iter()
        .flat_map(|a| ALL.iter().map(move |b| (*a, *b)))
        .collect();
    let at = |i: usize| Slot(u16::try_from(i * 7).expect("a few"));
    for (i, (x, y)) in pairs.iter().enumerate() {
        a.set(at(i), *x);
        b.set(at(i), *y);
    }
    for (one, other) in [(&a, &b), (&b, &a)] {
        let both = one.or(other);
        for (i, (x, y)) in pairs.iter().enumerate() {
            assert_eq!(both.get(at(i)), either(*x, *y), "{x:?} {y:?}");
        }
    }
}

#[test]
fn the_slots_to_read_the_stale_ones_and_one_that_is_left() {
    let mut slots = Slots::new(130);
    assert_eq!(slots.left(), None);
    assert_eq!(slots.full().count(), 0);
    slots.set(Slot(1), Some(Holds::NoCell));
    slots.set(Slot(64), Some(Holds::Lent));
    assert_eq!(slots.left(), None);
    slots.set(Slot(129), Some(Holds::Counted));
    assert_eq!(slots.left(), Some(Slot(129)));
    slots.set(Slot(70), Some(Holds::Torn));
    assert_eq!(slots.left(), Some(Slot(70)));
    let full = [
        (Slot(1), Makes::NoCell),
        (Slot(64), Makes::Lent),
        (Slot(129), Makes::Any),
    ];
    assert_eq!(slots.full().collect::<Vec<_>>(), full);
    let stale: Vec<u16> = slots.stale().map(|s| s.0).collect();
    assert!(stale.contains(&0) && stale.contains(&70) && stale.contains(&128));
    assert!(![1, 64, 129].iter().any(|s| stale.contains(s)));
    // The frame has no more than it has.
    assert_eq!(stale.last(), Some(&128));
}

#[test]
fn what_a_slot_lends_is_there_until_it_gives_it_up() {
    let mut of = Lending::new(4);
    let mut gone = Vec::new();
    of.spill(Slot(0), Makes::Any);
    of.spill(Slot(1), Makes::Int);
    for slot in [Slot(0), Slot(1)] {
        let got = of.unspill(slot, Leaves::Value, &mut |r| gone.push(r));
        let got = got.expect("it holds one");
        assert_eq!((got.makes, got.lender), (Makes::Lent, Some(slot)));
    }
    of.lend(Reg(5), Slot(0));
    of.lend(Reg(6), Slot(1));
    of.lend(Reg(7), Slot(0));
    assert_eq!(of.lender(Reg(5)), Some(Slot(0)));
    of.end(Reg(7));
    assert_eq!(of.lender(Reg(7)), None);
    let got = of.unspill(Slot(0), Leaves::Nothing, &mut |r| gone.push(r));
    let got = got.expect("it holds one");
    assert_eq!((got.makes, got.lender), (Makes::Any, None));
    assert_eq!(gone, [Reg(5)]);
    assert_eq!(
        (of.lender(Reg(5)), of.lender(Reg(6))),
        (None, Some(Slot(1)))
    );
    assert!(of.unspill(Slot(0), Leaves::Value, &mut |_| {}).is_none());
    // What has no count is read again and again.
    for (kind, makes) in [(Makes::NoCell, Makes::NoCell), (Makes::Lent, Makes::Lent)] {
        of.spill(Slot(2), kind);
        for leaves in [Leaves::Nothing, Leaves::Value, Leaves::Nothing] {
            let got = of
                .unspill(Slot(2), leaves, &mut |_| {})
                .expect("it is there");
            assert_eq!((got.makes, got.lender), (makes, None));
        }
    }
    of.0.as_mut()
        .expect("slots")
        .slots
        .set(Slot(3), Some(Holds::Torn));
    assert!(of.unspill(Slot(3), Leaves::Nothing, &mut |_| {}).is_none());
}

/// A frame with no slots has nothing in one and lends nothing.
#[test]
fn a_frame_may_have_no_slots() {
    let mut of = Lending::new(0);
    of.spill(Slot(0), Makes::Any);
    of.lend(Reg(2), Slot(0));
    of.no_cell(Reg(2));
    of.end(Reg(2));
    assert_eq!(
        (of.get(Slot(0)), of.left(), of.lender(Reg(2))),
        (None, None, None)
    );
    assert!(of.unspill(Slot(0), Leaves::Value, &mut |_| {}).is_none());
    assert_eq!(of.slots(), Slots::default());
    assert_eq!(
        of.or(&Lending::new(2), &mut |_| {}).slots(),
        Slots::default()
    );
}

#[test]
fn what_is_found_of_a_lent_value_is_known_of_its_slot() {
    let mut of = Lending::new(2);
    of.spill(Slot(0), Makes::Any);
    of.lend(Reg(5), Slot(0));
    of.no_cell(Reg(6));
    assert_eq!(of.get(Slot(0)), Some(Holds::Counted));
    of.no_cell(Reg(5));
    assert_eq!(of.get(Slot(0)), Some(Holds::NoCell));
}

/// What a slot lent before it was written again was another value.
#[test]
fn a_slot_written_again_lends_nothing_yet() {
    let mut of = Lending::new(2);
    of.spill(Slot(0), Makes::Any);
    of.spill(Slot(1), Makes::Any);
    of.lend(Reg(4), Slot(0));
    of.lend(Reg(5), Slot(0));
    of.lend(Reg(6), Slot(1));
    of.no_cell(Reg(4));
    of.end(Reg(4));
    of.spill(Slot(0), Makes::Any);
    assert_eq!(
        (of.lender(Reg(5)), of.lender(Reg(6))),
        (None, Some(Slot(1)))
    );
    of.no_cell(Reg(5));
    assert_eq!(of.get(Slot(0)), Some(Holds::Counted));
}

#[test]
fn only_what_both_ways_lend_is_lent_where_they_meet() {
    let (mut a, mut b) = (Lending::new(2), Lending::new(2));
    for of in [&mut a, &mut b] {
        of.spill(Slot(0), Makes::Any);
        of.spill(Slot(1), Makes::Any);
        of.lend(Reg(2), Slot(0));
    }
    a.lend(Reg(3), Slot(0));
    b.lend(Reg(3), Slot(1));
    a.lend(Reg(4), Slot(1));
    for (one, other) in [(&a, &b), (&b, &a)] {
        let mut gone = std::collections::BTreeSet::new();
        let both = one.or(other, &mut |r| {
            gone.insert(r.0);
        });
        assert_eq!(gone.into_iter().collect::<Vec<_>>(), [3, 4]);
        assert_eq!(both.lender(Reg(2)), Some(Slot(0)));
        assert_eq!((both.lender(Reg(3)), both.lender(Reg(4))), (None, None));
    }
}
