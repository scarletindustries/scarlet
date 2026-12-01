use super::*;

/// A set of registers knows what is in it, and gives them from the highest down.
#[test]
fn a_set_of_registers_gives_the_highest_first() {
    let mut set = RegSet::default();
    let regs = [255u8, 192, 191, 128, 127, 64, 63, 1, 0];
    for r in regs {
        assert!(!set.has(Reg(r)));
        set.add(Reg(r));
        assert!(set.has(Reg(r)));
    }
    set.remove(Reg(64));
    set.remove(Reg(65));
    let mut more = RegSet::default();
    more.add(Reg(70));
    set.add_all(&more);
    let mut down = Vec::new();
    while let Some(Reg(r)) = set.take_highest() {
        down.push(r);
    }
    assert_eq!(down, [255, 192, 191, 128, 127, 70, 63, 1, 0]);
    assert!((0..=u8::MAX).all(|r| !set.has(Reg(r))));
}

#[test]
fn the_lowest_free_register_is_found_at_every_word() {
    for n in [0u8, 1, 63, 64, 127, 128, 191, 192, 254] {
        let mut taken = RegSet::default();
        (0..n).for_each(|r| taken.add(Reg(r)));
        assert_eq!(taken.lowest_free(), usize::from(n));
        taken.add(Reg(n));
        assert_eq!(taken.lowest_free(), usize::from(n) + 1);
    }
    let mut all = RegSet::default();
    (0..=u8::MAX).for_each(|r| all.add(Reg(r)));
    assert_eq!(all.lowest_free(), 256);
}

/// What two sets have together, what both have, and what only the first has.
#[test]
fn sets_are_put_together() {
    let of = |regs: &[u8]| {
        let mut set = RegSet::default();
        regs.iter().for_each(|r| set.add(Reg(*r)));
        set
    };
    let (a, b) = (of(&[1, 63, 64, 200]), of(&[2, 64, 200, 255]));
    assert_eq!(a.with(&b), of(&[1, 2, 63, 64, 200, 255]));
    assert_eq!(a.within(&b), of(&[64, 200]));
    assert_eq!(a.without(&b), of(&[1, 63]));
    assert_eq!((a.len(), a.without(&a).len()), (4, 0));
    for n in [0usize, 1, 63, 64, 65, 128, 255, 256, 300] {
        let first = RegSet::first(n);
        assert!((0..=u8::MAX).all(|r| first.has(Reg(r)) == (usize::from(r) < n)));
    }
}
