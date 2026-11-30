use super::{Intrinsic, PAIRS};
use crate::core_ir::Takes;

#[test]
fn every_key_names_its_own_variant() {
    for &(intrinsic, key) in PAIRS {
        assert_eq!(Intrinsic::from_key(key), Some(intrinsic), "{key}");
    }
}

#[test]
fn an_unknown_key_names_nothing() {
    assert_eq!(Intrinsic::from_key("no_such_intrinsic"), None);
}

/// What waits for the world may wait for long, so it keeps nothing that it is asked with:
/// whoever has that has it until the wait is over.
#[test]
fn what_waits_only_reads_its_operands() {
    let waits = PAIRS.iter().filter(|(intrinsic, _)| intrinsic.waits());
    let mut all = 0;
    for (intrinsic, key) in waits {
        all += 1;
        assert!(intrinsic.runs(), "{key}");
        for i in 0..4 {
            assert_ne!(intrinsic.takes(i), Takes::Keeps, "{key} {i}");
        }
    }
    assert_eq!(all, 21);
}
