use super::*;

fn key(of: &str) -> ModuleKey {
    ModuleKey::of(&of.split('/').map(String::from).collect())
}

/// A module's code goes in itself, and the standard library's goes anywhere. Nothing else
/// says where code may go.
#[test]
fn a_module_and_the_standard_library_are_one_unit() {
    let (main, other) = (key("main"), key("/home/me/other"));
    for (caller, callee, same) in [
        (&main, &main, true),
        (&other, &other, true),
        (&main, &other, false),
        (&other, &main, false),
        (&main, &key("scarlet"), true),
        (&other, &key("scarlet/result"), true),
        (&key("scarlet/json"), &key("scarlet/array"), true),
        (&key("scarlet/array"), &main, false),
        (&main, &key("/scarlet/array"), false),
        (&main, &key("scarlets"), false),
    ] {
        assert_eq!(same_unit(caller, callee), same, "{callee} in {caller}");
    }
}

/// Nothing is gone over more than seven times.
#[test]
fn what_is_gone_over_again_asks_for_less() {
    let asks: Vec<Asks> = (1..=9).map(Asks::when).collect();
    let (any, fit, none) = ([Asks::Any; 3], [Asks::Fit; 3], [Asks::None; 3]);
    assert_eq!(asks, [any, fit, none].concat());
}
