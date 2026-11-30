use super::*;

fn program(src: &str) -> Program {
    let result = crate::compile::compile_text(src, None);
    assert!(result.success(), "{:?}", result.diagnostics());
    result.into_runnable().expect("a clean compile is runnable")
}

fn listing(program: &Program, filter: Filter<'_>) -> Option<String> {
    let shows = Shows {
        filter,
        loaded: None,
        stats: false,
    };
    super::listing(program, shows)
}

const SQUARE: &str = "fn square(x Int) Int { x * x }\n\
                          pub fn main() {\n\
                          \tprintln(square(3))\n\
                          }\n";

#[test]
fn the_entry_listing_is_this_files_functions_and_its_toplevel() {
    let text = listing(&program(SQUARE), Filter::Entry).expect("main has functions");
    assert!(text.contains("fn main.square(%0:"), "{text}");
    assert!(text.contains("IntMul(%0, %0)"), "{text}");
    assert!(text.contains("\n; toplevel\nfn main.__main__("), "{text}");
    assert!(
        !text.contains("fn scarlet."),
        "listed a stdlib function:\n{text}"
    );
}

#[test]
fn a_named_listing_reaches_into_the_stdlib() {
    let src = "import scarlet/string\n\
                   pub fn main() {\n\
                   \tprintln(string::from_code_points([97]))\n\
                   }\n";
    let text = listing(&program(src), Filter::Named("from_code_points")).expect("it exists");
    assert!(
        text.contains("fn scarlet/string.from_code_points("),
        "{text}"
    );
    assert!(!text.contains("; toplevel"), "{text}");
}

/// A listing ends with the names of the constructors it shows, and only
/// those.
#[test]
fn the_listing_names_its_constructors() {
    let src = "type Shape {\n\
                   \tCircle(radius Int)\n\
                   \tDot\n\
                   }\n\
                   fn area(s Shape) Int {\n\
                   \tmatch s {\n\
                   \t\tCircle(r) -> r * r\n\
                   \t\tDot -> 0\n\
                   \t}\n\
                   }\n\
                   pub fn main() {\n\
                   \tprintln(area(Circle(radius: 2)))\n\
                   }\n";
    let text = listing(&program(src), Filter::Entry).expect("main has functions");
    let (_, types) = text.split_once("\n; types\n").expect("a types section");
    let lines: Vec<&str> = types.lines().collect();
    assert_eq!(lines.len(), 1, "{types}");
    assert!(
        lines[0].ends_with(" Shape: .0 Circle(radius), .1 Dot"),
        "{types}"
    );
}

#[test]
fn a_name_nothing_has_lists_nothing() {
    assert!(listing(&program(SQUARE), Filter::Named("nope")).is_none());
}

/// The header counts what the listing was taken from, so a filtered
/// listing still says how big the program is and where it starts.
#[test]
fn the_summary_names_where_the_program_starts() {
    let text = listing(&program(SQUARE), Filter::Named("square")).expect("square exists");
    let first = text.lines().next().unwrap_or_default();
    assert!(first.starts_with("; "), "{first}");
    assert!(first.contains("2 from this file"), "{first}");
    assert!(first.ends_with("(main)"), "{first}");
}

/// With `stats`, each function says what the simplifier did to it, and the last line
/// says what it did to all of them.
#[test]
fn stats_say_how_often_each_rule_was_used() {
    let src = "fn back(n Int) Int {\n\
                   \tcopy = n\n\
                   \tcopy * -2\n\
                   }\n\
                   fn still(n Int) Int { n }\n\
                   pub fn main() {\n\
                   \tprintln(back(still(-3)))\n\
                   }\n";
    let shows = Shows {
        filter: Filter::Entry,
        loaded: None,
        stats: true,
    };
    let text = super::listing(&program(src), shows).expect("main has functions");
    let of = |name: &str| {
        let line = format!("fn main.{name}(");
        let at = text.lines().position(|l| l.starts_with(&line));
        let at = at.unwrap_or_else(|| panic!("no {name} in\n{text}"));
        text.lines().nth(at - 1).unwrap_or_default()
    };
    assert_eq!(of("back"), "; simplified: copy 1, dead 1, negated 1");
    assert_eq!(of("still"), "; simplified: nothing");
    assert_eq!(of("main"), "; simplified: dead 1, negated 1");
    assert_eq!(of("__main__"), "; simplified: nothing");
    let last = text.lines().last().unwrap_or_default();
    assert_eq!(last, "; simplified in all: copy 1, dead 2, negated 2");
}
