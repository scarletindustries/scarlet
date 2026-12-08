//! These drive the REPL as a subprocess over stdin. The compiler keys expression
//! types on `Span`, which carries no file identity, so the REPL must replay
//! source text (spans stay unique) and not parsed entries (spans all restart
//! at line 1 and collide).

mod common;

use std::io::Write;
use std::process::{Command, Stdio};

/// Feeds `entries` to `al repl` on stdin, one per line, and returns stdout.
/// It's bounded so a wedged REPL fails the test instead of hanging the suite.
fn repl(entries: &str) -> String {
    session(entries).0
}

/// Works like [`repl`] but keeps stderr too, where diagnostics and command errors go.
fn session(entries: &str) -> (String, String) {
    let bin = env!("CARGO_BIN_EXE_scarlet");
    let mut child = Command::new(bin)
        .arg("repl")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn al repl");
    // Dropping stdin sends the REPL EOF, which tells it to exit.
    {
        let mut stdin = child.stdin.take().expect("stdin");
        stdin.write_all(entries.as_bytes()).expect("write stdin");
    }
    let out = common::wait_or_kill(child, common::CHILD_TIMEOUT_SECS);
    assert!(
        out.status.code().is_some(),
        "`al repl` died by signal (wedged past {}s, or crashed)",
        common::CHILD_TIMEOUT_SECS
    );
    (
        strip_banner(&String::from_utf8_lossy(&out.stdout)),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// Drops the three banner lines the REPL prints before the first entry: the
/// version, the help line and a blank line.
///
/// The version is a build stamp: a release build carries a canary timestamp
/// like `0.0.1-canary.20260812.0745`. Its digits are indistinguishable from
/// program output to the single-character `contains` assertions below, so they
/// were reading the banner instead of the session. `0745` alone is enough to
/// fail a `!contains('4')`. Every assertion here is about what the session
/// printed, so the banner never reaches one.
fn strip_banner(stdout: &str) -> String {
    let mut lines = stdout.lines();
    let version = lines.next().unwrap_or_default();
    let help = lines.next().unwrap_or_default();
    let blank = lines.next().unwrap_or_default();
    assert!(
        version.contains("scarlet")
            && version.contains("REPL")
            && help.contains(":help")
            && blank.is_empty(),
        "REPL banner is not the three lines this strips; stdout began:\n{stdout}"
    );
    lines.collect::<Vec<_>>().join("\n")
}

/// An empty array that an entry binds is the same one to a later entry, however each was
/// made.
#[test]
fn an_empty_array_is_kept_between_entries() {
    let out = repl(
        "import scarlet/map\n\
         xs = []\n\
         m = map::set(map::new(), 3..3, \"found\")\n\
         map::get(m, xs)\n\
         xs\n\
         [..xs, 1, ..xs]\n\
         xs == 5..2\n",
    );
    assert_eq!(out.trim(), "Some(found)\n[]\n[1]\nTrue", "{out}");
}

/// A string that an entry binds is the same one to a later entry, which spells it again,
/// makes it or looks it up, whether the entry spelt it or made it. The entries are programs
/// of their own.
#[test]
fn a_string_is_kept_between_entries() {
    let long = "漢é text ".repeat(300);
    let out = repl(&format!(
        "import scarlet/map\n\
         import scarlet/string\n\
         s = \"text\"\n\
         t = \"te${{\"xt\"}}\"\n\
         unused = \"before the others\"\n\
         long = \"{long}\"\n\
         m = map::set(map::set(map::new(), s, [long]), \"other\", [\"x\", s])\n\
         \"text\"\n\
         (s, t, s == t, s == \"text\", t == \"text\")\n\
         map::get(m, \"other\")\n\
         map::get(m, t) == Some([\"{long}\"])\n\
         string::length(long)\n\
         match t {{ \"text\" -> \"found\"\n _ -> \"lost\" }}\n\
         f = fn() s + t\n\
         f()\n\
         <<>> == <<s:utf8>>\n\
         \"\"\n\
         s\n",
    ));
    let lines: Vec<&str> = out.lines().collect();
    let want = [
        "text",
        "(text, text, True, True, True)",
        "Some(",
        "  [x, text]",
        ")",
        "True",
        "2400",
        "found",
        "texttext",
        "False",
        "",
        "text",
    ];
    assert_eq!(lines, want, "{out}");
}

/// `"x" + "y"` and `100 + 200` occupy the identical `Span` when each entry is
/// parsed on its own, so the second must not retype the first.
#[test]
fn a_later_entry_does_not_retype_an_earlier_one() {
    let out = repl("const a = \"x\" + \"y\"\nconst b = 100 + 200\nprintln(a)\n");
    assert!(out.contains("xy"), "want the string concat, got:\n{out}");
    assert!(
        !out.lines().any(|l| l.trim() == "0"),
        "integer add over two heap strings:\n{out}"
    );
}

#[test]
fn definitions_persist_across_entries() {
    let out = repl("fn add(a Int, b Int) Int { a + b }\nprintln(add(1, 2))\n");
    assert!(out.contains('3'), "want 3, got:\n{out}");
}

/// A name of the session's is stored even where only the match straight after it seems
/// to read it, because a lambda there reads it by its slot.
#[test]
fn a_probe_with_a_name_of_the_sessions_is_stored() {
    let out = repl(
        "fn app(f fn(Int) Int) Int { f(1) }\nxs = [4, 2]\no = xs[0]\n\
         match o { Some(v) -> app(fn(n Int) n + v + { o or 0 })\n None -> 0 }\no\n",
    );
    let lines: Vec<&str> = out.lines().filter(|l| !l.is_empty()).collect();
    assert_eq!(lines, ["9", "Some(4)"], "{out}");
}

/// Replaying a bare expression would repeat its effects on every later entry.
/// Each entry has the functions of the standard library that it names, called or as values, and those that
/// earlier ones name.
#[test]
fn an_entry_has_the_library_functions_it_names() {
    let out = repl(
        "import scarlet/array\nimport scarlet/int\narray::reverse([1, 2])\n\
         pick = int::max\nflip = fn(xs Array(Int)) array::reverse(xs)\npick(3, 4)\nflip([5, 6])\n\
         array::sort([8, 7], int::compare)\n",
    );
    for line in ["[2, 1]", "4", "[6, 5]", "[7, 8]"] {
        assert!(out.lines().any(|l| l == line), "{line}\n{out}");
    }
}

#[test]
fn a_bare_expression_is_not_replayed() {
    let out = repl("println(\"once\")\nprintln(\"twice\")\n");
    assert_eq!(out.matches("once").count(), 1, "replayed an effect:\n{out}");
    assert!(out.contains("twice"), "{out}");
}

#[test]
fn a_multi_line_entry_still_evaluates() {
    let out = repl(
        "fn tri(n Int) Int {\n\tif n == 0 { 0 } else { n + tri(n - 1) }\n}\nprintln(tri(3))\n",
    );
    assert!(out.contains('6'), "want 6, got:\n{out}");
}

/// The language requires imports to precede every other declaration, but a
/// session is typed in whatever order the user thinks of things.
#[test]
fn an_import_after_a_definition_still_resolves() {
    let out = repl("const s = \"a,b\"\nimport scarlet/string\nprintln(string::split(s, \",\"))\n");
    assert!(out.contains('b'), "want the split, got:\n{out}");
}

/// A definition evaluates to `Nil`, which is noise at a prompt.
#[test]
fn a_definition_prints_no_value() {
    let out = repl("const x = 1\nfn f() Int { 2 }\n");
    assert!(!out.contains("Nil"), "printed the unit value:\n{out}");
}

#[test]
fn the_type_command_reports_an_inferred_type() {
    let out = repl("const n = 41\n:t n + 1\n:type println\n");
    assert!(out.contains("n + 1  Int"), "{out}");
    assert!(out.contains("fn(a) Nil"), "{out}");
}

/// `:type` sees what the session bound, not only its constants, and runs nothing.
#[test]
fn the_type_command_sees_the_sessions_bindings() {
    let (out, err) = session("x = 41\n:type x + 1\n:type println(\"ran\")\n");
    assert!(out.contains("x + 1  Int"), "{out}\n{err}");
    assert!(out.contains(r#"println("ran")  Nil"#), "{out}\n{err}");
    assert!(!out.lines().any(|l| l == "ran"), "the probe ran:\n{out}");
}

#[test]
fn an_unknown_command_is_reported_rather_than_evaluated() {
    let (out, err) = session(":hlep\n");
    assert!(err.contains("unknown command ':hlep'"), "{err}");
    assert!(
        !out.contains("Unknown identifier"),
        "ran it as source:\n{out}"
    );
}

#[test]
fn reset_forgets_the_session() {
    let (out, err) = session("const gone = 1\n:reset\ngone\n");
    assert!(err.contains("Unknown identifier 'gone'"), "{err}{out}");
}

#[test]
fn a_session_round_trips_through_save_and_load() {
    let dir = std::env::temp_dir().join(format!("scarlet_repl_save_{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join("session.sca");
    let saved = repl(&format!(
        "import scarlet/string\nfn size(s String) Int {{ string::length(s) }}\n:save {}\n",
        path.display()
    ));
    assert!(saved.contains("wrote"), "{saved}");
    let text = std::fs::read_to_string(&path).expect("read saved session");
    assert!(
        text.starts_with("import scarlet/string\n"),
        "imports must lead a saved session:\n{text}"
    );

    let out = repl(&format!(
        ":load {}\nprintln(size(\"hi\"))\n",
        path.display()
    ));
    assert!(out.contains('2'), "want 2, got:\n{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// `:dis` filters its listing, because the emitted program carries the whole stdlib.
#[test]
fn dis_lists_only_the_matching_function() {
    let (out, err) = session("fn only_mine() Int { 7 }\n:dis only_mine\n:dis nope\n");
    assert!(out.contains("only_mine"), "{out}");
    assert!(!out.contains("fn#0 "), "listed the whole program:\n{out}");
    assert!(err.contains("no function matching 'nope'"), "{err}");
}

/// Half the world's tools use `/` to mark a command. No Scarlet entry starts
/// with one, so it marks a command here too.
#[test]
fn a_slash_command_runs_rather_than_erroring() {
    let (out, err) = session("1 + 1\n/quit\n2 + 2\n");
    assert!(out.contains('2'), "{out}");
    assert!(!out.contains('4'), "kept reading after /quit:\n{out}");
    assert!(!err.contains("error"), "ran /quit as source:\n{err}");
}

/// A command that prints nothing looks the same as one that didn't run, so
/// `:reset` says it ran.
#[test]
fn reset_says_it_ran() {
    let (out, _) = session("const x = 1\n:reset\n");
    assert!(out.contains("session reset"), "{out}");
}

/// Binding a name now and using it in the next entry is what a session is, so
/// the unused-binding check must not reject the entry that binds it.
#[test]
fn a_binding_used_by_a_later_entry_is_not_called_unused() {
    let (out, err) = session("import scarlet/http\nserve = http::serve\nprintln(serve)\n");
    assert!(!err.contains("unused"), "{err}");
    assert!(out.contains("<fn#serve>"), "{out}{err}");
}

/// The entry after a binding must still *run*. An unused-binding error doesn't
/// just print. It makes the module dirty, and a dirty module emits no
/// toplevel, so the entry silently evaluates to nothing.
#[test]
fn an_entry_after_a_binding_still_evaluates() {
    let out = repl("x = 5\n42\n");
    assert!(out.contains("42"), "want 42, got:\n{out}");
    assert!(!out.lines().any(|l| l.trim() == "0"), "{out}");
}

/// Only an entry ending in an expression has a value to show; what a binding
/// leaves behind is a compiler artifact.
#[test]
fn a_binding_entry_prints_nothing() {
    let (out, _) = session("import scarlet/http\nserve = http::serve\n");
    assert!(
        !out.lines().any(|l| l.trim() == "0"),
        "printed the binding's stack leftover:\n{out}"
    );
}

/// A module's name alone, at a prompt, lists what is in it: functions first,
/// then how many more there are and how to see them.
#[test]
fn a_module_name_alone_lists_what_is_in_it() {
    let out = repl("import scarlet/int\nint\n");
    assert!(out.contains("int is a module"), "{out}");
    let first = out
        .lines()
        .find(|l| l.trim_start().starts_with("int::"))
        .unwrap_or("");
    assert_eq!(
        first.trim(),
        "int::abs(n)",
        "want the functions first:\n{out}"
    );
    assert!(out.contains("and 2 more"), "{out}");
}

/// `:exit` leaves, like `:quit` does, because that's what other REPLs taught people.
#[test]
fn exit_leaves_the_repl() {
    let (out, err) = session(":exit\nprintln(\"after\")\n");
    assert!(!out.contains("after"), "kept going past :exit:\n{out}");
    assert!(!err.contains("unknown command"), "{err}");
}

/// An entry that stops the run says why and leaves the session as it was:
/// the next entry still runs.
#[test]
fn a_stopped_entry_says_why_and_the_session_goes_on() {
    let (out, err) =
        session("import scarlet/int\nint::bitwise_shift_left(1, int::max_value)\n1 + 1\n");
    assert!(err.contains("ran out of heap"), "{err}");
    assert!(out.lines().any(|l| l.trim() == "2"), "{out}");
}

/// Each entry is compiled with the types of those before it, so a value of a
/// type an earlier entry added is what it is there, whether or not its
/// constructors have fields.
#[test]
fn entries_that_add_types_agree_on_what_their_values_are() {
    let out = repl(
        "type Shade {\n\tDark\n\tLight\n}\n\
         s = Dark\n\
         fn same(x a) a { x }\n\
         type Held {\n\tHeld(s Shade, n Int)\n\tNot\n}\n\
         h = same(Held(same(s), 7))\n\
         println((same(s), same(h), if same(s) == Dark { 1 } else { 2 }))\n\
         println([same(Not), h])\n\
         type Box(a) {\n\tBox(value a)\n}\n\
         println((Box(s), Box(h), Box(2.5), same(Box(Not)).value))\n",
    );
    let words = out.replace([' ', '\n'], "");
    let held = "Held{s:Dark,n:7}";
    let first = format!("(Dark,{held},1)[Not,{held}]");
    let boxes = format!("(Box{{value:Dark}},Box{{value:{held}}},Box{{value:2.5}},Not)");
    assert_eq!(words, first + &boxes);
}

/// An entry in single quotes is refused whole: nothing of it runs, and nothing
/// of it is kept.
#[test]
fn an_entry_in_single_quotes_is_refused() {
    let (out, err) = session(
        "x = 'kept'\nprintln('ran ${x}')\nfn f() String {\n\t'f'\n}\n:type 'a'\nf()\nx\nprintln(\"on\")\n",
    );
    assert_eq!(out.trim(), "on", "{out}");
    assert_eq!(err.matches("Strings use double quotes").count(), 4, "{err}");
    assert!(err.contains("Unknown identifier 'f'"), "{err}");
    assert!(err.contains("Unknown identifier 'x'"), "{err}");
}

/// An entry hands a lambda to a loop, which is in a toplevel, as often as it is asked and
/// behind a reset.
#[test]
fn an_entry_hands_a_lambda_to_a_loop() {
    let out = repl(
        "import scarlet/array\n\
         k = 3\n\
         array::fold([1, 2], 8000, fn(a, x) a + x * k)\n\
         fn times(xs Array(Int), n Int) Array(Int) { array::map(xs, fn(x) x * n) }\n\
         times([1, 2], 50)\n\
         array::map([4, 5], fn(x) x * 1000 + k)\n\
         f = fn(x) x + 7000\n\
         array::map([1], f)\n\
         f\n\
         :reset\n\
         import scarlet/array\n\
         array::fold([1, 2], 600, fn(a, x) a + x)\n",
    );
    for want in ["8009", "[50, 100]", "[4003, 5003]", "[7001]", "<fn#", "603"] {
        assert!(out.contains(want), "{want}: {out}");
    }
}

/// An entry that stops says which functions it was in. The entry itself is none.
#[test]
fn an_entry_that_stops_says_where() {
    let (out, err) = session(
        "import scarlet/int\n\
         fn never(f b) a { never(f) }\n\
         fn shifts(n Int) Int { if n == 0 { never(shifts) } else { int::bitwise_shift_left(1, n) } }\n\
         shifts(int::max_value)\n\
         int::bitwise_shift_left(1, int::max_value)\n\
         1 + 1\n",
    );
    let full = "the program ran out of heap\n";
    assert_eq!(err, format!("{full}  in main.shifts\n{full}"));
    assert!(out.contains('2'), "{out}");
}
