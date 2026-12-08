use scarlet::reference::EntityKind;

mod common;
use common::graph::{GraphQueryExt, checked_with};
use common::{Project, cursor, project_rejects, run_al, run_project_outputs};

const UTIL_SRC: &str =
    "pub fn quote(s String) String { \"\\\"\" + s + \"\\\"\" }\npub fn empty() String { \"\" }\n";

#[test]
fn relative_qualified() {
    let proj = Project::new("rel_qual");
    proj.write("util.sca", UTIL_SRC);
    proj.write(
        "main.sca",
        "import ./util\n\npub fn main() {\n\tprintln(util::quote(\"hi\"))\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "\"hi\"\n");
}

/// An import goes up from the folder its file is in, whichever folder the command is run in and
/// however the file is named.
#[test]
fn an_import_goes_up_past_where_the_command_is_run() {
    let proj = Project::new("rel_up");
    std::fs::create_dir_all(proj.dir.join("a/b")).expect("the folders");
    proj.write("util.sca", UTIL_SRC);
    proj.write(
        "a/next.sca",
        "import ../util\n\npub fn say() String {\n\tutil::quote(\"up\")\n}\n",
    );
    proj.write(
        "a/b/main.sca",
        "import ../../util\nimport ../next\n\npub fn main() {\n\tprintln(util::quote(\"hi\") + next::say())\n}\n",
    );
    let whole = proj.dir.join("a/b/main.sca");
    let whole = whole.to_str().expect("a path");
    for (from, file) in [
        ("a/b", "main.sca"),
        ("a/b", "./main.sca"),
        ("a/b", "../b/main.sca"),
        ("a", "b/main.sca"),
        ("a", "./b/main.sca"),
        (".", "a/b/main.sca"),
        ("a/b", whole),
    ] {
        let out = common::scarlet_run(std::path::Path::new(file))
            .current_dir(proj.dir.join(from))
            .output()
            .expect("run scarlet");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.stdout, b"\"hi\"\"up\"\n", "{file} in {from}: {stderr}");
    }
}

#[test]
fn labelled_args_on_a_qualified_call_take_declared_order() {
    // A qualified callee resolves through `resolve_qualified`, so its parameter
    // labels come off the imported module's scheme rather than the local env.
    // That's a separate path from the bare-name one `type_semantics` covers.
    // The two parameters have the same type and the body shows their order, so
    // source order and declared order give different answers while both
    // type-check.
    let proj = Project::new("qual_labels");
    proj.write("math.sca", "pub fn diff(a Int, b Int) Int { a - b }\n");
    proj.write(
        "main.sca",
        "import ./math\nimport ./math as m\n\npub fn main() {\n\
         \tprintln(math::diff(b: 2, a: 1))\n\
         \tprintln(m::diff(b: 10, a: 4))\n\
         }\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "-1\n-6\n");
}

/// A string that two modules spell is one key and one case, and equals one that either
/// made. So is a string that a module binds as it is loaded.
#[test]
fn a_string_is_the_same_in_every_module() {
    let long = "é".repeat(1500);
    let proj = Project::new("literals");
    proj.write(
        "words.sca",
        &format!(
            "import scarlet/map\n\
             pub const name = \"same\"\n\
             pub const long = \"{long}\"\n\
             pub const known = map::from_list([(\"same\", 1), (\"${{1}}a\", 2)])\n\
             pub fn spelt() String {{ \"same\" }}\n\
             pub fn made(n Int) String {{ if n == 0 {{ \"sa\" + \"me\" }} else {{ \"${{n}}a\" }} }}\n\
             pub fn is(s String) Int {{\n\tmatch s {{\n\t\t\"same\" -> 1\n\t\t\"1a\" -> 2\n\t\t_ -> 3\n\t}}\n}}\n\
             pub fn empty() Binary {{ <<>> }}\n"
        ),
    );
    proj.write(
        "main.sca",
        &format!(
            "import ./words\n\
             import scarlet/map\n\n\
             pub fn main() {{\n\
             \tprintln([words::name, words::spelt(), words::made(0)] == [\"same\", \"same\", \"same\"])\n\
             \tprintln([map::get(words::known, \"same\"), map::get(words::known, \"1a\"), map::get(words::known, words::made(1))])\n\
             \tprintln([words::is(\"same\"), words::is(words::made(0)), words::is(\"1a\"), words::is(words::made(1)), words::is(\"\")])\n\
             \tprintln(words::long == \"{long}\")\n\
             \tprintln(words::empty() == <<>>)\n\
             \tprintln(words::spelt() + \"!\" + words::name)\n\
             }}\n"
        ),
    );
    let want =
        "True\n[\n  Some(1),\n  Some(2),\n  Some(2)\n]\n[1, 1, 2, 2, 3]\nTrue\nTrue\nsame!same\n";
    run_project_outputs(&proj, "run", "main.sca", want);
}

#[test]
fn aliased_module_type_unifies_with_canonical() {
    // `l.Color` under `import ./lib as l` must hydrate to the type's canonical
    // nominal name. Values carry the canonical name, so an annotation spelled
    // through the alias would never unify with one.
    let proj = Project::new("alias_type");
    proj.write("lib.sca", "pub type Color {\n\tRed\n\tGreen\n\tBlue\n}\n");
    proj.write(
        "main.sca",
        "import ./lib as l\n\nfn id(c l::Color) l::Color { c }\n\npub fn main() {\n\tprintln(id(l::Red))\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "Red\n");
}

#[test]
fn relative_import() {
    let proj = Project::new("rel_imp");
    proj.write("helper.sca", "pub fn greet() String { \"hello\" }\n");
    proj.write(
        "main.sca",
        "import ./helper\n\npub fn main() {\n\tprintln(helper::greet())\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "hello\n");
}

#[test]
fn private_is_not_importable() {
    let proj = Project::new("priv");
    proj.write(
        "helper.sca",
        "fn secret() { \"x\" }\npub fn ok() { \"y\" }\n",
    );

    proj.write(
        "main_qual.sca",
        "import ./helper\n\npub fn main() {\n\tprintln(helper::secret())\n}\n",
    );
    project_rejects(&proj, "run", "main_qual.sca", &["private"]);
}

#[test]
fn opaque_type_hides_constructors() {
    let proj = Project::new("opaque");
    proj.write(
        "id.sca",
        "pub opaque type Id { Id(n Int) }\n\
         pub fn make(n Int) Id { Id(n) }\n\
         pub fn get(i Id) Int { match i { Id(n) -> n } }\n",
    );

    proj.write(
        "ok.sca",
        "import ./id\n\
         fn use(i id::Id) Int { id::get(i) }\n\
         pub fn main() {\n\
         \tprintln(use(id::make(42)))\n\
         }\n",
    );
    run_project_outputs(&proj, "run", "ok.sca", "42\n");

    proj.write(
        "bad_qual.sca",
        "import ./id\n\npub fn main() {\n\t_ = id::Id(1)\n}\n",
    );
    project_rejects(&proj, "check", "bad_qual.sca", &["private", "opaque"]);
}

#[test]
fn external_type_allowed_in_user_code() {
    let proj = Project::new("ext");
    proj.write("handle.sca", "pub type Handle\n");
    proj.write(
        "main.sca",
        "import ./handle\nfn id(h handle::Handle) handle::Handle { h }\n",
    );
    let r = run_al("check", &proj.dir.join("main.sca"));
    assert!(r.success, "out={} err={}", r.stdout, r.stderr);
}

#[test]
fn unknown_module() {
    let proj = Project::new("unknown_mod");
    proj.write("main.sca", "import scarlet/nope\n");
    project_rejects(
        &proj,
        "run",
        "main.sca",
        &["no such stdlib module scarlet/nope"],
    );
}

run_case! {
    stdlib_net_socket_type: (
        "import scarlet/net/socket\n\nfn id(s socket::Socket) socket::Socket { s }\n\npub fn main() {\n\tprintln(\"ok\")\n}\n",
        "ok\n",
    ),
}

#[test]
fn cycle_detection() {
    let proj = Project::new("cycle");
    proj.write("a.sca", "import ./b\npub fn fa() { 1 }\n");
    proj.write("b.sca", "import ./a\npub fn fb() { 2 }\n");
    project_rejects(&proj, "run", "a.sca", &["cycle", "circular"]);
}

#[test]
fn query_api_cross_module_goto_def_and_symbols() {
    let proj = Project::new("qapi_xmod");
    proj.write("util.sca", UTIL_SRC);
    let entry = "import ./util\n\npub fn main() {\n\tprintln(util::quote(\"hi\"))\n}\n";
    proj.write("main.sca", entry);
    let s = checked_with(&proj, entry);

    let (l, c) = cursor(entry, "quote", 1, 0);
    let (m, span) = s
        .definition("main", l, c)
        .expect("util::quote resolves cross-module");
    assert_eq!(m.last().map(String::as_str), Some("util"));
    assert!(span.end_column > span.start_column, "real decl span");

    let util_path = proj.dir.join("util.sca");
    let mut names: Vec<String> = s
        .document_symbols(&util_path.to_string_lossy())
        .into_iter()
        .filter(|x| x.kind == EntityKind::Function)
        .map(|x| x.name)
        .collect();
    names.sort();
    assert_eq!(names, vec!["empty".to_string(), "quote".to_string()]);

    assert!(
        s.workspace_symbols("quote")
            .iter()
            .any(|x| x.name == "quote")
    );
    let (defid, _) = s.prepare_rename("main", l, c).expect("quote DefId");
    assert_eq!(s.rename(defid), s.references(defid));
    assert!(
        s.references(defid)
            .iter()
            .any(|(mp, _)| mp.join("/") == "main"),
        "the entry's use of util::quote must be in the rename set"
    );
}

#[test]
fn query_api_alias_imports_resolve() {
    let proj = Project::new("qapi_alias");
    proj.write("util.sca", UTIL_SRC);
    let entry = "import ./util as u\n\npub fn main() {\n\tprintln(u::empty())\n\tprintln(u::quote(\"x\"))\n}\n";
    proj.write("main.sca", entry);
    let s = checked_with(&proj, entry);

    let (l, c) = cursor(entry, "empty", 1, 0);
    let (m, _) = s.definition("main", l, c).expect("u::empty resolves");
    assert_eq!(m.last().map(String::as_str), Some("util"));

    // A member reached through the alias points at its real declaration.
    let (lq, cq) = cursor(entry, r#"quote("x")"#, 1, 0);
    let (mq, sq) = s.definition("main", lq, cq).expect("u::quote resolves");
    assert_eq!(mq.last().map(String::as_str), Some("util"));
    let quote_decl = cursor(UTIL_SRC, "quote", 1, 0);
    assert_eq!(
        (sq.start_line, sq.start_column),
        quote_decl,
        "u::quote must point at quote's real declaration"
    );

    assert!(
        s.document_symbols("main")
            .iter()
            .any(|x| x.name == "u" && x.kind == EntityKind::ModuleAlias),
        "module alias `u` not tracked"
    );
}

// An imported module's top level may contain only declarations, and the error
// says so in the module's own words rather than the entry file's `pub fn main()` hint.
// The entry is a well-formed program; only the import is rejected.
#[test]
fn module_top_level_executable_code_is_error() {
    let proj = Project::new("mod_toplevel_exec");
    proj.write("lib.sca", "pub fn ok() Int { 1 }\nprintln(99)\n");
    proj.write(
        "main.sca",
        "import ./lib\n\npub fn main() {\n\tprintln(lib::ok())\n}\n",
    );
    project_rejects(
        &proj,
        "run",
        "main.sca",
        &["Modules may only contain declarations at the top level"],
    );
}

// The qualified-lookup path rejects this.
#[test]
fn qualified_import_unknown_member_is_error() {
    let proj = Project::new("mod_qual_unknown");
    proj.write("lib.sca", "pub fn ok() Int { 1 }\n");
    proj.write(
        "main.sca",
        "import ./lib\n\npub fn main() {\n\tlib::nope()\n}\n",
    );
    project_rejects(
        &proj,
        "run",
        "main.sca",
        &["Module './lib' has no member 'nope'"],
    );
}

/// A value may share its name with an imported module. `::` always reaches
/// the module and `.` always reads the value, wherever the value is bound, so
/// a lambda walked before the binding and a use after it agree.
#[test]
fn a_value_named_like_a_module_does_not_hide_it() {
    let proj = Project::new("qual_shadow");
    proj.write(
        "one.sca",
        "pub const go = 7
",
    );
    proj.write(
        "main.sca",
        "import ./one\n\ntype Box {\n\tgo Int\n}\n\npub fn main() {\n\tg = fn() { one::go }\n\tone = Box(9)\n\tprintln(g())\n\tprintln(one.go)\n\tprintln(one::go)\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "7\n9\n7\n");
}

/// A module's own consts are spelt where they are read. Another's are read from where they are, as that
/// module can be replaced without this one.
#[test]
fn a_const_of_another_module_is_read_where_it_is() {
    let proj = Project::new("consts");
    proj.write(
        "one.sca",
        "pub const n = 41\npub const xs = [\"a\"]\nconst own = n\npub fn get() Int { own }\n",
    );
    proj.write(
        "main.sca",
        "import ./one\nconst m = one::n\nconst k = 41\nfn theirs() Int { one::n }\nfn renamed() Int { m }\nfn mine() Int { k }\n\npub fn main() {\n\tprintln(theirs() + renamed() + mine() + one::get())\n\tprintln(one::xs)\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "164\n[a]\n");
    let dis = run_al("dis", &proj.dir.join("main.sca"));
    let function = |name: &str| {
        let from = dis.stdout.split(&format!("fn main.{name}(")).nth(1);
        let body = from.and_then(|from| from.split("\n\n").next());
        body.expect("it is listed").to_string()
    };
    assert!(function("theirs").contains("global"), "{}", dis.stdout);
    assert!(function("renamed").contains("global"), "{}", dis.stdout);
    assert!(!function("mine").contains("global"), "{}", dis.stdout);
}

/// `.` on a module's name isn't a member access, so the error says to use `::`.
#[test]
fn a_dot_on_a_module_points_at_colons() {
    let proj = Project::new("qual_dot");
    proj.write("lib.sca", "pub fn ok() Int { 1 }\n");
    proj.write(
        "main.sca",
        "import ./lib\n\npub fn main() {\n\tprintln(lib.ok())\n}\n",
    );
    project_rejects(
        &proj,
        "check",
        "main.sca",
        &["'lib' is a module, not a value. Reach its members with `::`, like `lib::ok`"],
    );
}

/// Tests `name::member` where nothing imports `name`.
#[test]
fn colons_on_an_unknown_module_name_it() {
    let proj = Project::new("qual_unknown_module");
    proj.write("main.sca", "pub fn main() {\n\tx = 1\n\tprintln(x::y)\n}\n");
    project_rejects(&proj, "check", "main.sca", &["Unknown module 'x'"]);
}

// A module is the file it resolved to, never the import as written. Keying the
// module cache on the spelling made the first `b.sca` loaded win program-wide,
// and nothing failed loudly. The program just used the wrong module.

/// `sub/mid.sca` imports `./b`, which must be `sub/b.sca`, not the root's.
#[test]
fn same_named_modules_in_different_directories_are_distinct() {
    let proj = Project::new("mod_identity");
    std::fs::create_dir_all(proj.dir.join("sub")).unwrap();
    proj.write("b.sca", "pub fn who() String {\n\t\"ROOT\"\n}\n");
    proj.write("sub/b.sca", "pub fn who() String {\n\t\"SUB\"\n}\n");
    proj.write(
        "sub/mid.sca",
        "import ./b\n\npub fn go() String {\n\tb::who()\n}\n",
    );
    proj.write(
        "main.sca",
        "import ./b\nimport ./sub/mid\n\npub fn main() {\n\tprintln(b::who())\n\tprintln(mid::go())\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "ROOT\nSUB\n");
}

/// The same file reached by two different spellings (`./b` from the root and
/// `../b` from `sub/`) is ONE module: it must compile once and share state.
#[test]
fn one_file_reached_two_ways_is_one_module() {
    let proj = Project::new("mod_identity_alias");
    std::fs::create_dir_all(proj.dir.join("sub")).unwrap();
    proj.write("b.sca", "pub fn who() String {\n\t\"ROOT\"\n}\n");
    proj.write(
        "sub/mid.sca",
        "import ../b\n\npub fn go() String {\n\tb::who()\n}\n",
    );
    proj.write(
        "main.sca",
        "import ./b\nimport ./sub/mid\n\npub fn main() {\n\tprintln(b::who())\n\tprintln(mid::go())\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "ROOT\nROOT\n");
}

/// A missing relative import must not be satisfied by a same-named file in
/// another directory. This is the shape the LSP silently accepted.
#[test]
fn a_module_in_another_directory_does_not_satisfy_a_relative_import() {
    let proj = Project::new("mod_identity_missing");
    std::fs::create_dir_all(proj.dir.join("sub")).unwrap();
    proj.write("sub/b.sca", "pub fn who() String {\n\t\"SUB\"\n}\n");
    // `sub/b.sca` must NOT satisfy `./b` from the root.
    proj.write(
        "main.sca",
        "import ./b\n\npub fn main() {\n\tprintln(b::who())\n}\n",
    );
    project_rejects(&proj, "check", "main.sca", &["file not found"]);
}

/// A type in `sub/b.sca` and one in `b.sca` are different types even though both
/// modules are spelled `./b`. A shared cache entry would unify them.
#[test]
fn same_named_modules_do_not_share_types() {
    let proj = Project::new("mod_identity_types");
    std::fs::create_dir_all(proj.dir.join("sub")).unwrap();
    proj.write(
        "b.sca",
        "pub type T {\n\tT(n Int)\n}\n\npub fn make() T {\n\tT(1)\n}\n\npub fn get(t T) Int {\n\tt.n\n}\n",
    );
    proj.write(
        "sub/b.sca",
        "pub type T {\n\tT(s String)\n}\n\npub fn make() T {\n\tT(\"x\")\n}\n\npub fn get(t T) String {\n\tt.s\n}\n",
    );
    proj.write(
        "sub/mid.sca",
        "import ./b\n\npub fn go() String {\n\tb::get(b::make())\n}\n",
    );
    proj.write(
        "main.sca",
        "import ./b\nimport ./sub/mid\n\npub fn main() {\n\tprintln(b::get(b::make()))\n\tprintln(mid::go())\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "1\nx\n");
}

// `match e { io.NotFound(path) -> … }` reaches a constructor through its own
// module, so a program doesn't need to import the name to match on it, and two
// modules exporting a `NotFound` can't collide.

const COLOR_SRC: &str = "pub type Color {\n\tRed\n\tGreen(shade Int)\n}\n";

#[test]
fn a_qualified_constructor_pattern_matches() {
    let proj = Project::new("qual_pat");
    proj.write("color.sca", COLOR_SRC);
    proj.write(
        "main.sca",
        "import ./color\n\nfn v(c color::Color) Int {\n\tmatch c {\n\t\tcolor::Red -> 0\n\t\tcolor::Green(s) -> s\n\t}\n}\n\npub fn main() {\n\tprintln(v(color::Green(3)))\n\tprintln(v(color::Red))\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "3\n0\n");
}

/// Two qualifiers for one module denote the same constructors, so
/// exhaustiveness counts an arm through each of them together.
#[test]
fn constructors_through_two_qualifiers_are_the_same_constructor() {
    let proj = Project::new("qual_pat_mixed");
    proj.write("color.sca", COLOR_SRC);
    proj.write(
        "main.sca",
        "import ./color\nimport ./color as c\n\nfn v(k color::Color) Int {\n\tmatch k {\n\t\tc::Red -> 0\n\t\tcolor::Green(s) -> s\n\t}\n}\n\npub fn main() {\n\tprintln(v(color::Green(9)))\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "9\n");
}

/// Exhaustiveness resolves a constructor against the scrutinee's own variants,
/// so a qualified arm counts as covering.
#[test]
fn a_qualified_pattern_is_seen_by_exhaustiveness() {
    let proj = Project::new("qual_pat_exh");
    proj.write("color.sca", COLOR_SRC);
    proj.write(
        "main.sca",
        "import ./color\n\nfn v(c color::Color) Int {\n\tmatch c {\n\t\tcolor::Red -> 0\n\t}\n}\n\npub fn main() {\n\tprintln(v(color::Red))\n}\n",
    );
    project_rejects(&proj, "check", "main.sca", &["not exhaustive", "Green"]);
}

/// The irrefutability check on a destructuring binding lowers its pattern
/// through the same path as a match, so a qualified head must resolve there
/// too, whether the value is built here or returned by the declaring module.
#[test]
fn a_qualified_constructor_destructures_irrefutably() {
    let proj = Project::new("qual_ctor_destructure");
    proj.write(
        "pair.sca",
        "pub type Pair {\n\tPair(a Int, b Int)\n}\n\npub fn make(x Int, y Int) Pair {\n\tPair(x, y)\n}\n",
    );
    proj.write(
        "main.sca",
        "import ./pair\n\npub fn main() {\n\tpair::Pair(a, b) = pair::Pair(1, 2)\n\tprintln(a + b)\n\tpair::Pair(c, d) = pair::make(3, 4)\n\tprintln(c + d)\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "3\n7\n");
}

/// `Color`, plus a function in the declaring module that builds one, so a
/// scrutinee can cross the module boundary.
const COLOR_MAKE_SRC: &str =
    "pub type Color {\n\tRed\n\tGreen(shade Int)\n}\n\npub fn make(n Int) Color {\n\tGreen(n)\n}\n";

/// Three variants, so an or-pattern can name two and leave one for its own arm.
const HUE_SRC: &str = "pub type Hue {\n\tRed\n\tGreen(shade Int)\n\tBlue\n}\n\npub fn make(n Int) Hue {\n\tGreen(n)\n}\n";

/// A guarded arm makes a match not exhaustive by heads, so it lowers to the
/// test ladder rather than the tag switch. The ladder must test for the
/// variant the qualified head resolves to, for a value returned by the
/// declaring module and for one built here.
#[test]
fn a_qualified_arm_matches_on_the_test_ladder() {
    let proj = Project::new("qual_ctor_ladder");
    proj.write("color.sca", COLOR_MAKE_SRC);
    proj.write(
        "main.sca",
        "import ./color\n\npub fn main() {\n\tmatch color::make(9) {\n\t\tcolor::Green(s) if s > 0 -> println(s)\n\t\tcolor::Green(_) | color::Red -> println(0)\n\t}\n\tmatch color::Green(4) {\n\t\tcolor::Green(s) if s > 0 -> println(s)\n\t\tcolor::Green(_) | color::Red -> println(0)\n\t}\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "9\n4\n");
}

/// A bare name after a qualified head stands for the variants nobody named.
/// That shape once broke RESP3 pub/sub. Now the checker refuses it and names them.
#[test]
fn a_bare_binding_after_a_qualified_head_is_refused() {
    let proj = Project::new("qual_ctor_binding_catchall");
    proj.write("color.sca", COLOR_MAKE_SRC);
    proj.write(
        "main.sca",
        "import ./color\n\npub fn main() {\n\tx = color::make(7)\n\tmatch x {\n\t\tcolor::Green(s) -> println(s)\n\t\tother -> println(other)\n\t}\n}\n",
    );
    project_rejects(
        &proj,
        "check",
        "main.sca",
        &["This pattern stands for Red. Name it instead, like `Red ->`"],
    );
}

/// A qualified head nested inside a tuple pattern reaches the ladder through a
/// different lowering path than a top-level head, and resolves the same way.
/// The `Int` column is what keeps it off the switch.
#[test]
fn a_qualified_head_matches_nested_on_the_test_ladder() {
    let proj = Project::new("qual_ctor_nested_catchall");
    proj.write("hue.sca", HUE_SRC);
    proj.write(
        "main.sca",
        "import ./hue\n\npub fn main() {\n\tn = (hue::make(9), 1)\n\tmatch n {\n\t\t(hue::Green(s), 1) -> println(s)\n\t\t(hue::Green(_), _) | (hue::Red | hue::Blue, _) -> println(0)\n\t}\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "9\n");
}

/// A qualified head as one alternative of an or-pattern.
#[test]
fn a_qualified_head_matches_in_an_or_pattern() {
    let proj = Project::new("qual_ctor_or_catchall");
    proj.write("hue.sca", HUE_SRC);
    proj.write(
        "main.sca",
        "import ./hue\n\npub fn main() {\n\to = hue::make(4)\n\tmatch o {\n\t\thue::Green(_s) | hue::Red -> println(1)\n\t\thue::Blue -> println(0)\n\t}\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "1\n");
}

/// Resolving the head through the declaration must not make a dead arm look
/// live: a catch-all placed first still shadows the qualified arm after it.
#[test]
fn a_catch_all_before_a_qualified_arm_is_still_unreachable() {
    let proj = Project::new("qual_ctor_catchall_first");
    proj.write("hue.sca", HUE_SRC);
    proj.write(
        "main.sca",
        "import ./hue\n\npub fn main() {\n\tc = hue::make(3)\n\tmatch c {\n\t\t_ -> println(0)\n\t\thue::Green(_s) -> println(1)\n\t}\n}\n",
    );
    project_rejects(&proj, "check", "main.sca", &["unreachable"]);
}

/// A module alias is a spelling, not an identity. A value built through it is
/// the variant the module declares: it prints under that name and is equal to
/// the same variant built any other way.
#[test]
fn a_module_alias_does_not_change_a_constructed_value_identity() {
    let proj = Project::new("alias_ctor_value_identity");
    proj.write("color.sca", COLOR_MAKE_SRC);
    proj.write(
        "main.sca",
        "import ./color\nimport ./color as c\n\npub fn main() {\n\tprintln(c::Green(9))\n\tprintln(c::Green(9) == color::Green(9))\n\tprintln(c::Green(9) == color::make(9))\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "Green(9)\nTrue\nTrue\n");
}

/// A stdlib constructor's `variant_name` is written into the static blob by
/// `crates/scarlet/build.rs`, not by the resolver, so it is a second copy of
/// the same decision, and the tests above all use user modules.
///
/// `binary.from_int_ascii` dispatches on its `Radix` argument by name inside
/// the VM, so a `Hex` reached through an alias must still be the `Radix` the
/// builtin recognises.
#[test]
fn a_stdlib_constructor_through_an_alias_reaches_a_vm_builtin() {
    let proj = Project::new("alias_ctor_stdlib");
    proj.write(
        "main.sca",
        "import scarlet/binary as b\n\npub fn main() {\n\tprintln(b::from_int_ascii(255, b::Hex))\n}\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "<<102, 102>>\n");
}

/// Labelled arguments and `..` work through a qualifier, as they do bare.
#[test]
fn a_qualified_pattern_takes_labels_and_rest() {
    let proj = Project::new("qual_pat_args");
    proj.write("color.sca", COLOR_SRC);
    proj.write(
        "lab.sca",
        "import ./color\n\nfn v(c color::Color) Int {\n\tmatch c {\n\t\tcolor::Red -> 0\n\t\tcolor::Green(shade: s) -> s\n\t}\n}\n\npub fn main() {\n\tprintln(v(color::Green(5)))\n}\n",
    );
    run_project_outputs(&proj, "run", "lab.sca", "5\n");
    proj.write(
        "rest.sca",
        "import ./color\n\nfn v(c color::Color) Int {\n\tmatch c {\n\t\tcolor::Red -> 0\n\t\tcolor::Green(..) -> 1\n\t}\n}\n\npub fn main() {\n\tprintln(v(color::Green(5)))\n}\n",
    );
    run_project_outputs(&proj, "run", "rest.sca", "1\n");
}

/// An `opaque` type's constructor is not reachable by qualifier, exactly as it
/// is not reachable as an expression (`id.Id(1)`).
#[test]
fn a_qualified_pattern_cannot_reach_an_opaque_constructor() {
    let proj = Project::new("qual_pat_opaque");
    proj.write(
        "id.sca",
        "pub opaque type Id {\n\tId(n Int)\n}\n\npub fn make(n Int) Id {\n\tId(n)\n}\n",
    );
    proj.write(
        "main.sca",
        "import ./id\n\nfn get(i Id) Int {\n\tmatch i {\n\t\tid::Id(n) -> n\n\t}\n}\n\npub fn main() {\n\tprintln(get(id::make(7)))\n}\n",
    );
    project_rejects(&proj, "check", "main.sca", &["private"]);
}

/// Every failure must produce a diagnostic. A silent `None` leaves the module
/// error-free, mints its clean-module proof, and aborts the elaborator on a
/// program `al check` accepted.
#[test]
fn a_bad_qualified_pattern_is_a_diagnostic_not_a_crash() {
    let proj = Project::new("qual_pat_bad");
    proj.write("color.sca", COLOR_SRC);
    proj.write(
        "unknown_qual.sca",
        "import ./color\n\nfn v(c color::Color) Int {\n\tmatch c {\n\t\tnope::Red -> 0\n\t\t_ -> 1\n\t}\n}\n\npub fn main() {\n\tprintln(v(color::Red))\n}\n",
    );
    project_rejects(
        &proj,
        "check",
        "unknown_qual.sca",
        &["Unknown module qualifier"],
    );

    proj.write(
        "unknown_member.sca",
        "import ./color\n\nfn v(c color::Color) Int {\n\tmatch c {\n\t\tcolor::Purple -> 0\n\t\t_ -> 1\n\t}\n}\n\npub fn main() {\n\tprintln(v(color::Red))\n}\n",
    );
    project_rejects(
        &proj,
        "check",
        "unknown_member.sca",
        &["has no constructor"],
    );
}

/// What a value of another module's type is in the VM is the same for a module
/// that cannot see its constructors: an opaque type's, with fields and with
/// none, and a private one's that a closure holds. Two modules' types with one
/// name, one with fields and one with none, are each what they are.
#[test]
fn values_of_another_modules_types() {
    let proj = Project::new("reprs");
    proj.write(
        "lib.sca",
        "pub opaque type Mode {\n\tOn\n\tOff\n}\n\
         pub opaque type Held {\n\tHeld(n Int)\n\tNone_\n}\n\
         pub type Same {\n\tA\n\tB\n}\n\
         type Hidden {\n\tX\n\tY\n}\n\
         pub fn mode(n Int) Mode { if n % 2 == 0 { On } else { Off } }\n\
         pub fn flip(m Mode) Mode {\n\tmatch m {\n\t\tOn -> Off\n\t\tOff -> On\n\t}\n}\n\
         pub fn held(n Int) Held { if n > 2 { Held(n) } else { None_ } }\n\
         pub fn count(h Held) Int {\n\tmatch h {\n\t\tHeld(n) -> n\n\t\tNone_ -> 0\n\t}\n}\n\
         pub fn hidden(n Int) Option(fn() Int) {\n\
         \tx = if n == 1 { X } else { Y }\n\
         \tSome(fn() { if x == X { 1 } else { 2 } })\n}\n",
    );
    proj.write(
        "main.sca",
        "import ./lib\n\
         type Same {\n\tA\n\tB(n Int)\n}\n\
         type R {\n\tR(m lib::Mode, h lib::Held, s lib::Same, t Same)\n}\n\
         fn same(x a) a { x }\n\
         fn go(n Int, r R, acc Int) Int {\n\
         \tif n == 0 { acc } else {\n\
         \t\tm = lib::flip(r.m)\n\
         \t\th = same(lib::held(n))\n\
         \t\tt = if m == lib::mode(0) { B(n) } else { A }\n\
         \t\tturn(n, R(m, h, same(lib::B), t), acc + lib::count(r.h))\n\
         \t}\n}\n\
         fn turn(n Int, r R, acc Int) Int {\n\
         \tmatch r.t {\n\t\tA -> go(n - 1, r, acc)\n\t\tB(m) -> go(n - 1, r, acc + m)\n\t}\n}\n\
         pub fn main() {\n\
         \tprintln(go(6, R(lib::mode(1), lib::held(9), lib::A, A), 0))\n\
         \tprintln(match lib::hidden(1) {\n\t\tSome(f) -> f()\n\t\tNone -> 0\n\t})\n\
         }\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "39\n1\n");
}

/// A module's code is a part of no other module's but by way of the standard library: a
/// call of another module stays a call, whatever it is of. So does a call of a lambda that
/// the other made. What a module calls of its own, and of the standard library, it has.
#[test]
fn code_of_one_module_is_in_no_other() {
    let proj = Project::new("units");
    proj.write(
        "other.sca",
        "import scarlet/option\n\
         pub const step = 3\n\
         pub fn small(n Int) Int { n + step }\n\
         pub fn once(n Int) Int { own(n) + own(n + 1) }\n\
         fn own(n Int) Int { option::unwrap(Some(n * 2), 1) }\n\
         pub fn apply(f fn(Int) Int, n Int) Int { f(n) }\n\
         pub fn adder(k Int) fn(Int) Int { fn(n) n + k }\n",
    );
    proj.write(
        "main.sca",
        "import scarlet/result\n\
         import ./other\n\
         fn mine(n Int) Int { n * 5 }\n\
         pub fn main() {\n\
         \tprintln(other::small(1) + other::small(2))\n\
         \tprintln(other::once(1))\n\
         \tprintln(other::apply(fn(n) n + mine(n), 4))\n\
         \tprintln(other::adder(1)(6))\n\
         \tprintln(result::unwrap(Ok(mine(7)), 0))\n\
         }\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "9\n6\n24\n7\n35\n");
    let listed = |named: &str| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_scarlet"))
            .arg("dis")
            .arg(proj.dir.join("main.sca"))
            .args(["--fn", named])
            .output()
            .expect("spawn scarlet");
        assert!(out.status.success(), "{out:?}");
        String::from_utf8(out.stdout).expect("UTF-8")
    };
    // The number and the text of each function, and what it says is in it.
    let all = listed("");
    let of = |module: &str, name: &str| {
        let head = format!("{module}.{name}(");
        let mut each = all.split("\n; fn#").skip(1);
        let text = each.find(|f| {
            let mut lines = f.lines().filter_map(|l| l.strip_prefix("fn "));
            lines.next().is_some_and(|l| l.contains(&head))
        });
        let text = text.unwrap_or_else(|| panic!("no {module}.{name} in {all}"));
        let number = text.lines().next().expect("its number").to_string();
        let held = text.lines().find_map(|l| l.strip_prefix("; inlined: "));
        (number, text, held.unwrap_or_default())
    };
    let (_, main, held) = of("main", "main");
    for name in ["small", "once", "apply", "adder"] {
        let (number, ..) = of("other", name);
        assert!(
            main.contains(&format!("call fn#{number}(")),
            "{name}: {main}"
        );
    }
    assert!(!held.contains("other."), "{held}");
    assert!(held.contains("main.mine"), "{held}");
    assert!(held.contains("scarlet/result.unwrap"), "{held}");
    let (_, once, held) = of("other", "once");
    assert!(held.contains("other.own") && held.contains("scarlet/option.unwrap"));
    assert!(!once.contains("call"), "{once}");
}

/// A copy of a loop for a lambda is the module's own whose lambda it is, and has nothing of
/// another module in it but of the standard library. Two modules share none, and another
/// module's loop is called as it is.
#[test]
fn each_module_has_its_own_copies_of_a_loop() {
    let proj = Project::new("clones");
    proj.write(
        "other.sca",
        "import scarlet/array\n\
         pub fn loop(n Int, acc Int, f fn(Int) Int) Int {\n\
         \tif n == 0 { acc } else { loop(n - 1, f(acc), f) }\n\
         }\n\
         pub fn twice(x Int) Int { x * 2 }\n\
         pub fn own(k Int) Int { loop(3, 1, fn(x) x + k) }\n\
         pub fn summed(xs Array(Int)) Int { array::fold(xs, 0, plus) }\n\
         pub fn plus(a Int, b Int) Int { a + b }\n\
         pub fn doubled(xs Array(Int)) Array(Int) { array::map(xs, int_double) }\n\
         fn int_double(x Int) Int { x + x }\n",
    );
    proj.write(
        "main.sca",
        "import scarlet/array\n\
         import ./other\n\
         fn mine(n Int, acc Int, f fn(Int) Int) Int {\n\
         \tif n == 0 { acc } else { mine(n - 1, f(acc), f) }\n\
         }\n\
         pub fn main() {\n\
         \tk = 4\n\
         \tprintln(other::loop(2, 1, fn(x) x * k))\n\
         \tprintln(mine(2, 1, other::twice))\n\
         \tprintln(mine(2, 1, fn(x) x + k))\n\
         \tprintln(other::own(5))\n\
         \tprintln(other::summed([1, 2]))\n\
         \tprintln(array::fold([3, 4], 0, other::plus))\n\
         \tprintln(array::fold([5, 6], k, fn(a, b) a + b))\n\
         \tprintln(other::doubled([1]))\n\
         \tprintln(array::map([1], fn(x) x + k))\n\
         }\n",
    );
    let want = "16\n4\n9\n16\n3\n7\n15\n[2]\n[5]\n";
    run_project_outputs(&proj, "run", "main.sca", want);
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_scarlet"))
        .arg("dis")
        .arg(proj.dir.join("main.sca"))
        .args(["--fn", ""])
        .output()
        .expect("spawn scarlet");
    assert!(out.status.success(), "{out:?}");
    let all = String::from_utf8(out.stdout).expect("UTF-8");
    let mut made = Vec::new();
    for f in all.split("\n; fn#").skip(1) {
        let Some(of) = f.lines().find_map(|l| l.strip_prefix("; a clone of ")) else {
            continue;
        };
        let name = f.lines().find_map(|l| l.strip_prefix("fn "));
        let name = name.and_then(|l| l.split('(').next()).expect("its name");
        let name = name.rsplit('/').next().expect("its name");
        made.push(name.to_string());
        // All that is in it is its own or the standard library's.
        let own = if name.starts_with("main.") {
            "main."
        } else {
            "other."
        };
        let held = f.lines().find_map(|l| l.strip_prefix("; inlined: "));
        let names = of.split(" with ").flat_map(|of| of.split(", "));
        for part in names.chain(held.into_iter().flat_map(|held| held.split(", "))) {
            let (_, of) = part.split_once(' ').expect("its number and name");
            let mine = of.rsplit('/').next().is_some_and(|of| of.starts_with(own));
            assert!(mine || of.starts_with("scarlet/"), "{name}: {part}");
        }
    }
    made.sort();
    let want = [
        "main.fold[fn]",
        "main.map_onto[fn]",
        "main.mine[fn]",
        "other.fold[plus]",
        "other.loop[fn]",
        "other.map_onto[int_double]",
    ];
    assert_eq!(made, want);
}

/// A function that reads a module's constant gives the same where it is put in another that
/// runs as the module is loaded, before the constants behind it are there and after.
#[test]
fn a_constant_is_read_when_it_was() {
    let proj = Project::new("constants_in_order");
    proj.write(
        "values.sca",
        "pub const first = 2\n\
         pub const second = twice(3)\n\
         pub const third = sum()\n\
         fn read() Int { first }\n\
         fn twice(n Int) Int { read() * n }\n\
         fn both() Int { read() + second }\n\
         fn sum() Int { both() + read() }\n\
         pub fn all() Int { third * 100 + sum() }\n",
    );
    proj.write(
        "main.sca",
        "import ./values\n\
         const here = values::all() + 1\n\
         fn read() Int { here }\n\
         pub fn main() {\n\
         \tprintln(read() + read())\n\
         \tprintln(values::all())\n\
         }\n",
    );
    run_project_outputs(&proj, "run", "main.sca", "2022\n1010\n");
}
