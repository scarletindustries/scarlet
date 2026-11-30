//! These test `scarlet dis` end to end: how the command is wired up and its exit
//! status. `scarlet::dis` has its own tests for what a listing contains.

use std::process::Command;

mod common;
use common::{Project, run_al};

const SQUARE: &str = "fn square(x Int) Int { x * x }\npub fn main() {\n\tprintln(square(3))\n}\n";

#[test]
fn dis_lists_the_files_own_functions() {
    let p = Project::new("dis_entry");
    p.write("sq.sca", SQUARE);
    let out = run_al("dis", &p.dir.join("sq.sca"));
    assert!(out.success, "{}", out.combined());
    assert!(out.stdout.contains("fn main.square("), "{}", out.stdout);
    assert!(out.stdout.contains("; toplevel"), "{}", out.stdout);
}

#[test]
fn dis_fails_on_a_name_nothing_has() {
    let p = Project::new("dis_nope");
    p.write("sq.sca", SQUARE);
    let out = Command::new(env!("CARGO_BIN_EXE_scarlet"))
        .arg("dis")
        .arg(p.dir.join("sq.sca"))
        .args(["--fn", "nope"])
        .output()
        .expect("spawn scarlet");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("no function matching 'nope'"), "{stderr}");
}

/// A program that does not compile has nothing to list, and says why.
#[test]
fn dis_reports_a_compile_error_instead_of_a_listing() {
    let p = Project::new("dis_bad");
    p.write("bad.sca", "pub fn main() {\n\tprintln(1 + \"a\")\n}\n");
    let out = run_al("dis", &p.dir.join("bad.sca"));
    assert!(!out.success);
    assert!(out.stderr.contains("Type mismatch"), "{}", out.stderr);
    assert!(out.stdout.is_empty(), "{}", out.stdout);
}

/// `--instrs` adds, after each function's Core IR, the instructions the VM
/// loads it as. Without it the listing is the Core IR alone.
#[test]
fn dis_instrs_adds_the_loaded_instructions() {
    let p = Project::new("dis_instrs");
    p.write("sq.sca", SQUARE);
    let plain = run_al("dis", &p.dir.join("sq.sca"));
    assert!(plain.success, "{}", plain.combined());
    assert!(!plain.stdout.contains("; loaded"), "{}", plain.stdout);

    let out = Command::new(env!("CARGO_BIN_EXE_scarlet"))
        .arg("dis")
        .arg("--instrs")
        .arg(p.dir.join("sq.sca"))
        .output()
        .expect("spawn scarlet");
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    let square = stdout
        .split("\n; fn#")
        .find(|f| f.contains("fn main.square("))
        .expect("square is listed");
    assert!(square.contains("IntMul(%0, %0)"), "{square}");
    assert!(
        square.contains("; loaded: 3 registers, parameter in r2\n"),
        "{square}"
    );
    assert!(square.contains("    0  r2 = IntMul(r2, r2)\n"), "{square}");
    assert!(square.contains("    1  Ret(move r2)\n"), "{square}");
    let (_, toplevel) = stdout.split_once("\n; toplevel\n").expect("a toplevel");
    assert!(toplevel.contains("; loaded: "), "{toplevel}");
}

/// `--stats` says what the simplifier did, and the listing is the same otherwise.
#[test]
fn dis_stats_adds_what_the_simplifier_did() {
    let p = Project::new("dis_stats");
    p.write("sq.sca", SQUARE);
    let plain = run_al("dis", &p.dir.join("sq.sca"));
    let out = Command::new(env!("CARGO_BIN_EXE_scarlet"))
        .arg("dis")
        .arg("--stats")
        .arg(p.dir.join("sq.sca"))
        .output()
        .expect("spawn scarlet");
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines = || stdout.lines().filter(|l| l.contains("; simplified"));
    assert_eq!(lines().count(), 4, "{stdout}");
    let rest = stdout.lines().filter(|l| !l.contains("; simplified"));
    let rest: Vec<&str> = rest.collect();
    assert_eq!(rest.join("\n").trim_end(), plain.stdout.trim_end());
}

/// A chain of `+`, with the interpolations in it, is listed as one join of its parts, a
/// number among them, and a sum in one is a sum.
#[test]
fn dis_lists_a_chain_as_one_join() {
    let p = Project::new("dis_join");
    p.write(
        "join.sca",
        "fn row(name String, n Int) String { \"<\" + name + \"${n + 1}, ${name}\" + \">\" }\n\
         pub fn main() {\n\tprintln(row(\"a\", 1))\n}\n",
    );
    let out = run_al("dis", &p.dir.join("join.sca"));
    assert!(out.success, "{}", out.combined());
    let row = out
        .stdout
        .split("\n; fn#")
        .find(|f| f.contains("fn main.row("))
        .expect("row is listed");
    assert_eq!(row.matches("StringConcat").count(), 1, "{row}");
    assert_eq!(row.matches("IntAdd(%1").count(), 1, "{row}");
    assert!(!row.contains("ToString"), "{row}");
    let join = row
        .split_once("StringConcatMany(")
        .and_then(|(_, rest)| rest.split_once(')'))
        .expect("a join")
        .0;
    let parts: Vec<&str> = join.split(", ").collect();
    assert_eq!((parts.len(), parts[1], parts[4]), (6, "%0", "%0"), "{row}");
}
