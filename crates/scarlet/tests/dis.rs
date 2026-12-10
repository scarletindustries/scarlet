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
    assert!(square.contains("IntMul(%0, give %0)"), "{square}");
    assert!(
        square.contains("; loaded: 3 registers, parameter in r2\n"),
        "{square}"
    );
    assert!(
        square.contains("    0  r2 = IntMul(r2, end r2)\n"),
        "{square}"
    );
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

/// A copy of a loop for a lambda is listed behind the others, under the name of the loop and
/// the lambda, and what it is a copy of.
#[test]
fn dis_says_what_a_clone_is_of() {
    let p = Project::new("dis_clones");
    p.write(
        "loops.sca",
        "import scarlet/array\n\
         fn double(x Int) Int { x * 2 }\n\
         fn both(n Int, f fn(Int) Int, g fn(Int) Int) Int {\n\
         \tif n == 0 { 0 } else { f(g(n)) + both(n - 1, f, g) }\n\
         }\n\
         fn run(xs Array(Int), k Int) Int {\n\
         \tinner = fn(x) x * k\n\
         \tarray::fold(xs, 0, fn(a, x) a + inner(x)) + both(k, double, inner)\n\
         }\n\
         pub fn main() {\n\tprintln(run([1, 2, 3], 2))\n}\n",
    );
    let out = Command::new(env!("CARGO_BIN_EXE_scarlet"))
        .arg("dis")
        .arg("--stats")
        .arg(p.dir.join("loops.sca"))
        .output()
        .expect("spawn scarlet");
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    let clones: Vec<&str> = stdout
        .split("\n; fn#")
        .filter(|f| f.contains("; a clone of "))
        .collect();
    let [fold, both] = clones.as_slice() else {
        panic!("{stdout}")
    };
    for (clone, of, with, name) in [
        (
            fold,
            "scarlet/array.fold",
            ["main.fn", "main.inner"],
            "main.fold[fn[inner]](",
        ),
        (
            both,
            "main.both",
            ["main.double", "main.inner"],
            "main.both[double, inner](",
        ),
    ] {
        let line = clone.lines().nth(1).expect("it says what it is of");
        let names: Vec<&str> = line.split(' ').filter(|word| word.contains('.')).collect();
        assert_eq!(names, [of, &format!("{},", with[0]), with[1]], "{line}");
        assert!(clone.contains(&format!("fn {name}")), "{clone}");
        assert!(!clone.contains("closure"), "{clone}");
    }
    assert!(stdout.contains("called a clone 2"), "{stdout}");
    let toplevel = stdout.find("; toplevel").expect("it is listed");
    assert!(stdout.find("main.both[").is_some_and(|at| at < toplevel));
    let run = run_al("run", &p.dir.join("loops.sca"));
    assert_eq!(run.stdout, "24\n");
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
    assert_eq!(row.matches("IntAdd(give %1,").count(), 1, "{row}");
    assert!(!row.contains("ToString"), "{row}");
    let join = row
        .split_once("StringConcatMany(")
        .and_then(|(_, rest)| rest.split_once(')'))
        .expect("a join")
        .0;
    let parts: Vec<&str> = join.split(", ").collect();
    // The last of the two is where the name ends.
    let names = (parts.len(), parts[1], parts[4]);
    assert_eq!(names, (6, "%0", "give %0"), "{row}");
}

/// What a function goes on as behind its tests says whose it is.
#[test]
fn a_rest_says_what_it_is_of() {
    let p = Project::new("dis_rests");
    let src = "fn fib(n Int) Int { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }\n\
        pub fn main() {\n\tprintln(fib(5))\n}\n";
    p.write("fib.sca", src);
    let out = Command::new(env!("CARGO_BIN_EXE_scarlet"))
        .args(["dis", "--stats"])
        .arg(p.dir.join("fib.sca"))
        .output()
        .expect("spawn scarlet");
    let out = String::from_utf8_lossy(&out.stdout);
    let of = "\n; a rest of fn#0 main.fib\n; inlined: fn#0 main.fib, fn#2 main.fib\n";
    assert_eq!(out.matches(of).count(), 1, "{out}");
    assert!(out.contains("inlined tests 2, inlined itself 2"), "{out}");
}

/// A function that is handed the fields of a record says what it is a copy of.
#[test]
fn a_worker_says_what_it_is_handed() {
    let p = Project::new("dis_handed");
    let src = "type S {\n\ta Int\n\tb Int\n}\n\
        fn go(s S, n Int) S { if n == 0 { s } else { go(S(..s, a: s.a + s.b), n - 1) } }\n\
        pub fn main() {\n\tprintln(go(S(1, 2), 3).a)\n}\n";
    p.write("handed.sca", src);
    let out = Command::new(env!("CARGO_BIN_EXE_scarlet"))
        .arg("dis")
        .arg(p.dir.join("handed.sca"))
        .output()
        .expect("spawn scarlet");
    let out = String::from_utf8_lossy(&out.stdout);
    let of = "\n; fn#0 main.go that is handed the fields of a record\nfn main.go(%";
    assert_eq!(out.matches(of).count(), 1, "{out}");
    assert_eq!(out.matches("fn main.go(").count(), 2, "{out}");
}

/// A function that something is lent to says what it is a version of, and which parameters it is
/// lent.
#[test]
fn a_version_says_what_it_is_lent() {
    let p = Project::new("dis_versions");
    let src = "type L {\n\tC(h Int, t L)\n\tN\n}\n\
        fn size(n Int, l L) Int { match l {\n\tC(_, t) -> size(n + 1, t)\n\tN -> n\n} }\n\
        fn made(n Int) L { if n == 0 { N } else { C(n, made(n - 1)) } }\n\
        fn both(l L) (Int, L) { (size(0, l), l) }\n\
        pub fn main() {\n\tprintln(both(made(3)).0)\n}\n";
    p.write("lends.sca", src);
    let out = Command::new(env!("CARGO_BIN_EXE_scarlet"))
        .args(["dis", "--instrs"])
        .arg(p.dir.join("lends.sca"))
        .output()
        .expect("spawn scarlet");
    let out = String::from_utf8_lossy(&out.stdout);
    let at = out.find("; a version of fn#").expect("a version");
    let line = out[at..].lines().next().expect("a line");
    assert!(line.ends_with(" main.size that is lent %1"), "{line}");
    let of = line.trim_start_matches("; a version of ");
    let of = of.split(' ').next().expect("a function");
    assert!(out.contains(&format!("\n; {of}\n")), "{of}");
    assert!(out[at..].contains("FieldLent(r3, 1)"), "{out}");
    assert!(out.contains("Call2(fn#"), "{out}");
    assert!(out.contains(", lend r"), "{out}");
}
