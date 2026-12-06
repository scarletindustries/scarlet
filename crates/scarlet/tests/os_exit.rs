//! `os::exit` ends the program with an exit code.

mod common;

use std::io::Write;
use std::process::{Command, Stdio};

use common::run_source;

#[track_caller]
fn exits(body: &str, code: i32, stdout: &str) {
    let source = format!("import scarlet/os\n\n{body}");
    let out = run_source("run", &source);
    assert_eq!(out.code, Some(code), "{source}\n{}", out.stderr);
    assert_eq!(out.stdout, stdout, "{source}");
    assert_eq!(out.stderr, "", "{source}");
}

#[test]
fn it_ends_the_program_and_keeps_what_was_printed() {
    exits(
        "pub fn main() {\n\tprintln(\"a\")\n\tNil = os::exit(3)\n\tprintln(\"b\")\n}\n",
        3,
        "a\n",
    );
    exits("pub fn main() {\n\tos::exit(0)\n}\n", 0, "");
}

#[test]
fn a_code_that_is_no_byte_is_255() {
    for (code, want) in [
        ("255", 255),
        ("256", 255),
        ("-1", 255),
        ("9223372036854775807 * 9223372036854775807", 255),
    ] {
        exits(
            &format!("pub fn main() {{\n\tos::exit({code})\n}}\n"),
            want,
            "",
        );
    }
}

/// It is a value of whatever type is needed where it stands.
#[test]
fn it_stands_for_any_type() {
    let src = "fn pair(n Int) (Int, String) {\n\
               \tif n > 5 {\n\t\tos::exit(n)\n\t} else {\n\t\t(n, \"ok\")\n\t}\n}\n\n\
               fn half(n Int) Float {\n\
               \tif n > 5 {\n\t\tos::exit(n)\n\t} else {\n\t\t0.5\n\t}\n}\n\n\
               pub fn main() {\n\
               \tprintln(pair(1))\n\
               \tprintln(half(2))\n\
               \t(n, s) = pair(CALL)\n\
               \tprintln(\"${n}${s}${half(8)}\")\n}\n";
    exits(&src.replace("CALL", "7"), 7, "(1, ok)\n0.5\n");
    exits(&src.replace("CALL", "2"), 8, "(1, ok)\n0.5\n");
}

#[test]
fn it_ends_a_recursion() {
    let src = "fn down(n Int) Int {\n\
               \tif n == 0 {\n\t\tos::exit(9)\n\t} else {\n\t\t1 + down(n - 1)\n\t}\n}\n\n\
               pub fn main() {\n\tprintln(down(1000))\n}\n";
    exits(src, 9, "");
}

#[test]
fn it_ends_the_repl() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_scarlet"))
        .arg("repl")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn the repl");
    {
        let mut stdin = child.stdin.take().expect("stdin");
        let entries = b"import scarlet/os\nprintln(\"before\")\nos::exit(7)\nprintln(\"after\")\n";
        stdin.write_all(entries).expect("write stdin");
    }
    let out = common::wait_or_kill(child, common::CHILD_TIMEOUT_SECS);
    assert_eq!(out.status.code(), Some(7));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("before") && !stdout.contains("after"),
        "{stdout}"
    );
}
