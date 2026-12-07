//! Every test program that is one file and needs nothing but itself, run as it is and with no
//! function in the place of a call of it.

use std::collections::BTreeMap;

use scarlet_vm::{Audit, Counts, OsHost};

mod common;

/// What a program prints, and how often it ran each kind of instruction.
fn run(src: &str, what: &str) -> Option<(String, Counts)> {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{what}: {:?}", result.diagnostics());
    let program = result.into_runnable().expect("a clean compile is runnable");
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let counts = scarlet_vm::run_counted(&program, &mut host, Audit::AtEnd).ok()?;
    let out = String::from_utf8(std::mem::take(host.out()));
    Some((out.expect("println writes UTF-8"), counts))
}

#[test]
fn every_program_prints_the_same_with_its_functions_apart() {
    // The front end goes as deep as a chain of backpasses, which is further in with each lambda
    // of it in a branch.
    let large = std::thread::Builder::new().stack_size(64 << 20);
    let ran = large.spawn(each_prints_the_same).expect("a thread");
    ran.join().expect("each prints the same");
}

fn each_prints_the_same() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../scarlet/tests/programs");
    let mut files: Vec<_> = std::fs::read_dir(dir)
        .expect("the programs are there")
        .map(|file| file.expect("a file").path())
        .collect();
    files.sort();
    let mut ops: BTreeMap<&str, u64> = BTreeMap::new();
    let mut programs = 0;
    for path in files {
        let what = path.display().to_string();
        let src = std::fs::read_to_string(&path).expect("it is text");
        // One that uses what the VM does not run yet stops.
        let Some((want, counts)) = run(&src, &what) else {
            continue;
        };
        programs += 1;
        let (got, apart) = run(&common::apart(&src), &what).expect("it does not stop either");
        assert_eq!(got, want, "{what}");
        for (op, n) in counts.ops.iter().chain(&apart.ops) {
            *ops.entry(op).or_default() += n;
        }
    }
    assert!(programs > 30, "{programs} programs");
    for op in [
        "DropWide",
        "TailCallValueWide",
        "IntNeK",
        "JumpUnlessFloat",
        "Switch",
        "CallValueFew",
        "CallValue",
        "TailCallValueFew",
        "Call4",
        "RetClosure",
    ] {
        assert!(ops[op] > 0, "no program runs {op}");
    }
}
