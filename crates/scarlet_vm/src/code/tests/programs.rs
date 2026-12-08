//! Every function of the programs in the repository, for the tests of the
//! passes, and a test of the functions themselves.

use scarlet_ir::core_ir::{FuncIdx, LoweredFn, Origin, Program, Results, verify};

use super::super::ins::{Makes, Role, VReg};
use super::super::live::settle;
use super::super::translate::{Cells, Draft, Step, translate};
use super::super::{Atom, CoreExpr, CoreFn, PIECE, Source, Tables, literals};
use super::mutants::{emptied, put};
use super::{SHAPES, program};

/// The checker that `scarlet_lower`'s tests have.
#[path = "../../../../scarlet_lower/src/rc/tests/types.rs"]
mod types;

/// The changes that `scarlet_lower`'s tests make.
#[path = "../../../../scarlet_lower/src/rc/tests/changes.rs"]
pub(super) mod changes;

/// Give `check` the draft of every function of `program`, which says whether it
/// fits. One that does not is given again with its literals in pieces.
pub(super) fn each_draft(
    program: &Program,
    what: &str,
    check: &mut impl FnMut(Draft, &str) -> bool,
) -> usize {
    let source = &Source::new(program).expect("a whole program");
    let mut checked = 0;
    let mut one = |f: &LoweredFn, this: Option<FuncIdx>| {
        let what = format!("{what}: {}.{}", f.module, f.name);
        let mut tables = Tables::default();
        let Ok(d) = translate(source, &f.core, this, f.lent(), Cells::Whole, &mut tables) else {
            return;
        };
        if !check(d, &what) {
            let pieces = literals::in_pieces(&f.core, &program.pool, PIECE);
            let core = pieces.unwrap_or_else(|| panic!("{what} does not fit"));
            let d = translate(source, &core, this, f.lent(), Cells::Whole, &mut tables);
            assert!(check(d.expect("it loads"), &what), "{what} does not fit");
        }
        checked += 1;
    };
    for (f, i) in (&program.fns).into_iter().zip(0..) {
        one(f, Some(FuncIdx(i)));
    }
    for f in program.inits.iter().chain([&program.toplevel]) {
        one(f, None);
    }
    checked
}

/// Give `each` every program in the repository that is one file, with its name,
/// and the one of [`SHAPES`].
pub(in super::super) fn every_program(each: &mut impl FnMut(&Program, &str)) {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files = Vec::new();
    for dir in ["examples", "crates/scarlet/tests/programs"] {
        let all = std::fs::read_dir(root.join(dir)).expect("a directory");
        files.extend(all.map(|f| f.expect("a file").path()));
    }
    let benches = std::fs::read_dir(root.join("benches")).expect("a directory");
    for dir in benches.map(|f| f.expect("a file").path()) {
        if let Some(name) = dir.file_name() {
            files.push(dir.join(name).with_extension("sca"));
        }
    }
    let mut programs = 0;
    for path in files {
        if path.extension().is_none_or(|e| e != "sca") {
            continue;
        }
        let Ok(src) = std::fs::read_to_string(&path) else {
            continue;
        };
        let result = scarlet_core::compile::compile_text(&src, None);
        if let Some(program) = result.into_runnable() {
            programs += 1;
            each(&program, &path.display().to_string());
        }
    }
    assert!(programs > 60, "{programs} programs");
    each(&program(SHAPES), "shapes");
    each(&program(&whole_library()), "the standard library");
}

/// A program that names every function of the standard library, so that it has them all.
fn whole_library() -> String {
    let std = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../scarlet_core/src/std");
    let (mut imports, mut named) = (String::new(), String::new());
    for path in scarlet_core::module::stdlib_modules() {
        let file = std.join(path.join("/")).with_extension("sca");
        let text = std::fs::read_to_string(file).expect("a module");
        let alias = path.join("_");
        // The prelude is imported as it is, and what it has are built in.
        if path.len() > 1 {
            imports += &format!("import {} as {alias}\n", path.join("/"));
            for line in text.lines().filter_map(|l| l.strip_prefix("pub fn ")) {
                let name = line.split('(').next().expect("a name");
                named += &format!("\tkeep({alias}::{name})\n");
            }
        }
    }
    assert!(named.lines().count() > 300, "{named}");
    format!("{imports}fn keep(x a) Nil {{ println(x) }}\npub fn main() {{\n{named}}}\n")
}

/// Give `check` the draft of every function of every program in the repository
/// that is one file, and of the stdlib modules they import.
pub(in super::super) fn every_draft(check: &mut impl FnMut(Draft, &str) -> bool) {
    let mut functions = 0;
    every_program(&mut |program, what| functions += each_draft(program, what, check));
    assert!(functions > 3000, "{functions} functions");
}

/// The functions that a closure is made of in `e`.
fn made_of(e: &CoreExpr) -> Vec<FuncIdx> {
    let mut made = Vec::new();
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        match e {
            CoreExpr::Let { rhs, body, .. } => {
                if let Atom::Closure { func_idx, .. } = rhs {
                    made.push(*func_idx);
                }
                work.push(body);
            }
            CoreExpr::SetGlobal { body, .. }
            | CoreExpr::LetParts { body, .. }
            | CoreExpr::Drop { body, .. }
            | CoreExpr::Open { body, .. } => work.push(body),
            CoreExpr::Join { cont, body, .. } => work.extend([&**cont, &**body]),
            CoreExpr::Switch { cases, default, .. } => {
                work.extend(cases.arms());
                work.extend(default.as_deref());
            }
            CoreExpr::If {
                then: a, els: b, ..
            }
            | CoreExpr::Probe {
                hit: a, miss: b, ..
            } => work.extend([&**a, &**b]),
            CoreExpr::NoArm
            | CoreExpr::Ret(_)
            | CoreExpr::RetParts(_)
            | CoreExpr::TailCall { .. }
            | CoreExpr::Jump { .. } => {}
        }
    }
    made
}

/// Nothing makes a closure of a clone, a rest or a version, and those are the last functions.
#[test]
fn no_closure_is_of_a_clone() {
    let (mut clones, mut closures) = (0, 0);
    let made = |f: &LoweredFn| f.origin != Origin::Source;
    every_program(&mut |program, what| {
        let all: Vec<&LoweredFn> = (&program.fns).into_iter().collect();
        let versions = all.iter().filter(|f| f.borrows.is_some()).count();
        let (all, last) = all.split_at(all.len() - versions);
        assert!(last.iter().all(|f| f.borrows.is_some()), "{what}");
        let workers = all
            .iter()
            .filter(|f| f.core.results != Results::One)
            .count();
        let (all, last) = all.split_at(all.len() - workers);
        assert!(
            last.iter().all(|f| f.core.results != Results::One),
            "{what}"
        );
        let of_program = all.iter().filter(|f| made(f)).count();
        let (_, last) = all.split_at(all.len() - of_program);
        assert!(last.iter().all(|f| made(f)), "{what}");
        clones += of_program;
        let tops = program.inits.iter().chain([&program.toplevel]);
        let each = (&program.fns).into_iter();
        for f in each.chain(tops) {
            for of in made_of(&f.core.body) {
                let of = program.fns.get(of).expect("it is there");
                let own = !made(of) && of.borrows.is_none();
                assert!(own, "{what}: {}", f.name);
                closures += 1;
            }
        }
    });
    assert!(clones > 100 && closures > 1000, "{clones} {closures}");
}

/// Every function that the compiler makes gives up each value it owns once, on
/// every way through it, and every jump goes to a join around it with what that
/// takes. The same of its literals in pieces.
#[test]
fn every_program_gives_up_each_value_once() {
    let (mut functions, mut joins, mut cut) = (0, 0, [0; 3]);
    every_program(&mut |program, what| {
        let pool = &program.pool;
        verify(program).unwrap_or_else(|why| panic!("{what}: {why}"));
        let check = |f: &CoreFn, what: &str| {
            types::types(pool, f).unwrap_or_else(|why| panic!("{what}: {why}\n{f}"));
        };
        // One in which only the function that is cut does anything.
        let mut holds = emptied(program);
        let tops = program.inits.iter().chain([&program.toplevel]);
        let tops = tops.map(|f| (f, None));
        let all = (&program.fns).into_iter().zip(0..);
        let all = all.map(|(f, i)| (f, Some(FuncIdx(i))));
        for (f, at) in all.chain(tops) {
            let what = format!("{what}: {}.{}", f.module, f.name);
            check(&f.core, &what);
            functions += 1;
            joins += f.core.to_string().matches("join j").count();
            for (piece, times) in [32, 5, 2].into_iter().zip(&mut cut) {
                if let Some(cut_up) = literals::in_pieces(&f.core, pool, piece) {
                    let what = format!("{what} in pieces of {piece}");
                    check(&cut_up, &what);
                    put(&mut holds, at, cut_up);
                    verify(&holds).unwrap_or_else(|why| panic!("{what}: {why}"));
                    let mut empty = f.core.clone();
                    empty.body = CoreExpr::NoArm;
                    put(&mut holds, at, empty);
                    *times += 1;
                }
            }
        }
    });
    assert!(
        functions > 3000 && joins > 1000 && cut[0] > 0 && cut[0] < cut[1] && cut[2] > 200,
        "{functions} {joins} {cut:?}"
    );
}

/// The operands of each step that are read, and whether each is handed on with the register's
/// reference.
fn taken(d: &Draft) -> Vec<Vec<(VReg, bool)>> {
    let operands = |step: &Step| {
        let mut all = Vec::new();
        step.operands(&d.lists, &mut |v, role| match role {
            Role::Take | Role::Pass { moved: true } => all.push((v, true)),
            Role::Look | Role::End(_) | Role::Share | Role::Pass { moved: false } => {
                all.push((v, false))
            }
            Role::Drop | Role::Write { .. } | Role::WriteOnHit { .. } => {}
        });
        all
    };
    d.steps.iter().map(operands).collect()
}

/// The loader hands on what has a count as the compiler says, in every function.
#[test]
fn the_loader_takes_what_the_compiler_gives() {
    let (mut given, mut copied) = (0, 0);
    every_draft(&mut |mut d, what| {
        let marks = taken(&d);
        if settle(&mut d).is_err() {
            return false;
        }
        for (marks, found) in marks.iter().zip(taken(&d)) {
            assert_eq!(marks.len(), found.len(), "{what}");
            for ((v, mark), (w, found)) in marks.iter().zip(found) {
                assert_eq!(*v, w, "{what}");
                if d.kinds[v.0 as usize] != Some(Makes::NoCell) {
                    assert_eq!(*mark, found, "{what}: {v:?}");
                    given += usize::from(found);
                    copied += usize::from(!found);
                }
            }
        }
        true
    });
    assert!(given > 20_000 && copied > 15_000, "{given} {copied}");
}
