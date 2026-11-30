//! Every function of the programs in the repository, and of the modules of the standard
//! library that they import.

use std::collections::BTreeSet;

use scarlet_core::compile::{Compiled, compile_text};

use super::*;
use crate::perceus::perceus;
use crate::program::typed;
use crate::testkit::programs::{Defs, files};

/// After each walk the checker finds nothing wrong, and there are no more places than
/// before that make a cell or may make one.
#[test]
fn every_function_in_the_repository_is_right_after_each_walk() {
    let mut seen = BTreeSet::new();
    let (mut functions, mut changed) = (0, 0);
    let mut done = Simplified::default();
    for file in files() {
        let src = std::fs::read_to_string(&file).expect("a file");
        let Compiled::Runnable { analysis, .. } = compile_text(&src, None) else {
            continue;
        };
        let clean = analysis.modules().map(|m| m.checked.clean.as_ref());
        let clean: Vec<_> = clean.map(|m| m.expect("it is clean").module()).collect();
        let defs = Defs(&analysis);
        let typed = typed(&clean, &defs, None).expect("it is translated");
        let shapes = typed.shapes();
        let mut consts = Consts::default();
        for c in typed.around(&shapes).consts {
            consts.add(c.clone()).expect("there is room");
        }
        let fields = |ty| match shapes.of(ty) {
            Some(shape) => {
                let all = 0..u16::try_from(shape.variants()).expect("a few");
                all.map(|v| shape.fields(v).expect("one of them")).collect()
            }
            None => Vec::new(),
        };
        let fns = typed
            .fns
            .iter()
            .map(|f| (f.module.as_str(), f.name.as_str(), &f.body, Body::Function));
        let tops = typed.tops.iter().map(|f| ("main", "", f, Body::Toplevel));
        for (module, name, f, body) in fns.chain(tops) {
            // One of the standard library is the same in every program.
            if module != "main" && !seen.insert(format!("{module}.{name}.{:?}", f.binds)) {
                continue;
            }
            let what = format!("{}: {module}.{name}", file.display());
            let mut lowered = typed.lowered(&shapes, f).expect("it is lowered");
            let around = Around {
                pool: typed.pool(),
                shapes: &shapes,
            };
            let before = lowered.core.to_string();
            let mut made = cells(&lowered.core);
            let mut check = |core: &CoreFn, locals: &TiVec<LocalId, RTy>| {
                let reached = core.body.always_reached();
                let counted = perceus(typed.pool(), &shapes, locals, &reached, core.clone());
                let counted = counted.unwrap_or_else(|why| panic!("{what}: {why}\n{core}"));
                let body = match body {
                    Body::Function => ownership::Body::Function,
                    Body::Toplevel => ownership::Body::Toplevel,
                };
                let needed = ownership::Drops::Needed;
                ownership::check(typed.pool(), &fields, &counted, body, needed)
                    .unwrap_or_else(|why| panic!("{what}: {why}\n{core}\n{counted}"));
                let now = cells(core);
                assert!(now <= made, "{what}: {now} after {made}\n{core}");
                made = now;
            };
            done.add(&walks(around, &mut consts, &mut lowered, body, &mut check));
            functions += 1;
            changed += usize::from(lowered.core.to_string() != before);
        }
    }
    assert!(functions > 1000 && changed > 400, "{functions} {changed}");
    let text = done.to_string();
    for rule in [
        "copy",
        "known part",
        "common",
        "known variant",
        "known bool",
        "flipped",
        "flattened",
        "threaded",
        "moved",
        "rebuilt",
        "dead",
        "negated",
        "folded",
        "merged",
        "one jump",
        "bits",
    ] {
        assert!(text.contains(rule), "{rule} is never used: {text}");
    }
}

/// How many places make a cell, or may make one as an update may.
fn cells(f: &CoreFn) -> usize {
    let text = f.to_string();
    let made = |l: &&str| {
        l.contains(" = MakeTuple(")
            || l.contains(" = MakeArray(")
            || l.contains(" = update ")
            || l.contains(" = closure ")
            || (l.contains(" = ctor ") && !l.ends_with("()"))
    };
    text.lines().filter(made).count()
}
