//! Every function of the programs in the repository, and of the modules of the standard
//! library that they import.

use std::collections::BTreeSet;

use scarlet_core::compile::{Compiled, compile_text};

use scarlet_types::name::{ModuleKey, ValueName};

use super::*;
use crate::inline::{Cloned, Code, Parts, Passes, each};
use crate::program::{Typed, typed};
use crate::split::{Split, split};
use crate::testkit::programs::{Defs, files};
use crate::typed_ir::TypedFn;

/// A program's functions on their way through the simplifier, with what is found of each.
struct Checked<'t, 'a> {
    file: &'t std::path::Path,
    typed: &'t Typed<'a>,
    shapes: &'t Shapes,
    consts: Consts,
    /// The functions of the standard library that were seen. They are the same in every
    /// program, but for what is put in them.
    seen: &'t mut BTreeSet<String>,
    functions: &'t mut usize,
    changed: &'t mut usize,
    put: &'t mut usize,
    done: &'t mut Simplified,
    copies: &'t mut usize,
    rests: &'t mut usize,
}

impl Checked<'_, '_> {
    fn check(
        &mut self,
        what: &str,
        mut lowered: Lowered,
        body: Body,
        host: Option<Host<'_>>,
    ) -> (Lowered, Done) {
        let Checked { typed, shapes, .. } = *self;
        let what = format!("{}: {what}", self.file.display());
        let fields = |ty| match shapes.of(ty) {
            Some(shape) => {
                let all = 0..u16::try_from(shape.variants()).expect("a few");
                all.map(|v| shape.fields(v).expect("one of them")).collect()
            }
            None => Vec::new(),
        };
        let around = Around {
            pool: typed.pool(),
            shapes,
            quiet: QUIET,
        };
        let before = lowered.core.to_string();
        let hosts = host.is_some();
        let mut made = cells(&lowered.core);
        let mut check = |core: &CoreFn, locals: &TiVec<LocalId, RTy>| {
            let (pool, reached) = (typed.pool(), core.body.always_reached());
            let counted = count_alone(pool, shapes, locals, &reached, core.clone());
            let counted = counted.unwrap_or_else(|why| panic!("{what}: {why}\n{core}"));
            let body = match body {
                Body::Function | Body::Settled => ownership::Body::Function,
                Body::Toplevel => ownership::Body::Toplevel,
            };
            ownership::check(pool, &fields, &counted, body)
                .unwrap_or_else(|why| panic!("{what}: {why}\n{core}\n{counted}"));
            let now = cells(core);
            assert!(hosts || now <= made, "{what}: {now} after {made}\n{core}");
            made = now;
        };
        let consts = &mut self.consts;
        let done = walks(around, consts, &mut lowered, body, host, &mut check);
        self.done.add(&done.rules);
        *self.functions += 1;
        *self.changed += usize::from(lowered.core.to_string() != before);
        *self.put += usize::from(!done.has.holds.is_empty());
        (lowered, done)
    }
}

impl Passes for Checked<'_, '_> {
    type Error = std::convert::Infallible;

    fn lower(&mut self, code: Code) -> Result<Lowered, Self::Error> {
        let f = match code {
            Code::Function(f) => &self.typed.fns[f.index()].body,
            Code::Top(i) => &self.typed.tops[i],
        };
        Ok(self.typed.lowered(self.shapes, f).expect("it is lowered"))
    }

    fn walk_back(&mut self, lowered: Lowered) -> Result<Lowered, Self::Error> {
        let around = Around {
            pool: self.typed.pool(),
            shapes: self.shapes,
            quiet: QUIET,
        };
        let walked = walked_back(around, &mut self.consts, lowered, Body::Function);
        Ok(walked.expect("it is well made"))
    }

    fn simplify(
        &mut self,
        code: Code,
        lowered: Lowered,
        host: Option<Host<'_>>,
    ) -> Result<(Lowered, Done), Self::Error> {
        let Code::Function(f) = code else {
            return Ok(self.check("toplevel", lowered, Body::Toplevel, host));
        };
        let named = &self.typed.fns[f.index()];
        let what = format!("{}.{}", named.module, named.name);
        let first = named.module == ModuleKey::main()
            || host.is_some()
            || self.seen.insert(format!("{what} {}", lowered.core));
        Ok(match first {
            true => self.check(&what, lowered, Body::Function, host),
            false => (lowered, Done::default()),
        })
    }

    fn simplify_clone(
        &mut self,
        lowered: Lowered,
        host: Host<'_>,
    ) -> Result<Option<(Lowered, Done)>, Self::Error> {
        let most = host.most();
        let (simple, done) = self.check("a copy", lowered, Body::Function, Some(host));
        let full = held::most(&simple.core) > most;
        Ok((!full).then_some((simple, done)))
    }

    fn finish(&mut self, _: Code, _: Lowered, _: Done) -> Result<(), Self::Error> {
        Ok(())
    }

    fn split(
        &mut self,
        f: FuncIdx,
        simple: &Lowered,
        first: usize,
    ) -> Result<Option<Split>, Self::Error> {
        Ok(split(self.typed.pool(), simple, f, first).expect("it is well made"))
    }

    fn ends_quietly(&mut self, _: RTy) -> Result<bool, Self::Error> {
        Ok(true)
    }

    fn finish_rest(
        &mut self,
        _: FuncIdx,
        _: FuncIdx,
        _: Lowered,
        _: Done,
    ) -> Result<(), Self::Error> {
        *self.rests += 1;
        Ok(())
    }

    fn finish_clone(
        &mut self,
        _: FuncIdx,
        _: &Cloned,
        _: Lowered,
        _: Done,
    ) -> Result<(), Self::Error> {
        *self.copies += 1;
        Ok(())
    }
}

/// After each walk the checker finds nothing wrong, and where nothing is put in a function
/// there are no more places than before that make a cell or may make one.
#[test]
fn every_function_in_the_repository_is_right_after_each_walk() {
    let mut seen = BTreeSet::new();
    let (mut functions, mut changed, mut put) = (0, 0, 0);
    let mut done = Simplified::default();
    let (mut copies, mut rests) = (0, 0);
    for file in files() {
        let src = std::fs::read_to_string(&file).expect("a file");
        let Compiled::Runnable { analysis, .. } = compile_text(&src, None) else {
            continue;
        };
        let clean = analysis.modules().map(|m| m.checked.clean.as_ref());
        let clean: Vec<_> = clean.map(|m| m.expect("it is clean").module()).collect();
        let defs = Defs(&analysis);
        let main = ValueName {
            module: ModuleKey::main(),
            name: "main".into(),
        };
        let typed = typed(&clean, &defs, Some(&main)).or_else(|_| typed(&clean, &defs, None));
        let typed = typed.expect("it is translated");
        let shapes = typed.shapes();
        let mut consts = Consts::default();
        for c in typed.around(&shapes).consts {
            consts.add(c.clone()).expect("there is room");
        }
        let lowered = |f: &TypedFn| typed.lowered(&shapes, f).expect("it is lowered");
        let tops = clean.iter().zip(&typed.tops);
        let tops: Vec<_> = tops.map(|(m, f)| (m.key.clone(), lowered(f))).collect();
        let bodies = typed.fns.iter();
        let bodies = bodies.map(|f| (f.module.clone(), lowered(&f.body)));
        let parts = Parts::new(bodies.collect(), &tops, typed.main);
        let mut checked = Checked {
            file: &file,
            typed: &typed,
            shapes: &shapes,
            consts,
            seen: &mut seen,
            functions: &mut functions,
            changed: &mut changed,
            put: &mut put,
            done: &mut done,
            copies: &mut copies,
            rests: &mut rests,
        };
        let Ok(()) = each(parts, tops, &mut checked);
    }
    let found = format!("{functions} {changed} {put} {copies} {rests}");
    let many = functions > 1000 && changed > 400 && put > 300 && copies > 50 && rests > 40;
    assert!(many, "{found}");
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
        "inlined small",
        "inlined one call",
        "inlined handed a lambda",
        "inlined lambda",
        "inlined lambda made once",
        "inlined tests",
        "inlined in a ring",
        "inlined itself",
        "sum",
        "called by name",
        "called a clone",
    ] {
        let mut counts = text.split(", ").filter_map(|of| of.strip_prefix(rule));
        let used = counts.any(|n| n.trim().parse::<usize>().is_ok());
        assert!(used, "{rule} is never used: {text}");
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
