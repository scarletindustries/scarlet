//! The functions that a program cannot run.
//!
//! A program has the whole of each module that it imports, and of the standard library it most often
//! uses a little. A function of that which nothing names is not compiled. All of the program's own are,
//! so that `scarlet dis` lists them.

use std::collections::HashMap;

use scarlet_check::typed::{Expr, ExprKind, FnBody, TypedModule, Var};
use scarlet_ir::intrinsic::Intrinsic;
use scarlet_types::name::ValueName;

use crate::program::Runs;

/// What a program can come to.
pub(crate) struct Reach<'m> {
    /// The functions of the standard library that it cannot.
    left: HashMap<ValueName, &'m Expr>,
    /// Whether it may put something in a map. Then the order of that may go by the ids of types.
    sets_maps: bool,
}

impl<'m> Reach<'m> {
    pub(crate) fn of(modules: &[&'m TypedModule]) -> Reach<'m> {
        let mut left = HashMap::new();
        let mut work: Vec<&Expr> = Vec::new();
        for m in modules {
            work.extend(m.consts.iter().map(|c| &c.value));
            m.statements
                .iter()
                .for_each(|s| s.for_each_expr(&mut |e| work.push(e)));
            for f in &m.functions {
                let FnBody::Expr(body) = &f.body else {
                    continue;
                };
                if m.key.is_stdlib() {
                    let module = m.key.clone();
                    let name = f.name.clone();
                    left.insert(ValueName { module, name }, body);
                } else {
                    work.push(body);
                }
            }
        }
        let mut sets_maps = false;
        while let Some(e) = work.pop() {
            e.walk(&mut |e| {
                if let ExprKind::Var(Var::Fn(name)) = &e.kind {
                    work.extend(left.remove(name));
                }
                sets_maps |= matches!(&e.kind, ExprKind::Var(Var::Builtin(Intrinsic::MapSet)));
            });
        }
        Reach { left, sets_maps }
    }

    /// Whether the function `name` may run.
    pub(crate) fn runs(&self, name: &ValueName) -> Runs {
        match self.left.contains_key(name) {
            true => Runs::No,
            false => Runs::Yes,
        }
    }

    pub(crate) fn sets_maps(&self) -> bool {
        self.sets_maps
    }
}
