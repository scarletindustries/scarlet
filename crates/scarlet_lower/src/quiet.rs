//! Which types nobody can tell the end of a value of.
//!
//! When the last reference to a value is given up, its space is free again, and a handle that it
//! held is closed, which a program can see. So a value ends quietly when its type says that it
//! holds no handle. A function may have captured one, a variable may stand for one, and of what
//! the host makes only plain data holds none.

use std::cell::LazyCell;
use std::collections::{BTreeMap, HashMap, HashSet};

use scarlet_ir::TypeId;
use scarlet_ir::rty::{ForeignRTy, RTy, ResolvedPool};
use scarlet_types::def::TypeBody;
use scarlet_types::known::Known;
use scarlet_types::name::{ModuleKey, TypeName};
use scarlet_types::ty::Type;

use crate::program::TypeDefs;

pub(crate) struct Quiet<'a> {
    pub pool: &'a ResolvedPool,
    defs: &'a dyn TypeDefs,
    /// What the type `id` is called.
    name: &'a dyn Fn(TypeId) -> Option<&'a TypeName>,
    /// The host's types that are plain data.
    data: LazyCell<HashSet<TypeName>>,
    types: BTreeMap<RTy, bool>,
    /// Whether a value of the type of that name ends quietly when what its arguments stand for
    /// does.
    names: HashMap<&'a TypeName, bool>,
}

impl<'a> Quiet<'a> {
    pub(crate) fn new(
        pool: &'a ResolvedPool,
        defs: &'a dyn TypeDefs,
        name: &'a dyn Fn(TypeId) -> Option<&'a TypeName>,
    ) -> Quiet<'a> {
        Quiet {
            pool,
            defs,
            name,
            data: LazyCell::new(data),
            types: BTreeMap::new(),
            names: HashMap::new(),
        }
    }

    /// Whether a value of type `t` ends quietly. Each type is looked at once, behind its parts.
    pub(crate) fn is(&mut self, t: RTy) -> Result<bool, ForeignRTy> {
        let mut work = vec![t];
        while let Some(t) = work.last().copied() {
            if self.types.contains_key(&t) {
                work.pop();
                continue;
            }
            let quiet = match self.pool.parts(t)? {
                None => false,
                Some(parts) => {
                    let found = work.len();
                    let new = parts.iter().filter(|part| !self.types.contains_key(part));
                    work.extend(new);
                    if work.len() > found {
                        continue;
                    }
                    let quiet = parts.iter().all(|part| self.types.get(part) == Some(&true));
                    match self.pool.con_id(t)? {
                        Some(id) if quiet => (self.name)(id).is_some_and(|n| self.is_called(n)),
                        Some(_) | None => quiet,
                    }
                }
            };
            self.types.insert(t, quiet);
        }
        Ok(self.types.get(&t) == Some(&true))
    }

    /// What [`Self::names`] says of `name`. Every name that is come to from it is looked at once,
    /// and what one that is not quiet is held by is not either.
    fn is_called(&mut self, name: &'a TypeName) -> bool {
        if let Some(quiet) = self.names.get(name) {
            return *quiet;
        }
        let mut seen = HashSet::from([name]);
        let mut holders: HashMap<&TypeName, Vec<&TypeName>> = HashMap::new();
        let mut loud = Vec::new();
        let mut work = vec![name];
        while let Some(name) = work.pop() {
            let Some(held) = self.held(name) else {
                loud.push(name);
                continue;
            };
            for of in held {
                match self.names.get(of) {
                    Some(true) => {}
                    Some(false) => loud.push(name),
                    None => {
                        holders.entry(of).or_default().push(name);
                        if seen.insert(of) {
                            work.push(of);
                        }
                    }
                }
            }
        }
        while let Some(name) = loud.pop() {
            if seen.remove(name) {
                self.names.insert(name, false);
                loud.extend(holders.remove(name).unwrap_or_default());
            }
        }
        self.names.extend(seen.into_iter().map(|name| (name, true)));
        self.names.get(name) == Some(&true)
    }

    /// The types that the type called `name` is made of, or `None` when it may hold something else
    /// than values of those and of its arguments.
    fn held(&self, name: &TypeName) -> Option<Vec<&'a TypeName>> {
        let mut names = Vec::new();
        let variants = match &self.defs.type_def(name)?.body {
            TypeBody::Variants { variants, .. } => variants,
            TypeBody::External { .. } if self.data.contains(name) => return Some(names),
            TypeBody::External { .. } | TypeBody::Alias(_) => return None,
        };
        let fields = variants.iter().flat_map(|v| &v.fields);
        let mut types: Vec<&Type> = fields.map(|f| &f.ty).collect();
        while let Some(ty) = types.pop() {
            match ty {
                Type::Var(_) => {}
                Type::Fn { .. } => return None,
                Type::Tuple(elems) => types.extend(elems.iter()),
                Type::Named { name, args } => {
                    names.push(name);
                    types.extend(args.iter());
                }
            }
        }
        Some(names)
    }
}

fn data() -> HashSet<TypeName> {
    let Known {
        int,
        float,
        string,
        array,
        binary,
        ..
    } = Known::new();
    let map = ModuleKey::for_stdlib(&vec!["scarlet".to_string(), "map".to_string()]);
    let map = TypeName::new(map, "Map".into());
    HashSet::from([int, float, string, array, binary, map])
}

#[cfg(test)]
mod tests;
