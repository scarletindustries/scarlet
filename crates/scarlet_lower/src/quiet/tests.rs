use super::*;
use std::cell::Cell;

use crate::testkit::Dice;
use scarlet_ir::rty::{PrimIds, Repr};
use scarlet_syntax::span::Span;
use scarlet_types::def::{FieldDef, TypeDef, VariantDef};
use scarlet_types::name::Name;
use scarlet_types::ty::TypeVar;

const NOWHERE: Span = Span {
    start_line: 0,
    start_column: 0,
    end_line: 0,
    end_column: 0,
};

struct Defs {
    all: Vec<TypeDef>,
    /// How often one was asked for.
    asked: Cell<usize>,
}

impl Defs {
    fn new(all: Vec<TypeDef>) -> Self {
        let asked = Cell::new(0);
        Defs { all, asked }
    }
}

impl TypeDefs for Defs {
    fn type_def(&self, name: &TypeName) -> Option<&TypeDef> {
        self.asked.set(self.asked.get() + 1);
        self.all.iter().find(|def| def.name == *name)
    }
}

fn name(module: &[&str], of: &str) -> TypeName {
    let path: Vec<String> = module.iter().map(|s| s.to_string()).collect();
    TypeName::new(ModuleKey::for_stdlib(&path), of.into())
}

fn def(name: TypeName, body: TypeBody) -> TypeDef {
    TypeDef {
        name,
        params: Vec::new(),
        body,
        public: false,
        doc: None,
        span: NOWHERE,
    }
}

/// A type with a constructor for each of `variants`, which has fields of those types.
fn of(of: &str, variants: Vec<Vec<Type>>) -> TypeDef {
    let variants = variants.into_iter().map(|fields| VariantDef {
        name: Name::from("V"),
        fields: fields
            .into_iter()
            .map(|ty| FieldDef {
                label: Name::from("f"),
                ty,
                span: NOWHERE,
            })
            .collect(),
        doc: None,
        span: NOWHERE,
    });
    let body = TypeBody::Variants {
        variants: variants.collect(),
        constructors_public: true,
        variance: Vec::new(),
    };
    def(name(&["scarlet", "own"], of), body)
}

fn external(module: &[&str], of: &str) -> TypeDef {
    let variance = Vec::new();
    def(name(module, of), TypeBody::External { variance })
}

fn own(of: &str) -> Type {
    Type::named(name(&["scarlet", "own"], of), Vec::new())
}

fn prelude(of: &str, args: Vec<Type>) -> Type {
    Type::named(name(&["scarlet"], of), args)
}

/// Each type of these, by its place, and what is asked of it: whether it ends quietly.
#[test]
fn a_type_is_quiet_when_it_can_hold_no_handle() {
    let int = || prelude("Int", Vec::new());
    let server = || Type::named(name(&["scarlet", "net"], "Server"), Vec::new());
    let var = || {
        Type::Var(TypeVar {
            id: 0,
            name: None,
            constraint: None,
        })
    };
    let map = Type::named(name(&["scarlet", "map"], "Map"), vec![int(), own("Tree")]);
    let defs = Defs::new(vec![
        external(&["scarlet"], "Int"),
        external(&["scarlet"], "Float"),
        external(&["scarlet"], "String"),
        external(&["scarlet"], "Array"),
        external(&["scarlet"], "Binary"),
        external(&["scarlet", "map"], "Map"),
        external(&["scarlet", "net"], "Server"),
        // Called as one of those, and something else.
        external(&["scarlet", "own"], "Map"),
        of("Empty", vec![]),
        of("Plain", vec![vec![], vec![]]),
        of("Point", vec![vec![int(), prelude("Float", Vec::new())]]),
        of(
            "Tree",
            vec![vec![], vec![prelude("Array", vec![own("Tree")])]],
        ),
        of(
            "Table",
            vec![vec![map, Type::tuple(vec![own("Point"), var()])]],
        ),
        of("Open", vec![vec![], vec![server()]]),
        of(
            "Deep",
            vec![vec![int()], vec![Type::tuple(vec![int(), own("Back")])]],
        ),
        of(
            "Back",
            vec![vec![prelude("Array", vec![own("Deep")]), own("Open")]],
        ),
        of("Call", vec![vec![Type::function(vec![int()], int())]]),
        of("Param", vec![vec![prelude("Array", vec![server()])]]),
        of("Lost", vec![vec![own("Nowhere")]]),
        def(name(&["scarlet", "own"], "Alias"), TypeBody::Alias(int())),
    ]);
    let names: Vec<TypeName> = defs.all.iter().map(|def| def.name.clone()).collect();
    let mut pool = ResolvedPool::new(PrimIds::default());
    let mut types: Vec<RTy> = Vec::new();
    for id in 0..names.len() {
        let id = TypeId(i32::try_from(id).unwrap());
        types.push(pool.mk_con(id, Repr::Counted, &[]).unwrap());
    }
    let at = |of: &str| names.iter().position(|n| **n.name() == *of).unwrap();
    let id = |of: &str| TypeId(i32::try_from(at(of)).unwrap());
    let own_map = types[names.iter().rposition(|n| **n.name() == *"Map").unwrap()];
    let [int, server] = ["Int", "Server"].map(|of| types[at(of)]);
    let variable = pool.mk_bound(0).unwrap();
    let function = pool.mk_fun(&[int], int).unwrap();
    let nowhere = pool.mk_con(TypeId(1000), Repr::Counted, &[]).unwrap();
    let mut con = |of: &str, args: &[RTy]| pool.mk_con(id(of), Repr::Counted, args).unwrap();
    let ints = con("Array", &[int]);
    let deep = con("Map", &[int, ints]);
    let servers = con("Array", &[server]);
    let in_table = con("Table", &[servers]);
    let table = con("Table", &[deep]);
    let of_calls = con("Array", &[function]);
    let of_any = con("Map", &[int, variable]);
    let pair = pool.mk_tuple(&[int, table]).unwrap();
    let odd = pool.mk_tuple(&[int, in_table]).unwrap();
    let none = pool.mk_tuple(&[]).unwrap();
    let find = |id: TypeId| usize::try_from(id.0).ok().and_then(|at| names.get(at));
    let mut quiet = Quiet::new(&pool, &defs, &find);
    let mut check = |t: RTy, is: bool, what: &str| {
        // It says the same when it is asked again.
        for _ in 0..2 {
            assert_eq!(quiet.is(t), Ok(is), "{what}");
        }
    };
    for (name, t) in names.iter().zip(&types) {
        let loud = [
            "Server", "Open", "Deep", "Back", "Call", "Param", "Lost", "Alias",
        ];
        let is = !loud.contains(&name.name().as_ref()) && *t != own_map;
        check(*t, is, name.name().as_ref());
    }
    for (what, t) in [
        ("ints", ints),
        ("deep", deep),
        ("table", table),
        ("pair", pair),
        ("none", none),
    ] {
        check(t, true, what);
    }
    for (what, t) in [
        ("variable", variable),
        ("function", function),
        ("nowhere", nowhere),
        ("servers", servers),
        ("in a table", in_table),
        ("calls", of_calls),
        ("any", of_any),
        ("odd", odd),
    ] {
        check(t, false, what);
    }
    let foreign = RTy(10_000);
    assert_eq!(quiet.is(foreign), Err(ForeignRTy(foreign)));
}

/// Types that hold one another at random, and a few that hold a handle. A type is quiet when none
/// that it comes to holds one, whichever is asked about first, and each definition is read once.
#[test]
fn each_type_is_looked_at_once() {
    let mut mixed = 0;
    for seed in 0..400 {
        let mut dice = Dice(seed);
        let n = 1 + dice.below(30);
        let call = |i: usize| format!("T{i}");
        let mut holds: Vec<Vec<usize>> = Vec::new();
        let mut handle = Vec::new();
        for _ in 0..n {
            holds.push((0..dice.below(4)).map(|_| dice.below(n)).collect());
            handle.push(dice.one_in(8));
        }
        let server = || Type::named(name(&["scarlet", "net"], "Server"), Vec::new());
        let defs = (0..n).map(|i| {
            let mut fields: Vec<Type> = holds[i].iter().map(|of| own(&call(*of))).collect();
            if handle[i] {
                fields.insert(dice.below(fields.len() + 1), server());
            }
            of(&call(i), vec![Vec::new(), fields])
        });
        let defs = Defs::new(defs.collect());
        let names: Vec<TypeName> = defs.all.iter().map(|def| def.name.clone()).collect();
        let mut pool = ResolvedPool::new(PrimIds::default());
        let ids = (0..n).map(|id| TypeId(i32::try_from(id).unwrap()));
        let types: Vec<RTy> = ids
            .map(|id| pool.mk_con(id, Repr::Counted, &[]).unwrap())
            .collect();
        let find = |id: TypeId| usize::try_from(id.0).ok().and_then(|at| names.get(at));
        let mut quiet = Quiet::new(&pool, &defs, &find);
        let first = dice.below(n);
        let mut quiets = 0;
        for i in (first..n).chain(0..first) {
            let (mut seen, mut work) = (vec![false; n], vec![i]);
            let mut is = true;
            while let Some(i) = work.pop() {
                if !std::mem::replace(&mut seen[i], true) {
                    is &= !handle[i];
                    work.extend(&holds[i]);
                }
            }
            assert_eq!(
                quiet.is(types[i]),
                Ok(is),
                "{seed} {i} {holds:?} {handle:?}"
            );
            quiets += usize::from(is);
        }
        mixed += usize::from(quiets > 0 && quiets < n);
        // `Server` is asked for once as well.
        assert!(defs.asked.get() <= n + 1, "{} of {n}", defs.asked.get());
    }
    assert!(mixed > 100, "{mixed}");
}

/// A tuple of two of a tuple of two, and so on, is no larger to look at than it is deep, and one
/// that is very deep takes no stack.
#[test]
fn a_type_is_walked_by_its_parts() {
    let mut pool = ResolvedPool::new(PrimIds::default());
    let none = pool.mk_tuple(&[]).unwrap();
    let loud = pool.mk_bound(0).unwrap();
    let tower = |pool: &mut ResolvedPool, of: RTy, high: usize| {
        (0..high).fold(of, |t, _| pool.mk_tuple(&[t, t]).unwrap())
    };
    let wide = tower(&mut pool, none, 200);
    let any = tower(&mut pool, loud, 200);
    let deep = (0..200_000).fold(none, |t, _| pool.mk_tuple(&[t]).unwrap());
    let defs = Defs::new(Vec::new());
    let mut quiet = Quiet::new(&pool, &defs, &|_| None);
    assert_eq!(quiet.is(wide), Ok(true));
    assert_eq!(quiet.is(any), Ok(false));
    assert_eq!(quiet.is(deep), Ok(true));
}
