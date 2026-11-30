use super::*;

impl ResolvedPool {
    fn tuple_elems(&self, t: RTy) -> Result<&[RTy], ForeignRTy> {
        match self.node(t)? {
            ResolvedNode::Tuple { elems } => self.children(t, elems),
            ResolvedNode::Bound(_) | ResolvedNode::Con { .. } | ResolvedNode::Fun { .. } => Ok(&[]),
        }
    }

    fn tuple_elem(&self, t: RTy, i: usize) -> Result<Option<RTy>, ForeignRTy> {
        Ok(self.tuple_elems(t)?.get(i).copied())
    }
}

fn pool() -> ResolvedPool {
    ResolvedPool::new(PrimIds {
        int: TypeId(1),
        float: TypeId(2),
        string: TypeId(3),
        array: TypeId(4),
    })
}

/// Core IR's `:{ty}` sigil must render as `:7`, not `:r7`.
#[test]
fn rty_prints_the_bare_pool_index() {
    assert_eq!(RTy(0).to_string(), "0");
    assert_eq!(RTy(42).to_string(), "42");
    assert_eq!(format!(":{}", RTy(7)), ":7");
}

#[test]
fn primitives_get_no_drop() {
    let mut p = pool();
    let int = p.mk_con(TypeId(1), Repr::Counted, &[]).unwrap();
    let float = p.mk_con(TypeId(2), Repr::Word, &[]).unwrap();
    let string = p.mk_con(TypeId(3), Repr::Counted, &[]).unwrap();
    assert_eq!(p.prim_of(int).unwrap(), Some(Prim::Int));
    assert_eq!(p.prim_of(float).unwrap(), Some(Prim::Float));
    assert_eq!(p.prim_of(string).unwrap(), Some(Prim::String));
    assert!(!p.gets_drop(int).unwrap());
    assert!(!p.gets_drop(float).unwrap());
    // A String and a big Int are cells, and the frame that holds them gives them
    // up.
    assert!(!p.gets_drop(string).unwrap());
}

#[test]
fn user_types_tuples_and_functions_get_a_drop() {
    let mut p = pool();
    let int = p.mk_con(TypeId(1), Repr::Counted, &[]).unwrap();
    let user = p.mk_con(TypeId(9), Repr::Counted, &[]).unwrap();
    let tup = p.mk_tuple(&[int, int]).unwrap();
    let fun = p.mk_fun(&[int], int).unwrap();
    assert!(p.gets_drop(user).unwrap());
    assert!(p.gets_drop(tup).unwrap());
    assert!(p.gets_drop(fun).unwrap());
    assert_eq!(p.prim_of(user).unwrap(), None);
    // One whose values are never cells gets none.
    let plain = p.mk_con(TypeId(10), Repr::Word, &[]).unwrap();
    assert!(!p.gets_drop(plain).unwrap());
}

#[test]
fn a_bound_variable_is_polymorphic_not_missing() {
    let mut p = pool();
    let b = p.mk_bound(0).unwrap();
    assert!(p.gets_drop(b).unwrap());
    assert_eq!(p.prim_of(b).unwrap(), None);
    assert_eq!(p.node(b).unwrap(), ResolvedNode::Bound(0));
}

/// Every kind of type says whether its values can be cells. A named one says
/// what it was made with, whatever its arguments, and nothing else is ever a
/// word. A type from another pool has no answer.
#[test]
fn every_type_says_whether_its_values_can_be_cells() {
    let mut p = pool();
    let int = p.mk_con(TypeId(1), Repr::Counted, &[]).unwrap();
    let float = p.mk_con(TypeId(2), Repr::Word, &[]).unwrap();
    let bool_ = p.mk_con(TypeId(5), Repr::Word, &[]).unwrap();
    let any = p.mk_bound(0).unwrap();
    let tag_of_int = p.mk_con(TypeId(6), Repr::Word, &[int]).unwrap();
    let box_of_bool = p.mk_con(TypeId(7), Repr::Counted, &[bool_]).unwrap();
    let pair = p.mk_tuple(&[bool_, float]).unwrap();
    let unit = p.mk_tuple(&[]).unwrap();
    let test = p.mk_fun(&[bool_], bool_).unwrap();
    for word in [float, bool_, tag_of_int] {
        assert_eq!(p.repr(word), Ok(Repr::Word), "{word}");
    }
    for counted in [int, any, box_of_bool, pair, unit, test] {
        assert_eq!(p.repr(counted), Ok(Repr::Counted), "{counted}");
    }
    let foreign = RTy(9);
    assert_eq!(p.repr(foreign), Err(ForeignRTy(foreign)));
}

#[test]
fn children_slices_do_not_alias() {
    let mut p = pool();
    let int = p.mk_con(TypeId(1), Repr::Counted, &[]).unwrap();
    let str_ = p.mk_con(TypeId(3), Repr::Counted, &[]).unwrap();
    let a = p.mk_tuple(&[int, str_]).unwrap();
    let b = p.mk_tuple(&[str_, int]).unwrap();
    assert_eq!(p.tuple_elems(a).unwrap(), &[int, str_]);
    assert_eq!(p.tuple_elems(b).unwrap(), &[str_, int]);
    assert_eq!(p.tuple_elem(a, 1).unwrap(), Some(str_));
    assert_eq!(p.tuple_elem(a, 2).unwrap(), None);
    assert!(matches!(p.node(a).unwrap(), ResolvedNode::Tuple { elems } if elems.len == 2));
    assert!(!matches!(p.node(int).unwrap(), ResolvedNode::Tuple { .. }));
}

#[test]
fn con_args_and_fun_shape() {
    let mut p = pool();
    let int = p.mk_con(TypeId(1), Repr::Counted, &[]).unwrap();
    let nil = p.mk_con(TypeId(7), Repr::Counted, &[]).unwrap();
    let res = p.mk_con(TypeId(8), Repr::Counted, &[int, nil]).unwrap();
    assert_eq!(p.con_arg(res, 0).unwrap(), Some(int));
    assert_eq!(p.con_arg(res, 1).unwrap(), Some(nil));
    assert_eq!(p.con_arg(res, 2).unwrap(), None);
    let f = p.mk_fun(&[int, res], nil).unwrap();
    assert_eq!(p.fun_params(f).unwrap(), &[int, res]);
    assert_eq!(p.fun_ret(f).unwrap(), Some(nil));
    assert_eq!(p.fun_ret(int).unwrap(), None);
}

/// Nothing is known of a variable's values, so anything stands for one. Otherwise what the
/// value is has to be the same, and not what it is made of.
#[test]
fn what_stands_for_a_type_is_as_much_as_it_says() {
    let mut p = ResolvedPool::new(PrimIds::default());
    let a = p.mk_bound(0).unwrap();
    let b = p.mk_bound(1).unwrap();
    let int = p.mk_con(TypeId(1), Repr::Counted, &[]).unwrap();
    let list = p.mk_con(TypeId(2), Repr::Counted, &[int]).unwrap();
    let list_a = p.mk_con(TypeId(2), Repr::Counted, &[a]).unwrap();
    let pair = p.mk_tuple(&[int, a]).unwrap();
    let pair_b = p.mk_tuple(&[b, list]).unwrap();
    let one = p.mk_tuple(&[int]).unwrap();
    let f = p.mk_fun(&[int], a).unwrap();
    let g = p.mk_fun(&[], int).unwrap();
    for t in [a, b, int, list, pair, f] {
        assert_eq!(p.stands_for(t, t), Ok(true));
        assert_eq!(p.stands_for(t, a), Ok(true));
        assert_eq!(p.stands_for(a, t), Ok([a, b].contains(&t)));
    }
    for (x, y, same) in [
        (list, list_a, true),
        (pair, pair_b, true),
        (f, g, true),
        (int, list, false),
        (pair, one, false),
        (pair, list, false),
        (f, pair, false),
        (f, int, false),
    ] {
        assert_eq!(p.stands_for(x, y), Ok(same));
        assert_eq!(p.stands_for(y, x), Ok(same));
    }
    let other = RTy(99);
    assert_eq!(p.stands_for(other, int), Err(ForeignRTy(other)));
    assert_eq!(p.stands_for(int, other), Err(ForeignRTy(other)));
}

/// A type says what the variables of a more general one are, and a variable is no better
/// than another.
#[test]
fn an_instance_says_what_the_variables_are() {
    let mut p = ResolvedPool::new(PrimIds::default());
    let vars = [0, 1, 2].map(|v| p.mk_bound(v).unwrap());
    let [a, b, c] = vars;
    let other = p.mk_bound(7).unwrap();
    let int = p.mk_con(TypeId(1), Repr::Counted, &[]).unwrap();
    let text = p.mk_con(TypeId(3), Repr::Counted, &[]).unwrap();
    let list = |p: &mut ResolvedPool, of| p.mk_con(TypeId(2), Repr::Counted, &[of]).unwrap();
    let list_a = list(&mut p, a);
    let list_int = list(&mut p, int);
    let pair = p.mk_tuple(&[list_a, b]).unwrap();
    let pair_is = p.mk_tuple(&[list_int, text]).unwrap();
    let f = p.mk_fun(&[b, c], list_a).unwrap();
    let f_is = p.mk_fun(&[text, int], list_int).unwrap();
    let found = |general, t| {
        let mut vars = BTreeMap::new();
        p.instance(general, t, &mut vars).unwrap();
        vars.into_iter().collect::<Vec<_>>()
    };
    assert_eq!(found(a, int), [(0, int)]);
    assert_eq!(found(int, int), []);
    assert_eq!(found(pair, pair_is), [(0, int), (1, text)]);
    assert_eq!(found(f, f_is), [(0, int), (1, text), (2, int)]);
    // What is not of the form says nothing, and neither does a variable where it is none.
    assert_eq!(found(list_a, int), []);
    assert_eq!(found(list_a, pair_is), []);
    assert_eq!(found(list_a, f_is), []);
    assert_eq!(found(list_int, a), []);
    // The first that says something is kept.
    let mut at = BTreeMap::new();
    for t in [other, int, text, other] {
        p.instance(a, t, &mut at).unwrap();
    }
    assert_eq!(at, [(0, int)].into());
    // What is the same is no part that is looked at, however many of it there are.
    let mut general = vec![a];
    general.extend([int; 500]);
    let mut is = vec![text];
    is.extend([int; 500]);
    let (general, is) = (p.mk_tuple(&general).unwrap(), p.mk_tuple(&is).unwrap());
    let mut at = BTreeMap::new();
    p.instance(general, is, &mut at).unwrap();
    assert_eq!(at, [(0, text)].into());
    // A type of a great many parts that differ is not gone through to its end.
    let mut wide = (a, int);
    for _ in 0..40 {
        let general = p.mk_tuple(&[wide.0, wide.0]).unwrap();
        wide = (general, p.mk_tuple(&[wide.1, wide.1]).unwrap());
    }
    let mut at = BTreeMap::new();
    p.instance(wide.0, wide.1, &mut at).unwrap();
    let foreign = RTy(9999);
    assert_eq!(p.instance(foreign, int, &mut at), Err(ForeignRTy(foreign)));
}
