use super::*;
use crate::testkit::{bind, bound, func, iff, ret};
use crate::typed_ir::RTy;

const T: RTy = RTy(0);

fn line(id: u32, op: PrimOp, args: &[u32], rest: CoreExpr) -> CoreExpr {
    let args = args.iter().copied().map(LocalId).collect();
    bound(bind(id, T), Atom::prim(op, args), rest)
}

fn text(body: CoreExpr) -> String {
    func(vec![bind(0, T), bind(1, T), bind(2, T)], body, T).to_string()
}

/// Whether `body` comes out as `want`.
fn becomes(mut body: CoreExpr, want: CoreExpr) {
    ints(&mut body);
    assert_eq!(text(body), text(want));
}

/// The bits of %1, as many as %2 says, in `id`.
fn made(id: u32, rest: CoreExpr) -> CoreExpr {
    line(id, PrimOp::BinaryFromInt, &[1, 2], rest)
}

fn joined(id: u32, parts: &[u32], rest: CoreExpr) -> CoreExpr {
    line(id, PrimOp::BinaryConcatMany, parts, rest)
}

/// An Int that is made a binary to go behind another goes there as it is, wherever that is done.
#[test]
fn an_int_goes_behind_a_binary() {
    let put = |id, first, rest| line(id, PrimOp::BinaryAppendInt, &[first, 1, 2], rest);
    becomes(made(5, joined(6, &[0, 5], ret(6))), put(6, 0, ret(6)));
    becomes(
        iff(1, ret(0), made(5, joined(6, &[0, 5], ret(6)))),
        iff(1, ret(0), put(6, 0, ret(6))),
    );
    // One behind another, and behind one that is an Int's too.
    becomes(
        made(5, joined(6, &[0, 5], made(7, joined(8, &[6, 7], ret(8))))),
        put(6, 0, put(8, 6, ret(8))),
    );
    becomes(
        made(5, made(7, joined(8, &[5, 7], ret(8)))),
        made(5, put(8, 5, ret(8))),
    );
}

/// It is left as it is in front of another, among several, where something else reads it, and where
/// anything is in between.
#[test]
fn any_other_int_is_left() {
    let same = |make: &dyn Fn() -> CoreExpr| becomes(make(), make());
    same(&|| made(5, joined(6, &[5, 0], ret(6))));
    same(&|| made(5, joined(6, &[0, 5, 0], ret(6))));
    same(&|| made(5, joined(6, &[0, 0, 5], ret(6))));
    same(&|| made(5, joined(6, &[0, 5], ret(5))));
    same(&|| made(5, joined(6, &[5, 5], ret(6))));
    same(&|| {
        made(
            5,
            line(7, PrimOp::IntAdd, &[1, 2], joined(6, &[0, 5], ret(6))),
        )
    });
    same(&|| line(5, PrimOp::BinaryTake, &[1, 2], joined(6, &[0, 5], ret(6))));
    same(&|| made(5, ret(5)));
}
