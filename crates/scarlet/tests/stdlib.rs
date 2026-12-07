//! Runtime golden tests for the stdlib modules under `scarlet/*` that are
//! written in Scarlet. Each one drives a module's public functions through
//! `al run` and pins the output.

mod common;
use common::{check_ok, check_rejects, run_outputs, run_source};

/// Checks that every stdlib module compiles. A module is only checked when a
/// program imports it, so without this, one that no running test imports could
/// hold a type error nobody sees. Each one gets its own alias, so no two last
/// segments clash.
#[test]
fn every_stdlib_module_compiles() {
    let imports: String = scarlet_core::module::stdlib_modules()
        .iter()
        .filter(|path| path.len() > 1)
        .enumerate()
        .map(|(i, path)| format!("import {} as m{i}\n", path.join("/")))
        .collect();
    assert!(imports.lines().count() > 30, "found only:\n{imports}");
    check_ok(&format!("{imports}\npub fn main() {{\n\tNil\n}}\n"));
}

#[test]
fn stdlib_option() {
    run_outputs(
        "import scarlet/option\n\
         pub fn main() {\n\
         \tprintln(option::map(Some(5), fn(x) x * 2))\n\
         \tprintln(option::unwrap(None, 99))\n\
         \tprintln(option::is_some(Some(1)))\n\
         }\n",
        "Some(10)\n99\nTrue\n",
    );
    // then: None short-circuits without calling f.
    run_outputs(
        "import scarlet/option\n\
         pub fn main() {\n\
         \tprintln(option::then(Some(5), fn(x) Some(x + 1)))\n\
         \tprintln(option::then(None, fn(x) Some(x + 1)))\n\
         }\n",
        "Some(6)\nNone\n",
    );
    // or_else: None calls the fallback thunk.
    run_outputs(
        "import scarlet/option\n\
         pub fn main() {\n\
         \tprintln(option::or_else(Some(1), fn() Some(2)))\n\
         \tprintln(option::or_else(None, fn() Some(2)))\n\
         }\n",
        "Some(1)\nSome(2)\n",
    );
    run_outputs(
        "import scarlet/option\n\
         pub fn main() {\n\
         \tprintln(option::is_none(None))\n\
         \tprintln(option::is_none(Some(1)))\n\
         }\n",
        "True\nFalse\n",
    );
    // The remaining arms.
    run_outputs(
        "import scarlet/option\n\
         pub fn main() {\n\
         \tprintln(option::map(None, fn(x) x * 2))\n\
         \tprintln(option::unwrap(Some(5), 99))\n\
         \tprintln(option::is_some(None))\n\
         }\n",
        "None\n5\nFalse\n",
    );
}

#[test]
fn stdlib_result() {
    run_outputs(
        "import scarlet/result\n\
         pub fn main() {\n\
         \tprintln(result::map(Ok(5), fn(x) x + 1))\n\
         \tprintln(result::map_err(Err(\"bad\"), fn(e) \"${e}!\"))\n\
         }\n",
        "Ok(6)\nErr(bad!)\n",
    );
    // then: Err short-circuits and passes the original error on untouched.
    run_outputs(
        "import scarlet/result\n\
         pub fn main() {\n\
         \tprintln(result::then(Ok(5), fn(x) Ok(x + 1)))\n\
         \tprintln(result::then(Err(\"e\"), fn(x) Ok(x + 1)))\n\
         }\n",
        "Ok(6)\nErr(e)\n",
    );
    // unwrap: only defined for Result(a, Nil). The Err carries nothing to
    // throw away, so it becomes the default.
    run_outputs(
        "import scarlet/result\n\
         pub fn main() {\n\
         \tprintln(result::unwrap(Ok(5), 0))\n\
         \tprintln(result::unwrap(Err(Nil), 99))\n\
         }\n",
        "5\n99\n",
    );
    // replace_err: the Nil error is swapped for a meaningful one, and Ok passes
    // through untouched.
    run_outputs(
        "import scarlet/result\n\
         pub fn main() {\n\
         \tprintln(result::replace_err(Ok(5), \"boom\"))\n\
         \tprintln(result::replace_err(Err(Nil), \"boom\"))\n\
         }\n",
        "Ok(5)\nErr(boom)\n",
    );
    run_outputs(
        "import scarlet/result\n\
         pub fn main() {\n\
         \tprintln(result::is_ok(Ok(1)))\n\
         \tprintln(result::is_ok(Err(\"x\")))\n\
         \tprintln(result::is_err(Err(\"x\")))\n\
         \tprintln(result::is_err(Ok(1)))\n\
         }\n",
        "True\nFalse\nTrue\nFalse\n",
    );
    // The remaining arms.
    run_outputs(
        "import scarlet/result\n\
         pub fn main() {\n\
         \tprintln(result::map(Err(\"e\"), fn(x) x + 1))\n\
         \tprintln(result::map_err(Ok(5), fn(e) e))\n\
         }\n",
        "Err(e)\nOk(5)\n",
    );
}

#[test]
fn stdlib_resource() {
    // Acquire, use and release happen in that order, and the use's value comes
    // back.
    run_outputs(
        "import scarlet/resource\n\
         pub fn main() {\n\
         \tr = resource::with(fn() 10, fn(c) println(\"release ${c}\"), fn(c) c * 2)\n\
         \tprintln(r)\n\
         }\n",
        "release 10\n20\n",
    );
    // try_with: Ok acquires, uses and releases. Err short-circuits, and
    // releases and uses nothing.
    run_outputs(
        "import scarlet/resource\n\
         pub fn main() {\n\
         \tprintln(resource::try_with(fn() Ok(1), fn(c) println(\"release ${c}\"), fn(c) c + 1))\n\
         \tprintln(resource::try_with(fn() Err(Nil), fn(_) println(\"never\"), fn(c Int) c))\n\
         }\n",
        "release 1\nOk(2)\nErr(Nil)\n",
    );
    // In the backpass idiom the rest of the block is `next`, and a trailing
    // backpass passes an empty (Nil) continuation.
    run_outputs(
        "import scarlet/resource\n\
         fn demo() Nil {\n\
         \tconn <- resource::with(fn() 7, fn(_) Nil)\n\
         \tprintln(\"conn ${conn}\")\n\
         }\n\
         pub fn main() {\n\
         \tprintln(demo())\n\
         }\n",
        "conn 7\nNil\n",
    );
}

#[test]
fn stdlib_array_take() {
    run_outputs(
        "import scarlet/array\n\
         pub fn main() {\n\
         \tprintln([1, 2, 3] |> array::take(2))\n\
         \tprintln([1, 2, 3] |> array::take(3))\n\
         \tprintln([1, 2, 3] |> array::take(4))\n\
         \tprintln([1, 2, 3] |> array::take(0))\n\
         \tprintln([1, 2, 3] |> array::take(-1))\n\
         \tprintln([] |> array::take(2))\n\
         }\n",
        "[1, 2]\n[1, 2, 3]\n[1, 2, 3]\n[]\n[]\n[]\n",
    );
}

#[test]
fn stdlib_array_sort() {
    run_outputs(
        "import scarlet/array\n\
         import scarlet/float\n\
         import scarlet/int\n\
         pub fn main() {\n\
         \tprintln(array::sort([], int::compare))\n\
         \tprintln(array::sort([3, 1, 2, 3, -5], int::compare))\n\
         \tprintln(array::sort([3, 1, 2], fn(a, b) int::compare(b, a)))\n\
         \tprintln(array::sort([1.5, -2.0, 0.5], float::compare))\n\
         \tprintln([int::compare(1, 2), int::compare(2, 2), int::compare(3, 2)])\n\
         }\n",
        "[]\n[-5, 1, 2, 3, 3]\n[3, 2, 1]\n[-2.0, 0.5, 1.5]\n[Lt, Eq, Gt]\n",
    );
    // Equal elements keep their order, at every length around a leaf's.
    run_outputs(
        "import scarlet/array\n\
         import scarlet/int\n\
         fn made(n Int) Array(Int) {\n\
         \tarray::map(0..n, fn(i) { { i * 37 + 11 } % 101 * 10000 + i })\n\
         }\n\
         fn rises(xs Array(Int), last Int) Bool {\n\
         \tmatch xs {\n\
         \t\t[] -> True\n\
         \t\t[x, ..t] -> x > last && rises(t, x)\n\
         \t}\n\
         }\n\
         pub fn main() {\n\
         \tarray::each([1, 2, 31, 32, 33, 64, 65, 1025, 3000], fn(n) {\n\
         \t\txs = made(n)\n\
         \t\tys = array::sort(xs, fn(a, b) int::compare(a / 10000, b / 10000))\n\
         \t\tprintln(array::length(ys) == n && rises(ys, -1) && xs == made(n))\n\
         \t})\n\
         }\n",
        &"True\n".repeat(9),
    );
}

#[test]
fn stdlib_array_frequencies() {
    run_outputs(
        "import scarlet/array\n\
         import scarlet/map\n\
         pub fn main() {\n\
         \tm = array::frequencies([\"a\", \"b\", \"a\", \"a\"])\n\
         \tprintln([map::get(m, \"a\") or 0, map::get(m, \"b\") or 0, map::size(m)])\n\
         \tprintln(map::size(array::frequencies([])))\n\
         }\n",
        "[3, 1, 2]\n0\n",
    );
}

#[test]
fn stdlib_pair() {
    run_outputs(
        "import scarlet/array\n\
         import scarlet/pair\n\
         pub fn main() {\n\
         \tps = [(1, \"a\"), pair::new(2, \"b\")]\n\
         \tprintln(array::map(ps, pair::first))\n\
         \tprintln(array::map(ps, pair::second))\n\
         \tprintln(array::map(ps, pair::swap))\n\
         \tprintln((1, \"a\") |> pair::map_first(fn(n) n + 1))\n\
         \tprintln((\"a\", 1) |> pair::map_second(fn(n) n + 1))\n\
         }\n",
        "[1, 2]\n[a, b]\n[\n  (a, 1),\n  (b, 2)\n]\n(2, a)\n(a, 2)\n",
    );
}

#[test]
fn stdlib_array_group() {
    run_outputs(
        "import scarlet/array\n\
         import scarlet/int\n\
         import scarlet/map\n\
         pub fn main() {\n\
         \tby = array::group([5, 12, 7, 3, 18], fn(n) n / 10)\n\
         \tprintln(map::get(by, 0) or [])\n\
         \tprintln(map::get(by, 1) or [])\n\
         \tprintln(map::size(array::group([], fn(n) n + 1)))\n\
         \tby\n\
         \t|> map::map_values(fn(k, ns) k * 100 + array::length(ns))\n\
         \t|> map::to_list\n\
         \t|> array::sort(fn(a, b) int::compare(b.1, a.1))\n\
         \t|> array::map(fn(e) e.1)\n\
         \t|> println\n\
         }\n",
        "[5, 7, 3]\n[12, 18]\n0\n[102, 3]\n",
    );
}

#[test]
fn stdlib_array() {
    run_outputs(
        "import scarlet/array\n\
         pub fn main() {\n\
         \tprintln(array::map([1, 2, 3], fn(x) x * 10))\n\
         \tprintln(array::filter([1, 2, 3, 4], fn(x) x > 2))\n\
         \tprintln(array::fold([1, 2, 3, 4], 0, fn(a, b) a + b))\n\
         \tprintln(array::reverse([1, 2, 3]))\n\
         \tprintln(array::contains([1, 2, 3], 2))\n\
         }\n",
        "[10, 20, 30]\n[3, 4]\n10\n[3, 2, 1]\nTrue\n",
    );
    run_outputs(
        "import scarlet/array\n\
         pub fn main() {\n\
         \tprintln(array::find([1, 2, 3], fn(x) x > 1))\n\
         \tprintln(array::find([1, 2, 3], fn(x) x > 9))\n\
         }\n",
        "Some(2)\nNone\n",
    );
    run_outputs(
        "import scarlet/array\n\
         pub fn main() {\n\
         \tprintln(array::any([1, 2, 3], fn(x) x > 2))\n\
         \tprintln(array::any([1, 2, 3], fn(x) x > 9))\n\
         \tprintln(array::all([2, 4, 6], fn(x) x % 2 == 0))\n\
         \tprintln(array::all([2, 3], fn(x) x % 2 == 0))\n\
         }\n",
        "True\nFalse\nTrue\nFalse\n",
    );
    run_outputs(
        "import scarlet/array\n\
         import scarlet/int\n\
         pub fn main() {\n\
         \tprintln(array::filter_map([\"1\", \"x\", \"\", \"30\"], int::from_string))\n\
         \tprintln(array::filter_map([\"x\"], int::from_string))\n\
         \tprintln(array::filter_map([], int::from_string))\n\
         \tprintln(array::filter_map([3, 1, 2], fn(x) if x > 1 { Ok(\"n${x}\") } else { Err(Nil) }))\n\
         }\n",
        "[1, 30]\n[]\n[]\n[n3, n2]\n",
    );
    // The base cases on an empty array.
    run_outputs(
        "import scarlet/array\n\
         pub fn main() {\n\
         \tprintln(array::map([], fn(x) x * 10))\n\
         \tprintln(array::filter([], fn(x) x > 2))\n\
         \tprintln(array::fold([], 0, fn(a, b) a + b))\n\
         \tprintln(array::length([]))\n\
         \tprintln(array::reverse([]))\n\
         \tprintln(array::contains([1, 2], 9))\n\
         }\n",
        "[]\n[]\n0\n0\n[]\nFalse\n",
    );
    // A write at an index. `set` says when the index is outside the array,
    // and `put` and `swap` leave the array as it was.
    run_outputs(
        "import scarlet/array\n\
         pub fn main() {\n\
         \txs = [\"a\", \"b\", \"c\"]\n\
         \tprintln(array::set(xs, 2, \"z\"))\n\
         \tprintln(array::set(xs, 3, \"z\"))\n\
         \tprintln(array::put(xs, 0, \"z\"))\n\
         \tprintln(array::put(xs, -1, \"z\"))\n\
         \tprintln(array::swap(xs, 0, 2))\n\
         \tprintln(array::swap(xs, 0, 3))\n\
         \tprintln(xs |> array::put(1, \"y\") |> array::swap(1, 2))\n\
         \tprintln(xs)\n\
         }\n",
        "Ok(\n  [a, b, z]\n)\nErr(Nil)\n[z, b, c]\n[a, b, c]\n[c, b, a]\n[a, b, c]\n\
         [a, c, y]\n[a, b, c]\n",
    );
    // `length` wraps a @vm builtin in a plain pub fn, so it can still be used as
    // a value.
    run_outputs(
        "import scarlet/array\n\
         pub fn main() {\n\
         \tf = array::length\n\
         \tprintln(f([1, 2, 3]))\n\
         \tprintln(array::map([[1], [2, 3], []], array::length))\n\
         }\n",
        "3\n[1, 2, 0]\n",
    );
}

run_case! {
    stdlib_int: (
        "import scarlet/int\n\
         pub fn main() {\n\
         \tprintln(int::max(3, 7))\n\
         \tprintln(int::min(3, 7))\n\
         \tprintln(int::abs(0 - 5))\n\
         \tprintln(int::abs(0 - 9223372036854775807 - 1))\n\
         \tprintln(int::clamp(99, 0, 10))\n\
         \tprintln(int::clamp(5, 10, 0))\n\
         \tprintln(int::to_string(42))\n\
         }\n",
        "7\n3\n5\n9223372036854775808\n10\n0\n42\n",
    ),

    stdlib_bool: (
        "import scarlet/bool\n\
         pub fn main() {\n\
         \tprintln(bool::negate(True))\n\
         \tprintln(bool::to_string(False))\n\
         }\n",
        "False\nFalse\n",
    ),
}

#[test]
fn stdlib_decimal() {
    // How scale carries through: add aligns to the wider scale, and mul adds
    // the scales.
    run_outputs(
        "import scarlet/decimal\n\
         pub fn main() {\n\
         \ta = decimal::new(1999, 2)\n\
         \tprintln(decimal::to_string(decimal::add(a, decimal::new(1, 2))))\n\
         \tprintln(decimal::to_string(decimal::sub(a, decimal::new(1, 2))))\n\
         \tprintln(decimal::to_string(decimal::mul(a, decimal::from_int(3))))\n\
         \tprintln(decimal::to_string(decimal::mul(decimal::new(15, 1), decimal::new(25, 2))))\n\
         \tprintln(decimal::units(a))\n\
         \tprintln(decimal::scale(a))\n\
         \tprintln(decimal::to_string(decimal::new(5, 0 - 3)))\n\
         }\n",
        "20.00\n19.98\n59.97\n0.375\n1999\n2\n5000\n",
    );
    // HalfEven is the default, and a wider target scale pads with zeros.
    run_outputs(
        "import scarlet/decimal\n\
         pub fn main() {\n\
         \tx = decimal::new(2345, 3)\n\
         \tprintln(decimal::to_string(decimal::round(x, 2)))\n\
         \tprintln(decimal::to_string(decimal::round(decimal::new(125, 3), 2)))\n\
         \tprintln(decimal::to_string(decimal::round(decimal::new(135, 3), 2)))\n\
         \tprintln(decimal::to_string(decimal::round_with(x, 2, decimal::HalfUp)))\n\
         \tprintln(decimal::to_string(decimal::round_with(decimal::neg(x), 2, decimal::HalfUp)))\n\
         \tprintln(decimal::to_string(decimal::round_with(x, 2, decimal::Down)))\n\
         \tprintln(decimal::to_string(decimal::round(x, 5)))\n\
         }\n",
        "2.34\n0.12\n0.14\n2.35\n-2.35\n2.34\n2.34500\n",
    );
    run_outputs(
        "import scarlet/decimal\n\
         import scarlet/result\n\
         pub fn main() {\n\
         \tbill = decimal::new(10000, 2)\n\
         \tprintln(result::map(decimal::div(bill, decimal::from_int(3), 2), decimal::to_string))\n\
         \tprintln(result::map(decimal::div(decimal::from_int(1), decimal::from_int(8), 4), decimal::to_string))\n\
         \tprintln(decimal::div(bill, decimal::from_int(0), 2))\n\
         }\n",
        "Ok(33.33)\nOk(0.1250)\nErr(Nil)\n",
    );
    // Rounding a half tie with a divisor of large units agrees with the same
    // fraction at a small scale.
    run_outputs(
        "import scarlet/decimal\n\
         import scarlet/result\n\
         pub fn main() {\n\
         \tbig = decimal::from_int(9000000000000000000)\n\
         \tshow = fn(q) { result::map(q, decimal::to_string) }\n\
         \tprintln(show(decimal::div_with(decimal::from_int(5000000000000000000), big, 0, decimal::HalfUp)))\n\
         \tprintln(show(decimal::div_with(decimal::from_int(5), decimal::from_int(9), 0, decimal::HalfUp)))\n\
         \tprintln(show(decimal::div_with(decimal::from_int(5000000000000000000), big, 0, decimal::HalfEven)))\n\
         \tprintln(show(decimal::div_with(decimal::from_int(5), decimal::from_int(9), 0, decimal::HalfEven)))\n\
         \tprintln(show(decimal::div_with(decimal::from_int(4000000000000000000), big, 0, decimal::HalfUp)))\n\
         \tprintln(show(decimal::div_with(decimal::from_int(0 - 5000000000000000000), big, 0, decimal::HalfUp)))\n\
         \tprintln(show(decimal::div_with(decimal::from_int(8999999999999999999), big, 0, decimal::HalfEven)))\n\
         \tprintln(show(decimal::div_with(decimal::from_int(4500000000000000000), big, 0, decimal::HalfUp)))\n\
         \tprintln(show(decimal::div_with(decimal::from_int(4500000000000000000), big, 0, decimal::HalfEven)))\n\
         }\n",
        "Ok(1)\nOk(1)\nOk(1)\nOk(1)\nOk(0)\nOk(-1)\nOk(1)\nOk(1)\nOk(0)\n",
    );
    // Comparison ignores scale, so 1.5 == 1.500, and normalize strips the zeros.
    run_outputs(
        "import scarlet/decimal\n\
         pub fn main() {\n\
         \ta = decimal::new(15, 1)\n\
         \tb = decimal::new(1500, 3)\n\
         \tprintln(decimal::eq(a, b))\n\
         \tprintln(decimal::compare(decimal::new(0 - 1, 2), decimal::from_int(0)))\n\
         \tprintln(decimal::lt(a, decimal::new(16, 1)))\n\
         \tprintln(decimal::to_string(decimal::max(a, decimal::new(2, 0))))\n\
         \tprintln(decimal::scale(decimal::normalize(b)))\n\
         \tprintln(decimal::is_negative(decimal::neg(a)))\n\
         \tprintln(decimal::is_zero(decimal::new(0, 5)))\n\
         }\n",
        "True\nLt\nTrue\n2\n1\nTrue\nTrue\n",
    );
    // parse keeps the written scale, takes any number of digits, and rejects
    // only malformed text. -0.05 tests a sign on a whole part of zero.
    run_outputs(
        "import scarlet/decimal\n\
         import scarlet/result\n\
         pub fn main() {\n\
         \tprintln(result::map(decimal::parse(\"19.99\"), decimal::to_string))\n\
         \tprintln(result::map(decimal::parse(\"-0.05\"), decimal::to_string))\n\
         \tprintln(result::map(decimal::parse(\"+1.50\"), decimal::to_string))\n\
         \tprintln(result::map(decimal::parse(\"42\"), decimal::to_string))\n\
         \tprintln(decimal::parse(\"1.\"))\n\
         \tprintln(decimal::parse(\".5\"))\n\
         \tprintln(decimal::parse(\"1.2.3\"))\n\
         \tprintln(decimal::parse(\"\"))\n\
         \tprintln(decimal::parse(\"-\"))\n\
         \tprintln(decimal::parse(\"--5\"))\n\
         \tprintln(decimal::parse(\"1.-5\"))\n\
         \ttext = fn(s) { result::map(decimal::parse(s), decimal::to_string) or \"Err\" }\n\
         \tprintln(text(\"9223372036854775807.99\"))\n\
         \tprintln(result::map(decimal::parse(\"92233720368547758.07\"), decimal::units))\n\
         \tbig = \"-123456789012345678901234567890.1234567890123456789012345\"\n\
         \tprintln(text(big))\n\
         \tprintln(result::map(decimal::parse(big), decimal::scale))\n\
         }\n",
        "Ok(19.99)\nOk(-0.05)\nOk(1.50)\nOk(42)\nErr(Nil)\nErr(Nil)\nErr(Nil)\nErr(Nil)\nErr(Nil)\nErr(Nil)\nErr(Nil)\n\
         9223372036854775807.99\nOk(9223372036854775807)\n\
         -123456789012345678901234567890.1234567890123456789012345\nOk(25)\n",
    );
    // Negative `places` rounds to a multiple of 10^|places| at scale 0.
    run_outputs(
        "import scarlet/decimal\n\
         import scarlet/result\n\
         pub fn main() {\n\
         \tprintln(decimal::to_string(decimal::round(decimal::new(1250, 0), 0 - 2)))\n\
         \tprintln(decimal::to_string(decimal::round(decimal::new(12345, 1), 0 - 1)))\n\
         \tprintln(decimal::scale(decimal::round(decimal::new(1250, 0), 0 - 2)))\n\
         \tprintln(result::map(decimal::div(decimal::from_int(1234), decimal::from_int(1), 0 - 2), decimal::to_string))\n\
         }\n",
        "1200\n1230\n0\nOk(1200)\n",
    );
    // Any number of places works, in either direction. We once refused more
    // than 18 digits, because 10^19 didn't fit in a 64-bit Int.
    run_outputs(
        "import scarlet/decimal\n\
         import scarlet/result\n\
         pub fn main() {\n\
         \tprintln(decimal::to_string(decimal::round(decimal::new(123456789012345678, 18), 0 - 1)))\n\
         \tprintln(result::map(decimal::div(decimal::new(9000000000000000000, 18), decimal::from_int(1), 0 - 1), decimal::to_string))\n\
         \tprintln(decimal::to_string(decimal::round(decimal::new(1234, 0), 0 - 19)))\n\
         \tprintln(decimal::to_string(decimal::round(decimal::new(19, 1), 0 - 18)))\n\
         \tprintln(decimal::to_string(decimal::round_with(decimal::new(1, 18), 0 - 1, decimal::Up)))\n\
         \tprintln(decimal::to_string(decimal::round_with(decimal::new(5000000000000000000, 18), 0 - 1, decimal::HalfUp)))\n\
         \tprintln(decimal::to_string(decimal::round(decimal::new(5000000000000000000, 18), 0 - 1)))\n\
         \tshow = fn(q Result(decimal::Decimal, Nil)) { result::map(q, decimal::to_string) or \"Err\" }\n\
         \tprintln(show(decimal::div(decimal::from_int(1), decimal::from_int(1), 0 - 19)))\n\
         \tprintln(show(decimal::div(decimal::from_int(1), decimal::new(1, 18), 21)))\n\
         \tprintln(show(decimal::div(decimal::new(1, 12), decimal::from_int(1), 21)))\n\
         \tprintln(show(decimal::div(decimal::from_int(2), decimal::from_int(3), 30)))\n\
         \tprintln(decimal::to_string(decimal::round(decimal::new(15, 0), 0 - 25)))\n\
         \tprintln(decimal::to_string(decimal::round_with(decimal::new(5, 0), 0 - 25, decimal::Up)))\n\
         }\n",
        "0\nOk(10)\n0\n0\n10\n10\n0\n0\n1000000000000000000.000000000000000000000\n\
         0.000000000001000000000\n0.666666666666666666666666666667\n0\n\
         10000000000000000000000000\n",
    );
    // to_float rounds `units / 10^scale` once. Converting each side on its own
    // used to clamp both past the largest Float, so 10^400 at 399 places read
    // as 1.0. A value too large stops at the largest Float, one too small is
    // 0.0, and 0.1 is the same Float the literal is.
    run_outputs(
        "import scarlet/decimal\n\
         fn pow10(n Int) Int {\n\
         \tif n <= 0 then 1 else 10 * pow10(n - 1)\n\
         }\n\
         pub fn main() {\n\
         \tprintln(decimal::to_float(decimal::new(pow10(400), 399)))\n\
         \tprintln(decimal::to_float(decimal::new(0 - 1999, 2)))\n\
         \tprintln(decimal::to_float(decimal::new(pow10(400), 0)) == decimal::to_float(decimal::new(pow10(500), 0)))\n\
         \tprintln(decimal::to_float(decimal::new(1, 400)))\n\
         \tprintln(decimal::to_float(decimal::new(1, 1)) == 0.1)\n\
         }\n",
        "10.0\n-19.99\nTrue\n0.0\nTrue\n",
    );
    // from_float rounds the Float's exact value, so 0.1 at 20 places shows
    // the binary error, and 2.675 rounds down. Ties go away from zero.
    run_outputs(
        "import scarlet/decimal\n\
         pub fn main() {\n\
         \tprintln(decimal::to_float(decimal::new(25, 1)))\n\
         \tstr = fn(f, places) { decimal::to_string(decimal::from_float(f, places)) }\n\
         \tprintln(str(2.5, 2))\n\
         \tprintln(str(100000000000000000000.0, 2))\n\
         \tprintln(str(0.5, 19))\n\
         \tprintln(str(149.0, 0 - 1))\n\
         \tprintln(str(0.1, 20))\n\
         \tprintln(str(2.675, 2))\n\
         \tprintln(str(0.125, 2))\n\
         \tprintln(str(0.0 - 0.125, 2))\n\
         \tprintln(str(0.1 + 0.2, 2))\n\
         }\n",
        "2.5\n2.50\n100000000000000000000.00\n0.5000000000000000000\n150\n\
         0.10000000000000000555\n2.67\n0.13\n-0.13\n0.30\n",
    );
}

#[test]
fn stdlib_binary() {
    check_rejects(
        "import scarlet/net/socket\n\
         fn f(c socket::Socket) Nil { socket::write(c, \"nope\") or Nil }\n",
        "Type mismatch",
    );
}

#[test]
fn stdlib_binary_runs() {
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tb = binary::from_string(\"hi\")\n\
         \tprintln(binary::to_string(b))\n\
         \tprintln(binary::bit_size(b))\n\
         \tprintln(binary::byte_size(b))\n\
         \tprintln(b)\n\
         }\n",
        "Ok(hi)\n16\n2\n<<104, 105>>\n",
    );
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tb = binary::from_string(\"ABC\")\n\
         \tprintln(binary::slice_bits(b, 8, 8))\n\
         \tprintln(binary::slice_bits(b, 0, 99))\n\
         \tjoined = binary::append(binary::from_string(\"AB\"), binary::from_string(\"C\"))\n\
         \tprintln(binary::to_string(joined))\n\
         \tprintln(binary::bit_size(binary::slice_bits(b, 0, 5) or binary::from_string(\"\")))\n\
         }\n",
        "Ok(<<66>>)\nErr(Nil)\nOk(ABC)\n5\n",
    );
    // Op::BinReadUtf8 decodes one codepoint, not one byte. [195, 169] is 'é',
    // so reading a single byte would bind 195 instead of 233.
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tr = match <<195, 169>> {\n\
         \t\t<<c:utf8, ..>> -> c\n\
         \t\t_ -> 0\n\
         \t}\n\
         \tprintln(r)\n\
         }\n",
        "233\n",
    );
    // Op::BinTake: `:bytes(n)` splices the first n bytes. 65, 66, 67 tells
    // apart both the count and prefix from suffix.
    run_outputs(
        "import scarlet/binary\n\
         import scarlet/string\n\
         pub fn main() {\n\
         \tsrc = binary::from_string(\"ABCDE\")\n\
         \tprintln(string::inspect(<<src:bytes(3)>>))\n\
         }\n",
        "<<65, 66, 67>>\n",
    );
    // to_string's Err branches: UTF-8 it can't decode, and input that isn't a
    // whole number of bytes.
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tprintln(binary::to_string(<<255>>))\n\
         \tprintln(binary::to_string(<<1:4>>))\n\
         }\n",
        "Err(Nil)\nErr(Nil)\n",
    );
    // byte_size rounds up, so a 4-bit binary takes 1 byte, not 0.
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tprintln(binary::byte_size(<<1:4>>))\n\
         }\n",
        "1\n",
    );
    // A negative offset takes the `at < 0` Err branch, not the out-of-bounds
    // one.
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tprintln(binary::slice_bits(binary::from_string(\"ABC\"), 0 - 1, 8))\n\
         }\n",
        "Err(Nil)\n",
    );
}

/// The function's name says which unit a window is measured in, and the two
/// units differ by a factor of eight. `slice` used to count in bits while
/// `byte_size` answered in bytes, so a caller of `slice` counting in bytes
/// silently read an eighth of the window it asked for. `slice(b, 0, 2)`
/// answered `Ok(<<0:size(2)>>)`, a valid binary, rather than the first two
/// bytes. The old name is gone, so that call is now a compile error rather
/// than a wrong answer.
#[test]
fn stdlib_binary_slice_units() {
    // The name `slice` is gone, and this guards against bringing it back. A
    // function of that name could only pick one of the two units, and callers
    // meaning the other one would keep compiling.
    check_rejects(
        "import scarlet/binary\n\
         pub fn main() { println(binary::slice(<<1, 2, 3, 4, 5>>, 0, 2)) }\n",
        // Spell it out, because bare `slice` is a substring of `slice_bits`, so
        // the loose form would pass on a diagnostic about a different name.
        "has no member 'slice'",
    );
}

#[test]
fn stdlib_binary_slice_units_runs() {
    // Both units side by side, over the same windows measured in T-208.
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tb = <<1, 2, 3, 4, 5>>\n\
         \tprintln(binary::slice_bytes(b, 0, 2))\n\
         \tprintln(binary::slice_bits(b, 0, 2))\n\
         \tprintln(binary::slice_bytes(b, 1, 2))\n\
         \tprintln(binary::slice_bits(b, 8, 16))\n\
         \tprintln(binary::slice_bytes(b, 0, 5))\n\
         \tprintln(binary::slice_bits(b, 0, 40))\n\
         }\n",
        "Ok(<<1, 2>>)\nOk(<<0:size(2)>>)\nOk(<<2, 3>>)\nOk(<<2, 3>>)\n\
         Ok(<<1, 2, 3, 4, 5>>)\nOk(<<1, 2, 3, 4, 5>>)\n",
    );
    // T-214: every out-of-range case that used to collapse to `<<>>`. They are
    // one byte over, wholly past the end, a negative offset and a negative
    // length. The last two are why a Gleam `slice(b, byte_size(b), -n)` can't
    // be copied over as is, because here it's an error, not a backwards window.
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tb = <<1, 2, 3, 4, 5>>\n\
         \tprintln(binary::slice_bytes(b, 4, 1))\n\
         \tprintln(binary::slice_bytes(b, 4, 2))\n\
         \tprintln(binary::slice_bytes(b, 5, 1))\n\
         \tprintln(binary::slice_bytes(b, 0 - 1, 2))\n\
         \tprintln(binary::slice_bytes(b, 5, 0 - 4))\n\
         }\n",
        "Ok(<<5>>)\nErr(Nil)\nErr(Nil)\nErr(Nil)\nErr(Nil)\n",
    );
    // `byte_size` rounds up, so the last byte of a 12-bit binary isn't a whole
    // byte and slice_bytes can't reach it. Reaching it is what slice_bits is
    // for.
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tb = <<1, 2:4>>\n\
         \tprintln(binary::byte_size(b))\n\
         \tprintln(binary::slice_bytes(b, 0, 2))\n\
         \tprintln(binary::slice_bits(b, 8, 4))\n\
         }\n",
        "2\nErr(Nil)\nOk(<<2:size(4)>>)\n",
    );
    // drop_bytes never fails, because it takes a position, not a length, so
    // there's no requested size for the answer to fall short of. Past the end
    // the remainder really is empty, and it reaches the trailing bits that
    // slice_bytes can't.
    run_outputs(
        "import scarlet/binary\n\
         import scarlet/string\n\
         pub fn main() {\n\
         \tb = <<1, 2, 3, 4, 5>>\n\
         \tprintln(string::inspect(binary::drop_bytes(b, 0)))\n\
         \tprintln(string::inspect(binary::drop_bytes(b, 3)))\n\
         \tprintln(string::inspect(binary::drop_bytes(b, 5)))\n\
         \tprintln(string::inspect(binary::drop_bytes(b, 900)))\n\
         \tprintln(string::inspect(binary::drop_bytes(b, 0 - 2)))\n\
         \tprintln(binary::bit_size(binary::drop_bytes(<<1, 2:4>>, 1)))\n\
         }\n",
        "<<1, 2, 3, 4, 5>>\n<<4, 5>>\n<<>>\n<<>>\n<<1, 2, 3, 4, 5>>\n4\n",
    );
    // split_at_bytes never fails, because it takes a position, not a length.
    // append(prefix, suffix) == b at every `at`, including ones slice_bytes
    // would refuse. The cut in the middle is the control, because a stub that
    // only clamps would pass the four edges and fail this one.
    run_outputs(
        "import scarlet/binary\n\
         import scarlet/string\n\
         pub fn main() {\n\
         \tb = <<1, 2, 3, 4, 5>>\n\
         \tshow = fn(at) {\n\
         \t\tpair = binary::split_at_bytes(b, at)\n\
         \t\tprintln(string::inspect(pair.0))\n\
         \t\tprintln(string::inspect(pair.1))\n\
         \t\tprintln(binary::append(pair.0, pair.1) == b)\n\
         \t}\n\
         \tshow(0 - 3)\n\
         \tshow(0)\n\
         \tshow(2)\n\
         \tshow(5)\n\
         \tshow(900)\n\
         }\n",
        "<<>>\n<<1, 2, 3, 4, 5>>\nTrue\n\
         <<>>\n<<1, 2, 3, 4, 5>>\nTrue\n\
         <<1, 2>>\n<<3, 4, 5>>\nTrue\n\
         <<1, 2, 3, 4, 5>>\n<<>>\nTrue\n\
         <<1, 2, 3, 4, 5>>\n<<>>\nTrue\n",
    );
}

#[test]
fn stdlib_binary_concat() {
    // Empty input gives the identity of append. A stub that returns the first
    // element would pass the singleton and fail the rest.
    run_outputs(
        "import scarlet/binary\n\
         import scarlet/string\n\
         pub fn main() {\n\
         \tprintln(string::inspect(binary::concat([])))\n\
         \tprintln(string::inspect(binary::concat([<<1, 2>>])))\n\
         \tprintln(string::inspect(binary::concat([<<1, 2>>, <<3>>, <<4, 5>>])))\n\
         \tprintln(string::inspect(binary::concat([<<>>, <<9>>, <<>>])))\n\
         }\n",
        "<<>>\n<<1, 2>>\n<<1, 2, 3, 4, 5>>\n<<9>>\n",
    );
    // concat(split_at_bytes(b, at)) == b. A stub that keeps only the first
    // part, or folds in reverse, fails here. The three-part case above already
    // rules those out, and this pins the identity on a binary built
    // differently from the literals.
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tb = <<1, 2, 3, 4, 5>>\n\
         \tpair = binary::split_at_bytes(b, 2)\n\
         \tprintln(binary::concat([pair.0, pair.1]) == b)\n\
         }\n",
        "True\n",
    );
}

#[test]
fn stdlib_binary_byte_at() {
    // byte_at is -1 out of bounds on both sides, and a view reads through its
    // offset.
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tb = binary::from_string(\"AZ\")\n\
         \tprintln(binary::byte_at(b, 0))\n\
         \tprintln(binary::byte_at(b, 1))\n\
         \tprintln(binary::byte_at(b, 2))\n\
         \tprintln(binary::byte_at(b, 0 - 1))\n\
         \ttail = match b {\n\
         \t\t<<_, ..rest>> -> rest\n\
         \t\t_ -> b\n\
         \t}\n\
         \tprintln(binary::byte_at(tail, 0))\n\
         }\n",
        "65\n90\n-1\n-1\n90\n",
    );
}

#[test]
fn stdlib_http_builtins() {
    // These pin the call-site types of the native h1 ops. Their behaviour has a
    // golden test in tests/programs/http_parse.sca.
    check_ok(
        "import scarlet/binary\n\
         import scarlet/http/h1\n\
         pub fn main() {\n\
         \tr = match h1::parse_request(binary::from_string(\"GET / HTTP/1.1\\r\\n\\r\\n\"), 0) {\n\
         \t\th1::Done(_, _, version, _, _, consumed) ->\n\
         \t\t\tmatch version { h1::Http10 -> 10\n h1::Http11 -> 11 } + consumed\n\
         \t\th1::NeedMore -> 0\n\
         \t\th1::Bad(s) -> s\n\
         \t}\n\
         \tprintln(r)\n\
         }\n",
    );
    check_ok(
        "import scarlet/binary\n\
         import scarlet/http/h1\n\
         pub fn main() {\n\
         \tr = match h1::parse_request(binary::from_string(\"GET / HTTP/1.1\\r\\n\\r\\n\"), 0) {\n\
         \t\th1::Done(_, _, _, hdrs, _, _) -> match h1::framing(hdrs) {\n\
         \t\t\th1::NoBody -> 0\n\
         \t\t\th1::Length(n) -> n\n\
         \t\t\th1::Chunked -> 0 - 2\n\
         \t\t\th1::Invalid(s) -> s\n\
         \t\t}\n\
         \t\th1::NeedMore | h1::Bad(_) -> 0 - 1\n\
         \t}\n\
         \tprintln(r)\n\
         }\n",
    );
    check_ok(
        "import scarlet/binary\n\
         import scarlet/http/h1\n\
         import scarlet/http/headers\n\
         pub fn main() {\n\
         \tr = match h1::chunk_decode(binary::from_string(\"5\\r\\nhello\\r\\n0\\r\\n\\r\\n\"), 0, 1024) {\n\
         \t\th1::ChunkedDone(body, trailers, consumed) -> {\n\
         \t\t\thas_sum = headers::has(trailers, binary::from_string(\"x-sum\"))\n\
         \t\t\tif has_sum { consumed } else { binary::byte_size(body) + consumed }\n\
         \t\t}\n\
         \t\th1::ChunkedNeedMore -> 0\n\
         \t\th1::ChunkedBad(s) -> s\n\
         \t}\n\
         \tprintln(r)\n\
         }\n",
    );
    check_ok(
        "import scarlet/binary\n\
         import scarlet/http/h1\n\
         import scarlet/http/headers\n\
         pub fn main() {\n\
         \thead = h1::serialize_head(200, [headers::Header(name: binary::from_string(\"A\"), value: binary::from_string(\"b\"))])\n\
         \tprintln(binary::byte_size(head))\n\
         }\n",
    );
    check_ok(
        "import scarlet/binary\n\
         import scarlet/http/headers\n\
         pub fn main() {\n\
         \ths = [headers::Header(name: binary::from_string(\"Host\"), value: binary::from_string(\"x\"))]\n\
         \tv = headers::get(hs, binary::from_string(\"host\")) or binary::from_string(\"\")\n\
         \tprintln(binary::to_string(v))\n\
         \tprintln(headers::has(hs, binary::from_string(\"HOST\")))\n\
         }\n",
    );
}

// We match token lists in two places that share no code: natively in
// `vm::http::has_token`, and in Scarlet as `headers.contains_token`. This table
// drives one set of cases through both and demands the same answer.
#[test]
fn native_and_al_token_matching_agree() {
    // Each case is a Connection value, and whether it carries the `close` token.
    let cases: &[(&str, bool)] = &[
        ("close", true),
        ("CLOSE", true),
        // A list element, with optional whitespace (OWS) trimmed.
        ("keep-alive, close", true),
        ("  close  ", true),
        // A trailing comma and empty elements are ignored, and never match.
        ("close,", true),
        ("a,,close", true),
        (",,", false),
        ("", false),
        // A token matches whole, not by prefix or substring.
        ("closed", false),
        ("no-close", false),
    ];
    for (value, expected) in cases {
        let source = format!(
            "import scarlet/binary\n\
             import scarlet/http/h1\n\
             import scarlet/http/headers\n\
             pub fn main() {{\n\
             \tname = binary::from_string(\"Connection\")\n\
             \tvalue = binary::from_string(\"{value}\")\n\
             \tnative = match h1::parse_request(binary::from_string(\"GET / HTTP/1.1\\r\\nConnection: {value}\\r\\n\\r\\n\"), 0) {{\n\
             \t\th1::Done(_, _, _, _, flags, _) -> match flags.conn {{\n\
             \t\t\th1::ConnClose -> True\n\
             \t\t\th1::ConnBoth -> True\n\
             \t\t\th1::ConnKeepAlive -> False\n\
             \t\t\th1::ConnNeither -> False\n\
             \t\t}}\n\
             \t\th1::NeedMore | h1::Bad(_) -> False\n\
             \t}}\n\
             \tal = headers::contains_token([headers::Header(name: name, value: value)], name, binary::from_string(\"close\"))\n\
             \tprintln(native)\n\
             \tprintln(al)\n\
             }}\n"
        );
        let want = if *expected {
            "True\nTrue\n"
        } else {
            "False\nFalse\n"
        };
        run_outputs(&source, want);
    }
}

// One `check_ok` per ASCII byte builtin, to pin that the call site
// type-checks against the signature the `@vm` declaration gives.
#[test]
fn stdlib_binary_ascii_builtins() {
    // index_of : (Binary, Binary, Int) -> Option(Int)
    check_ok(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \ti = binary::index_of(binary::from_string(\"abc\"), binary::from_string(\"b\"), 0) or 0\n\
         \tprintln(i)\n\
         }\n",
    );
    // parse_int : (Binary, Radix) -> Result(Int, Nil)
    check_ok(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tn = binary::parse_int(binary::from_string(\"42\"), binary::Dec) or 0\n\
         \tprintln(n)\n\
         }\n",
    );
    // eq_ignore_ascii_case : (Binary, Binary) -> Bool
    check_ok(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tprintln(binary::eq_ignore_ascii_case(binary::from_string(\"A\"), binary::from_string(\"a\")))\n\
         }\n",
    );
    // to_ascii_lower : (Binary) -> Binary
    check_ok(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tprintln(binary::to_string(binary::to_ascii_lower(binary::from_string(\"AB\"))))\n\
         }\n",
    );
    // from_int_ascii : (Int, Radix) -> Binary
    check_ok(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tprintln(binary::to_string(binary::from_int_ascii(255, binary::Hex)))\n\
         }\n",
    );
}

// hex_byte gives two uppercase hex digits, padded with a zero, for the low 8
// bits. from_int_ascii is lowercase and drops the leading zero of a value
// under 16, so it can't produce %0D%0A (T-197). The last line is the control,
// because that existing spelling must stay as it is.
#[test]
fn stdlib_binary_hex_byte() {
    run_outputs(
        "import scarlet/binary\n\
         pub fn main() {\n\
         \tprintln(binary::to_string(binary::hex_byte(10)))\n\
         \tprintln(binary::to_string(binary::hex_byte(13)))\n\
         \tprintln(binary::to_string(binary::hex_byte(255)))\n\
         \tprintln(binary::to_string(binary::hex_byte(0)))\n\
         \tprintln(binary::to_string(binary::hex_byte(256)))\n\
         \tprintln(binary::to_string(binary::hex_byte(0 - 1)))\n\
         \tprintln(binary::to_string(binary::from_int_ascii(13, binary::Hex)))\n\
         }\n",
        "Ok(0A)\nOk(0D)\nOk(FF)\nOk(00)\nOk(00)\nOk(FF)\nOk(d)\n",
    );
}

#[test]
fn stdlib_float() {
    run_outputs(
        "import scarlet/float\n\
         pub fn main() {\n\
         \tprintln(float::round(2.7))\n\
         \tprintln(float::floor(2.7))\n\
         \tprintln(float::ceil(2.1))\n\
         \tprintln(float::truncate(2.9))\n\
         \tprintln(float::from_int(5))\n\
         \tprintln(float::to_string(3.14))\n\
         }\n",
        "3\n2\n3\n2\n5.0\n3.14\n",
    );
    run_outputs(
        "import scarlet/float\n\
         pub fn main() {\n\
         \tprintln(float::abs(0.0 - 2.5))\n\
         \tprintln(float::abs(-0.0))\n\
         \tprintln(float::min(1.5, 3.2))\n\
         \tprintln(float::max(1.5, 3.2))\n\
         }\n",
        "2.5\n0.0\n1.5\n3.2\n",
    );
    // `-z` with z = 0.0 must keep the IEEE-754 sign of zero. The `<=` and `>=`
    // pairs pin the boundary where both sides are equal, which a strict `<` or
    // `>` would fail.
    run_outputs(
        "pub fn main() {\n\
         \tx = 2.5\n\
         \tz = 0.0\n\
         \tprintln(1.5 + 2.0)\n\
         \tprintln(1.5 * 2.0)\n\
         \tprintln(-x)\n\
         \tprintln(-z)\n\
         \tprintln(2.5 <= 2.5)\n\
         \tprintln(4.0 >= 4.0)\n\
         \tprintln(3.5 >= 4.0)\n\
         }\n",
        "3.5\n3.0\n-2.5\n-0.0\nTrue\nTrue\nFalse\n",
    );
    // On negatives, floor goes towards -inf while truncate goes towards zero.
    // round sends halves away from zero, and ceil goes towards +inf.
    run_outputs(
        "import scarlet/float\n\
         pub fn main() {\n\
         \tprintln(float::floor(0.0 - 2.7))\n\
         \tprintln(float::ceil(0.0 - 2.1))\n\
         \tprintln(float::round(0.0 - 2.5))\n\
         \tprintln(float::truncate(0.0 - 2.9))\n\
         }\n",
        "-3\n-2\n-3\n-2\n",
    );
}

#[test]
fn stdlib_string() {
    // length counts codepoints, not bytes, so 'héllo' is 5 chars and 6 bytes.
    // split with an empty delimiter takes the char-split branch. trim strips
    // tabs and newlines too. inspect passes a String through verbatim.
    run_outputs(
        "import scarlet/string\n\
         pub fn main() {\n\
         \tprintln(string::length(\"héllo\"))\n\
         \tprintln(string::split(\"abc\", \"\"))\n\
         \tprintln(string::contains(\"abc\", \"z\"))\n\
         \tprintln(string::trim(\"\\t\\nhi\\n\\t\"))\n\
         \tprintln(string::inspect(\"hi\"))\n\
         \tprintln(string::inspect(42))\n\
         }\n",
        "5\n[a, b, c]\nFalse\nhi\nhi\n42\n",
    );
    // replace is a plain substring replace over scalar values. Unlike Gleam's
    // replace, which knows about graphemes, nothing stops it at a bare \r inside
    // a CRLF pair. The hazard T-287 found doesn't exist in this module's model.
    run_outputs(
        "import scarlet/string\n\
         pub fn main() {\n\
         \tprintln(string::replace(\"a-b-c\", \"-\", \"_\"))\n\
         \tprintln(string::replace(\"abc\", \"z\", \"Q\"))\n\
         \tprintln(string::replace(\"a\\r\\nb\", \"\\r\", \"\"))\n\
         }\n",
        "a_b_c\nabc\na\nb\n",
    );
    // to_graphemes keeps an extended grapheme cluster in one piece, where
    // split("") would cut it at every scalar value. 'e' plus a combining acute
    // (U+0301) is 2 scalar values and 1 cluster. The ZWJ family emoji from
    // T-287 is 7 scalar values and 1 cluster.
    run_outputs(
        "import scarlet/array\n\
         import scarlet/string\n\
         pub fn main() {\n\
         \tprintln(string::length(\"e\u{0301}b\"))\n\
         \tprintln(array::length(string::to_graphemes(\"e\u{0301}b\")))\n\
         \tprintln(string::length(\"\u{1F469}\u{200D}\u{1F469}\u{200D}\u{1F467}\u{200D}\u{1F466}\"))\n\
         \tprintln(array::length(string::to_graphemes(\"\u{1F469}\u{200D}\u{1F469}\u{200D}\u{1F467}\u{200D}\u{1F466}\")))\n\
         }\n",
        "3\n2\n7\n1\n",
    );
    // \u{...} spells a code point in Scarlet *source*, and the scanner decodes
    // it. Every \\u{...} below is literal backslash-u-brace text handed to
    // `al run`, not Rust's own escape. Rust's escape only fires in the
    // `expected` argument, to name the same character a second, independent
    // way. 'a\u{0301}' is 2 scalar values, matching `to_graphemes`'s own count
    // above for the same pair.
    run_outputs(
        "import scarlet/string\n\
         pub fn main() {\n\
         \tprintln(\"\\u{E9}\")\n\
         \tprintln(string::length(\"\\u{E9}\"))\n\
         \tprintln(\"\\u{1F469}\")\n\
         \tprintln(string::length(\"\\u{1F469}\"))\n\
         \tprintln(\"a\\u{0301}\")\n\
         \tprintln(string::length(\"a\\u{0301}\"))\n\
         }\n",
        "\u{E9}\n1\n\u{1F469}\n1\na\u{0301}\n2\n",
    );
    // from_code_points goes the other way. An Array(Int) of scalar values
    // rebuilds the String that \u{...} above spells one at a time. It gives
    // Err(Nil) for a code point past U+10FFFF, a surrogate half or a negative
    // number, because UTF-8 can't encode any of those alone.
    run_outputs(
        "import scarlet/string\n\
         pub fn main() {\n\
         \tprintln(string::from_code_points([233]))\n\
         \tprintln(string::from_code_points([128105]))\n\
         \tprintln(string::from_code_points([104, 105]))\n\
         \tprintln(string::from_code_points([]))\n\
         \tprintln(string::from_code_points([1114112]))\n\
         \tprintln(string::from_code_points([55296]))\n\
         \tprintln(string::from_code_points([-1]))\n\
         }\n",
        "Ok(\u{E9})\nOk(\u{1F469})\nOk(hi)\nOk()\nErr(Nil)\nErr(Nil)\nErr(Nil)\n",
    );
}

/// The golden program `array_loops`, with arrays too long for it to be audited before each
/// instruction it runs.
#[test]
fn array_loops_do_the_same_on_long_arrays() {
    let mut src = include_str!("programs/array_loops.sca").to_owned();
    for (short, long) in [
        (
            "sizes = [0, 1, 2, 33]",
            "sizes = [0, 31, 32, 33, 64, 65, 1023, 1024, 1025, 1056, 1057]",
        ),
        (
            "copied = [1, 2, 31, 33]",
            "copied = [1, 32, 33, 1023, 1024, 1025, 1056, 1057, 2049, 40_000]",
        ),
    ] {
        assert!(src.contains(short), "{short}");
        src = src.replace(short, long);
    }
    let out = run_source("run", &src);
    assert!(out.success, "{}\n{}", out.stdout, out.stderr);
    let checked = out.stdout.lines().filter(|l| l.ends_with(" True True"));
    assert_eq!(checked.count(), 11, "{}", out.stdout);
    let copied = out.stdout.lines().skip_while(|l| *l != "repeat");
    let copied = copied.skip(1).take(10).filter(|l| l.ends_with(" True"));
    assert_eq!(copied.count(), 10, "{}", out.stdout);
}
