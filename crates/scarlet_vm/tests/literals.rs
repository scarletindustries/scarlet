//! A string or a binary that a program spells is no cell of the heap. These run programs
//! end to end whose values are some of them spelt and some made as the program runs, and
//! check that nothing a program can ask tells the two apart.

use scarlet_vm::{Audit, OsHost, Stop};

mod common;

fn compile(src: &str) -> scarlet_core::core_ir::Program {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{:?}", result.diagnostics());
    result.into_runnable().expect("a clean compile is runnable")
}

fn run(src: &str, audit: Audit) -> Result<String, Stop> {
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    scarlet_vm::run(&compile(src), &mut host, audit)?;
    Ok(String::from_utf8(std::mem::take(host.out())).expect("println writes UTF-8"))
}

/// `src` prints `want`, as it is and with no function in the place of a call of it.
fn prints(src: &str, want: &str) {
    for src in [src, &common::apart(src)] {
        for audit in [Audit::AtEnd, Audit::EachInstruction] {
            assert_eq!(run(src, audit).as_deref(), Ok(want), "{src}");
        }
    }
}

/// `made(s)` has the bytes of `s` and was made by the program as it ran, and `cut(b)` has
/// the bits of `b` and is a slice of something that was.
const MADE: &str = "import scarlet/array\n\
     import scarlet/binary\n\
     import scarlet/int\n\
     import scarlet/internal\n\
     import scarlet/json\n\
     import scarlet/map\n\
     import scarlet/result\n\
     import scarlet/string\n\
     fn made(s String) String { result::unwrap(binary::to_string(binary::from_string(s)), \"!\") }\n\
     fn cut(b Binary) Binary {\n\
     \tresult::unwrap(binary::slice_bits(<<5:size(3), b:binary, 1:size(2)>>, 3, binary::bit_size(b)), <<0>>)\n\
     }\n";

/// Everything a program can ask of two strings, as text.
const ASK: &str = "type R {\n\tname String\n\tnext Option(R)\n}\n\
     fn pick(s String) Int {\n\
     \tmatch s {\n\
     \t\t\"\" -> 0\n\
     \t\t\"one\" -> 1\n\
     \t\t\"two, or more\" -> 2\n\
     \t\t\"漢字\" -> 3\n\
     \t\t_ -> 9\n\
     \t}\n\
     }\n\
     fn same(a x, b x) Bool { a == b }\n\
     fn hold(s String) fn() String { fn() { s + s } }\n\
     fn ask(s String, t String) Array(String) {\n\
     \tm = map::set(map::set(map::new(), s, 1), t, 2)\n\
     \tb = binary::from_string(s)\n\
     \t[\n\
     \t\ts, t, s + t, \"${s}${t}\", string::inspect((s, [t], Some(s))), \"${s == t} ${same(s, t)} ${s != t}\",\n\
     \t\t\"${same((s, [t]), (t, [s]))} ${same(Some(s), Some(t))} ${same([s, t], [s, s])}\",\n\
     \t\t\"${string::length(s)} ${string::contains(s, t)} ${string::split(s, t)} ${string::split(s, \"\")}\",\n\
     \t\t\"${string::trim(s)}|${string::to_graphemes(t)}|${string::replace(s, t, \"-\")}\",\n\
     \t\t\"${m} ${map::get(m, s)} ${map::has(m, t)} ${map::size(m)} ${map::delete(m, t)} ${map::get(m, \"one\")}\",\n\
     \t\t\"${map::get(map::set(map::new(), (s, [t]), 7), (t, [s]))} ${map::get(map::set(map::new(), [s], 7), [s])}\",\n\
     \t\t\"${pick(s)} ${pick(t)} ${int::from_string(s)} ${hold(s)()}\",\n\
     \t\t\"${R(s, Some(R(t, None)))} ${R(..R(s, None), name: t)} ${array::contains([t, \"x\"], s)}\",\n\
     \t\t\"${json::encode(json::Object([(s, json::Str(t)), (t, json::Number(s))]))}\",\n\
     \t\t\"${json::encode(json::Number(s))} ${json::parse(s) == json::parse(t)}\",\n\
     \t\t\"${b} ${binary::byte_size(b)} ${binary::index_of(b, binary::from_string(t), 0)} ${<<s:utf8, 1, t:utf8>>}\",\n\
     \t\t\"${<<s:utf8>> == <<t:utf8>>} ${binary::to_string(binary::append(b, <<>>))} ${cut(b) == b}\"\n\
     \t]\n\
     }\n";

/// Whatever is asked of two strings, the answer is the same whichever of them the program
/// spells and whichever it made.
#[test]
fn a_string_is_the_same_spelt_or_made() {
    let texts = [
        "",
        "one",
        "two, or more",
        "漢字",
        " x ",
        "o",
        "12",
        "1e9",
        "\\\"q\\\"",
        "eight ch",
        "a much longer text, of more than twenty bytes",
        "e\u{301}",
        "\\n",
    ];
    let pairs = texts.iter().flat_map(|s| texts.iter().map(move |t| (s, t)));
    let asked: String = pairs
        .map(|(s, t)| {
            format!(
                "\tall = [ask(\"{s}\", \"{t}\"), ask(made(\"{s}\"), \"{t}\"), \
                 ask(\"{s}\", made(\"{t}\")), ask(made(\"{s}\"), made(\"{t}\"))]\n\
                 \tcheck(all)\n"
            )
        })
        .enumerate()
        .map(|(i, body)| format!("fn q{i}() Nil {{\n{body}}}\n"))
        .collect();
    let calls: String = (0..texts.len() * texts.len())
        .map(|i| format!("\tq{i}()\n"))
        .collect();
    let src = format!(
        "{MADE}{ASK}\
         fn check(all Array(Array(String))) Nil {{\n\
         \tfirst = all[0] or []\n\
         \tif array::all(all, fn(a) a == first) {{ print(\".\") }} else {{ println(all) }}\n\
         }}\n\
         {asked}pub fn main() {{\n{calls}}}\n"
    );
    let want = ".".repeat(texts.len() * texts.len());
    assert_eq!(run(&src, Audit::AtEnd).as_deref(), Ok(&*want));
}

/// One of those, spelt out.
#[test]
fn what_a_spelt_string_answers() {
    let src =
        format!("{MADE}{ASK}pub fn main() {{\n\tarray::each(ask(\"a, b\", \", \"), println)\n}}\n");
    prints(
        &src,
        "a, b\n, \na, b, \na, b, \n(\n  a, b,\n  [, ],\n  Some(a, b)\n)\nFalse False True\n\
         False False False\n4 True [a, b] [a, ,,  , b]\na, b|[,,  ]|a-b\n\
         {a, b: 1, , : 2} Some(1) True 2 {a, b: 1} None\nNone Some(7)\n9 9 Err(Nil) a, ba, b\n\
         R {\n  name: a, b,\n  next: Some(\n    R{ name: , , next: None }\n  )\n} R{ name: , , next: None } False\n\
         {\"a, b\":\", \",\", \":null}\nnull True\n\
         <<97, 44, 32, 98>> 4 Some(1) <<97, 44, 32, 98, 1, 44, 32>>\nFalse Ok(a, b) True\n",
    );
}

/// A loop over literals makes no cell, whatever it does with them but join them.
#[test]
fn a_literal_makes_no_cell() {
    let src = |step: &str| {
        format!(
            "import scarlet/internal\n\
             import scarlet/map\n\
             fn id(s String) String {{ s }}\n\
             fn pick(s String) Int {{\n\
             \tmatch s {{\n\t\t\"a\" -> 1\n\t\t\"b\" -> 2\n\t\t_ -> 3\n\t}}\n\
             }}\n\
             fn none(b Binary) Bool {{ b == <<>> }}\n\
             fn each(n Int, m map::Map(String, Int), t Int) Int {{\n\
             \tif n == 0 {{ t }} else {{ each(n - 1, m, t + {{ {step} }}) }}\n\
             }}\n\
             pub fn main() {{\n\
             \tm = map::set(map::set(map::new(), \"a\", 1), \"${{1}}b\", 2)\n\
             \tmade = internal::cells_made()\n\
             \tt = each(100, m, 0)\n\
             \tprintln(internal::cells_made() - made)\n\
             \tprintln(t)\n\
             }}\n"
        )
    };
    for (step, t) in [
        ("if id(\"a\") == \"a\" { 1 } else { 2 }", 100),
        ("pick(\"a\") + pick(id(\"b\")) + pick(\"漢\")", 600),
        ("map::get(m, \"a\") or 5", 100),
        ("map::get(m, \"1b\") or 5", 200),
        ("map::get(m, \"2b\") or 5", 500),
        ("if none(<<>>) { 1 } else { 2 }", 100),
        (
            "if id(\"a much longer text than that\") == id(\"a\") { 1 } else { 2 }",
            200,
        ),
    ] {
        prints(&src(step), &format!("0\n{t}\n"));
    }
    // A cell that holds one is the only cell.
    let held = src("match [id(\"a\"), \"b\"] {\n [a, ..] -> pick(a)\n _ -> 4\n }");
    prints(&held, "100\n100\n");
}

/// A literal is as long as it is. One that a cell would have to keep in a box is a key, is
/// cut up, is joined and is printed as any other.
#[test]
fn a_long_literal_is_a_string() {
    for n in [251, 252, 253, 254, 255, 2000, 20_000] {
        for (unit, scalars) in [("abcdefgh", 8), ("漢é😀", 3)] {
            let text = unit.repeat(n);
            let src = format!(
                "{MADE}pub fn main() {{\n\
                 \ts = \"{text}\"\n\
                 \tt = made(s)\n\
                 \tm = map::set(map::set(map::new(), s, 1), t, 2)\n\
                 \tprintln(\"${{string::length(s)}} ${{s == t}} ${{m == map::set(map::new(), t, 2)}}\")\n\
                 \tprintln(\"${{map::size(m)}} ${{map::get(m, \"{text}\")}} ${{map::get(m, s + \"x\")}}\")\n\
                 \tprintln(\"${{string::length(s + t)}} ${{string::split(s, \"{unit}\") == string::split(t, made(\"{unit}\"))}}\")\n\
                 \tb = binary::from_string(s)\n\
                 \tprintln(\"${{binary::byte_size(b)}} ${{binary::to_string(binary::drop_bytes(b, {cut}))}}\")\n\
                 \tprintln(s == \"{text}!\")\n\
                 \tprintln(s)\n\
                 }}\n",
                cut = text.len() - unit.len(),
            );
            let (len, bytes) = (scalars * n, text.len());
            let want = format!(
                "{len} True True\n1 Some(2) None\n{} True\n{bytes} Ok({unit})\nFalse\n{text}\n",
                2 * len
            );
            assert_eq!(run(&src, Audit::AtEnd).as_deref(), Ok(&*want), "{n}");
        }
    }
}

/// A literal in a module's toplevel, in a function, behind an `or` and in a field that an
/// update leaves alone is the one the functions spell.
#[test]
fn a_literal_is_one_wherever_it_is_spelt() {
    prints(
        "import scarlet/internal\n\
         import scarlet/map\n\
         type R {\n\tname String\n\tn Int\n}\n\
         const greeting = \"hello\"\n\
         const names = [\"hello\", \"you\", \"hello\"]\n\
         const known = map::from_list([(\"hello\", 1), (\"you\", 2)])\n\
         const first = R(\"hello\", 0)\n\
         fn third(xs Array(String)) String { xs[3] or \"hello\" }\n\
         fn up(n Int, r R) R { if n == 0 { r } else { up(n - 1, R(..r, n: r.n + n)) } }\n\
         pub fn main() {\n\
         \tprintln(greeting)\n\
         \tprintln(greeting == { names[2] or \"none\" })\n\
         \tprintln(map::get(known, greeting))\n\
         \tprintln(third(names) == greeting)\n\
         \tprintln(up(3, first))\n\
         \tprintln(up(3, R(..first, name: \"you\")))\n\
         }\n",
        "hello\nTrue\nSome(1)\nTrue\nR{ name: hello, n: 6 }\nR{ name: you, n: 6 }\n",
    );
}

/// Binaries, some of them the one empty literal, some the text of a literal and some made,
/// at any bit.
#[test]
fn a_binary_is_the_same_spelt_or_made() {
    let src = format!(
        "{MADE}\
         fn head(b Binary) String {{\n\
         \tmatch b {{\n\
         \t\t<<\"GET \", rest:binary>> -> \"get ${{rest}}\"\n\
         \t\t<<\"漢\", x, _:binary>> -> \"kan ${{x}}\"\n\
         \t\t<<>> -> \"none\"\n\
         \t\t<<x:size(3), rest:size(5), _:binary>> -> \"${{x}} ${{rest}}\"\n\
         \t\t_ -> \"short\"\n\
         \t}}\n\
         }}\n\
         fn ask(b Binary, c Binary) Array(String) {{\n\
         \tm = map::set(map::set(map::new(), b, 1), c, 2)\n\
         \t[\n\
         \t\t\"${{b}} ${{b == c}} ${{head(b)}} ${{m}} ${{map::get(m, b)}} ${{map::get(m, <<>>)}}\",\n\
         \t\t\"${{binary::bit_size(b)}} ${{binary::byte_size(c)}} ${{binary::byte_at(b, 1)}}\",\n\
         \t\t\"${{binary::append(b, c)}} ${{binary::append(c, <<>>)}} ${{<<b:binary, 7:size(3), c:binary>>}}\",\n\
         \t\t\"${{binary::index_of(b, c, 0)}} ${{binary::slice_bits(b, 1, 6)}} ${{binary::slice_bits(b, 0, 0) == Ok(<<>>)}}\",\n\
         \t\t\"${{binary::to_string(b)}} ${{binary::eq_ignore_ascii_case(b, c)}} ${{binary::to_ascii_lower(b)}}\",\n\
         \t\t\"${{binary::parse_int(b, binary::Dec)}} ${{Some((b, [c]))}}\"\n\
         \t]\n\
         }}\n\
         fn asked(bs Array(Binary), cs Array(Binary)) Array(Array(String)) {{\n\
         \tarray::fold(bs, [], fn(acc, b) {{ array::fold(cs, acc, fn(acc, c) {{ [..acc, ask(b, c)] }}) }})\n\
         }}\n\
         fn check(all Array(Array(String))) Nil {{\n\
         \tfirst = all[0] or []\n\
         \tif array::all(all, fn(a) a == first) {{ print(\".\") }} else {{ println(all) }}\n\
         }}\n\
         fn ways(b Binary, text String) Array(Binary) {{\n\
         \t[b, cut(b), cut(cut(b)), binary::from_string(text), binary::from_string(made(text)), <<text:utf8>>]\n\
         }}\n\
         pub fn main() {{\n\
         \tall = [ways(<<>>, \"\"), ways(<<\"GET /\">>, \"GET /\"), ways(<<\"漢!\">>, \"漢!\"), ways(<<\"12\">>, \"12\")]\n\
         \tarray::each(all, fn(bs) {{ array::each(all, fn(cs) {{ check(asked(bs, cs)) }}) }})\n\
         \tprintln(\"\")\n\
         \tprintln(ask(<<>>, <<\"GET \">>))\n\
         }}\n"
    );
    let got = run(&src, Audit::AtEnd).expect("it runs");
    let (dots, rest) = got.split_once('\n').expect("two lines");
    assert_eq!(dots, ".".repeat(16));
    assert!(rest.contains("<<>> False none"), "{rest}");
}

/// What is sent to a file is the bytes of the literal, and its path may be one too.
#[test]
fn a_literal_goes_out_as_its_bytes() {
    let dir = std::env::temp_dir().join(format!("scarlet-vm-{}-literals", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let path = dir.join("out.txt");
    let path = path.to_str().expect("UTF-8");
    let src = format!(
        "import scarlet/binary\n\
         import scarlet/io\n\
         pub fn main() {{\n\
         \tprintln(io::write_text(\"{path}\", \"漢é text\"))\n\
         \tprintln(io::read_text(\"{path}\"))\n\
         \tprintln(io::read_file(\"{path}\") == Ok(binary::from_string(\"漢é text\")))\n\
         \tprintln(io::write_file(\"{path}\", <<>>))\n\
         \tprintln(io::read_file(\"{path}\") == Ok(<<>>))\n\
         \tprint(\"no newline\")\n\
         \tprint(\"\")\n\
         \tprintln(<<>>)\n\
         }}\n"
    );
    prints(
        &src,
        "Ok(Nil)\nOk(漢é text)\nTrue\nOk(Nil)\nTrue\nno newline<<>>\n",
    );
    std::fs::remove_dir_all(&dir).expect("it was made");
}

/// A listing shows a string as it is spelt and a binary by its length in bits, as constants.
#[test]
fn a_listing_shows_literals() {
    let program = compile(
        "fn f(s String, b Binary) Int {\n\
         \tmatch (s, b) {\n\
         \t\t(\"one \\\"x\\\"\", <<\"GET \", _:binary>>) -> 1\n\
         \t\t_ -> 2\n\
         \t}\n\
         }\n\
         pub fn main() {\n\
         \tprintln(\"漢\\n\")\n\
         \tprintln(\"\")\n\
         \tprintln(<<>>)\n\
         \tprintln(f(\"one \\\"x\\\"\", <<1>>))\n\
         }\n",
    );
    let listing = scarlet_vm::listing(&program).expect("it loads");
    let all: String = (0..).map_while(|i| listing.function(i)).collect();
    for shown in [
        "Const(\"漢\\n\")",
        "Const(\"\")",
        "Const(0 bits)",
        "Const(32 bits)",
        "\"one \\\"x\\\"\") -> ",
    ] {
        assert!(all.contains(shown), "{shown} in:\n{all}");
    }
}
