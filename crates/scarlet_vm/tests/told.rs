//! What a case has told is not asked again behind a join. Each program prints what it prints when
//! its functions are apart, and makes no more cells.

use scarlet_vm::{Audit, Counts, OsHost};

mod common;

use common::apart;

/// What `src` prints, its counts, and how often the compiler had each way ask for itself.
fn run(src: &str) -> (String, Counts, u32) {
    let result = scarlet_core::compile::compile_text(src, None);
    assert!(result.success(), "{src}\n{:?}", result.diagnostics());
    let program = result.into_runnable().expect("a clean compile is runnable");
    let told = scarlet_core::core_ir::Rule::Told;
    let fns = (&program.fns).into_iter();
    let told = fns.map(|f| f.simplified.times(told)).sum();
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    scarlet_vm::run(&program, &mut host, Audit::EachInstruction).expect("it runs");
    let audited = std::mem::take(host.out());
    let counts = scarlet_vm::run_counted(&program, &mut host, Audit::AtEnd).expect("it runs");
    let out = String::from_utf8(std::mem::take(host.out())).expect("UTF-8");
    assert_eq!(audited, out.as_bytes(), "{src}");
    (out, counts, told)
}

/// Three piles, of which one is looked at and then set, by its number.
fn piles(body: &str) -> String {
    format!(
        "type Pile {{\n\tEmpty\n\tDisk(size Int, next Pile)\n}}\n\
         type Piles {{\n\ta Pile\n\tb Pile\n\tc Pile\n\tn Int\n}}\n\
         fn size(p Pile) Int {{\n\tmatch p {{\n\t\tEmpty -> 0\n\t\tDisk(s, q) -> s + 10 * size(q)\n\t}}\n}}\n\
         {body}\
         fn all(t Piles, i Int) Piles {{\n\
         \tif i == 0 {{ t }} else {{ all(push(t, i, i % 3), i - 1) }}\n\
         }}\n\
         pub fn main() {{\n\
         \tt = all(Piles(Empty, Empty, Empty, 0), 9)\n\
         \tprintln(\"${{size(t.a)}} ${{size(t.b)}} ${{size(t.c)}} ${{t.n}}\")\n\
         }}\n"
    )
}

/// The second question is asked of nothing, and the answers are as they were.
#[test]
fn each_way_knows_what_it_is() {
    let push = "fn push(t Piles, size Int, pile Int) Piles {\n\
         \ttop = match pile {\n\t\t0 -> t.a\n\t\t1 -> t.b\n\t\t_ -> t.c\n\t}\n\
         \tmatch top {\n\
         \t\tDisk(s, _) if s <= size -> Piles(..t, n: t.n + 1)\n\
         \t\tEmpty | Disk(..) -> match pile {\n\
         \t\t\t0 -> Piles(..t, a: Disk(size, top))\n\
         \t\t\t1 -> Piles(..t, b: Disk(size, top))\n\
         \t\t\t_ -> Piles(..t, c: Disk(size, top))\n\
         \t\t}\n\
         \t}\n\
         }\n";
    let src = piles(push);
    let (out, counts, told) = run(&src);
    assert_eq!((out.as_str(), counts.cells_live), ("963 741 852 0\n", 0));
    assert!(told > 0);
    let (same, others, _) = run(&apart(&src));
    assert_eq!((same, others.cells_made), (out, counts.cells_made));
    // A push asks whether its pile is 0, and if not whether it is 1, and no more. There are three
    // of each.
    let asked = counts.ops.iter().find(|(op, _)| *op == "JumpUnlessInt");
    assert_eq!(asked.map(|(_, n)| *n), Some(3 * (1 + 2 + 2)));
}

/// Its two questions are the same, and what one of the answers reads is a `KIND`.
const ASKS: &str = r#"
fn free(p Int, n Int) Bool {
	if n > 0 { free(p, n - 1) } else {
		match net::listen("127.0.0.1", p) {
			Ok(_) -> True
			Err(_) -> False
		}
	}
}
fn ask(s KIND, p Int, way Int) (Bool, Int) {
	if way > 9 { ask(s, p, way - 1) } else {
		top = match way {
			0 -> size(s, 2)
			1 -> p + 1
			_ -> p + 2
		}
		is_free = free(p, 1)
		n = match way {
			0 -> top + size(s, 1)
			1 -> top - p
			_ -> top - p
		}
		(is_free, n)
	}
}
pub fn main() { go(0) }
"#;

/// A handle closes where it did. It is held up to the second question, though only one way reads it
/// there, so its port is taken in front of that on every way.
#[test]
fn a_handle_is_held_up_to_the_second_question() {
    let server = r#"import scarlet/net
fn port(s net::Server) Int {
	match net::local_addr(s) {
		Ok(a) -> a.port
		Err(_) -> 0
	}
}
fn size(s net::Server, n Int) Int { if n > 0 { size(s, n - 1) } else { port(s) } }
fn go(way Int) {
	if way < 3 {
		match net::listen("127.0.0.1", 0) {
			Ok(s) -> {
				p = port(s)
				(is_free, n) = ask(s, p, way)
				println("${is_free} ${n - p * 2 == 0 || n == way}")
			}
			Err(_) -> println("no port")
		}
		go(way + 1)
	} else { Nil }
}
"#;
    let string = r#"import scarlet/net
import scarlet/string
fn size(s String, n Int) Int { if n > 0 { size(s, n - 1) } else { string::length(s) } }
fn go(way Int) {
	if way < 3 {
		(_, n) = ask("ab${way}", 3, way)
		println(n)
		go(way + 1)
	} else { Nil }
}
"#;
    let of = |first: &str, kind: &str| format!("{first}{}", ASKS.replace("KIND", kind));
    let (out, _, told) = run(&of(server, "net::Server"));
    assert_eq!((out.as_str(), told), (&*"False True\n".repeat(3), 0));
    // With a string in the place of the server there is nothing that could be seen.
    let (out, _, told) = run(&of(string, "String"));
    assert_eq!(out, "6\n1\n2\n");
    assert!(told > 0);
}

/// A function is left as it was when no way knows enough to answer the second question.
#[test]
fn what_is_still_asked_is_not_copied() {
    let src = r#"fn turn(n Int, k Int) Int { if k > 0 { turn(n + 1, k - 1) } else { n } }
fn ask(p Int, way Int) (Int, Int) {
	if way > 99 { ask(p, way - 1) } else {
		top = match way {
			0 | 1 -> turn(p, 1)
			2 | 3 -> turn(p, 2)
			_ -> turn(p, 3)
		}
		n = turn(top, 1)
		m = match way {
			0 -> n + 1
			2 -> n + 2
			7 -> n + 3
			_ -> n
		}
		(top, m)
	}
}
fn go(way Int) {
	if way < 8 {
		(a, b) = ask(10, way)
		println("${a} ${b}")
		go(way + 1)
	} else { Nil }
}
pub fn main() { go(0) }
"#;
    let (out, _, told) = run(src);
    let want = "11 13\n11 12\n12 15\n12 13\n13 14\n13 14\n13 14\n13 17\n";
    assert_eq!((out.as_str(), told), (want, 0));
    // One case for each way is another matter.
    let alone = src.replace("0 | 1", "0").replace("2 | 3", "2");
    assert!(run(&alone).2 > 0);
}

/// A Bool that the ways give is not asked behind them, whichever of them know it.
#[test]
fn a_bool_that_is_given_is_not_asked() {
    let of = |ways: &str| {
        format!(
            "fn step(n Int, hits Int, sum Int) (Int, Int) {{\n\
             \tif n == 0 {{ (hits, sum) }} else {{\n\
             \t\tx = n * 7 % 11\n\
             \t\t(y, hit) = {ways}\n\
             \t\tmore = sum * 3 % 1000 + y\n\
             \t\tif hit {{ step(n - 1, hits + 1, more) }} else {{ step(n - 1, hits, more) }}\n\
             \t}}\n}}\n\
             pub fn main() {{\n\t(h, s) = step(100, 0, 0)\n\tprintln(\"${{h}} ${{s}}\")\n}}\n"
        )
    };
    let asked = |counts: &Counts| {
        let op = counts.ops.iter().find(|(op, _)| *op == "JumpIfFalse");
        op.map_or(0, |(_, n)| *n)
    };
    let all = of("if x > 8 { (8, True) } else if x < 2 { (2, True) } else { (x, False) }");
    let (out, counts, told) = run(&all);
    assert_eq!(out, "36 522\n");
    assert!(told > 0);
    assert_eq!(asked(&counts), 0);
    // One of them works it out.
    let some = of("if x > 8 { (8, True) } else if x < 2 { (2, x % 2 == 0) } else { (x, False) }");
    let (out, counts, told) = run(&some);
    assert_eq!(out, "27 522\n");
    assert!(told > 0);
    assert!(asked(&counts) < 30, "{}", asked(&counts));
}
