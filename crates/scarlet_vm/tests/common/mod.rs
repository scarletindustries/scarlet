//! What the tests that run programs share.

use scarlet_core::ast::{Declaration, Expression, FnBody, Node, Statement};

/// A function that gives a value of any type, and is not called.
const NEVER: &str = "never_called";

/// `src` with each of its functions, but for `main`, in a cycle of calls. The simplifier
/// puts no such function in the place of a call and takes the call that makes the cycle out
/// again, so every function is what it would be by itself, and the calls of it are there.
/// A lambda that is called where it is made is put there all the same.
pub fn apart(src: &str) -> String {
    let parsed = scarlet_core::build::parse(src);
    // Where to put what, by line and column.
    let mut puts: Vec<((i32, i32), String)> = Vec::new();
    for node in &parsed.ast.body {
        let Node::Statement(of) = node else { continue };
        let Statement::Declaration { decl, .. } = &**of else {
            continue;
        };
        let Declaration::Function(f) = &**decl else {
            continue;
        };
        let FnBody::Block(Expression::BlockExpression(body)) = &f.body else {
            continue;
        };
        let name = &f.identifier.name;
        if &**name == "main" {
            continue;
        }
        let again = format!(" if 1 == 2 {{ {NEVER}({name}) }} else {{");
        let span = body.span;
        puts.push(((span.start_line, span.start_column + 1), again));
        puts.push(((span.end_line, span.end_column - 1), " }".to_string()));
    }
    puts.sort();
    let mut out = String::new();
    let mut puts = puts.into_iter().peekable();
    let (mut line, mut column) = (0, 0);
    for c in src.chars() {
        while let Some((_, text)) = puts.next_if(|(at, _)| *at == (line, column)) {
            out.push_str(&text);
        }
        out.push(c);
        (line, column) = if c == '\n' {
            (line + 1, 0)
        } else {
            (line, column + 1)
        };
    }
    assert_eq!(puts.next(), None, "{src}");
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out + &format!("fn {NEVER}(x a) b {{ {NEVER}(x) }}\n")
}
