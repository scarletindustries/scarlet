//! What the tests that run programs share.

use scarlet_core::ast::{
    ArrayElement, CallArg, Declaration, Expression, FnBody, InterpPart, Node, SpreadElement,
    Statement,
};

/// A function that gives a value of any type, and is not called.
const NEVER: &str = "never_called";

/// `src` with each of its functions, but for `main`, in a cycle of calls. The simplifier
/// puts no such function in the place of a call and takes the call that makes the cycle out
/// again, so every function is what it would be by itself, and the calls of it are there.
/// So is each lambda in a function, with the function that it is in. One that is made once
/// and called once where it is made is put there all the same.
pub fn apart(src: &str) -> String {
    let parsed = scarlet_core::build::parse(src);
    // Where to put what, by line and column, which is in bytes.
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
        let again = format!(" if 1 == 2 {{ {NEVER}({name}) }} else {{");
        for lambda in lambdas(&body.body) {
            let span = lambda.span();
            puts.push(((span.start_line, span.start_column), format!("{{{again} ")));
            puts.push(((span.end_line, span.end_column), " } }".to_string()));
        }
        if &**name == "main" {
            continue;
        }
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
            let bytes = i32::try_from(c.len_utf8()).expect("a few");
            (line, column + bytes)
        };
    }
    assert_eq!(puts.next(), None, "{src}");
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out + &format!("fn {NEVER}(x a) b {{ {NEVER}(x) }}\n")
}

/// How deep in others a lambda may be. The front end goes as deep as braces do.
const DEEP: usize = 3;

/// The body of each lambda in `nodes`, but for those that are deep in others.
fn lambdas(nodes: &[Node]) -> Vec<&Expression> {
    let mut found = Vec::new();
    let mut inner = Vec::new();
    nodes.iter().for_each(|node| in_node(node, &mut inner));
    let mut work: Vec<(&Expression, usize)> = inner.drain(..).map(|e| (e, 0)).collect();
    while let Some((e, mut depth)) = work.pop() {
        if let Expression::FunctionExpression(f) = e {
            if depth == DEEP {
                continue;
            }
            found.push(&*f.body);
            depth += 1;
        }
        in_expression(e, &mut inner);
        work.extend(inner.drain(..).map(|e| (e, depth)));
    }
    found
}

fn in_node<'e>(node: &'e Node, out: &mut Vec<&'e Expression>) {
    match node {
        Node::Expression(e) => out.push(e),
        Node::Statement(of) => match &**of {
            Statement::Binding(b) => out.push(&b.init),
            Statement::Backpass(b) => out.push(&b.call),
            Statement::Declaration { .. } | Statement::ImportDeclaration(_) => {}
        },
    }
}

/// What is right in `e`, but for the sizes in a binary pattern.
fn in_expression<'e>(e: &'e Expression, out: &mut Vec<&'e Expression>) {
    match e {
        Expression::ArrayExpression(a) => out.extend(a.elements.iter().map(|e| match e {
            ArrayElement::Expression(e)
            | ArrayElement::SpreadElement(SpreadElement { expression: e, .. }) => e,
        })),
        Expression::ArrayIndexExpression(a) => out.extend([&*a.expression, &*a.index]),
        Expression::BinaryExpression(b) => out.extend([&*b.left, &*b.right]),
        Expression::BinaryLiteral(b) => {
            for seg in &b.segments {
                out.push(&seg.value);
                out.extend(seg.spec.size_expr());
            }
        }
        Expression::BlockExpression(b) => b.body.iter().for_each(|node| in_node(node, out)),
        Expression::FunctionCallExpression(f) => {
            out.push(&f.callee);
            out.extend(f.arguments.iter().map(|arg| match arg {
                CallArg::Positional(e) | CallArg::Spread(e) => e,
                CallArg::Labeled { value, .. } => value,
            }));
        }
        Expression::FunctionExpression(f) => out.push(&f.body),
        Expression::IfExpression(i) => out.extend([&*i.condition, &*i.body, &*i.else_body]),
        Expression::InterpolatedString(s) => {
            out.extend(s.parts.iter().filter_map(|part| match part {
                InterpPart::Expr(e) => Some(&**e),
                InterpPart::Literal(_) => None,
            }));
        }
        Expression::MatchExpression(m) => {
            out.push(&m.subject);
            for arm in &m.arms {
                out.extend(&arm.guard);
                out.push(&arm.body);
            }
        }
        Expression::OrExpression(o) => out.extend([&*o.expression, &*o.body]),
        Expression::PipeExpression(p) => out.extend([&*p.left, &*p.right]),
        Expression::PropertyAccessExpression(p) => out.push(&p.left),
        Expression::RangeExpression(r) => out.extend([&*r.start, &*r.end]),
        Expression::TupleExpression(t) => out.extend(&t.elements),
        Expression::UnaryExpression(u) => out.push(&u.expression),
        Expression::ErrorNode(_)
        | Expression::Identifier(_)
        | Expression::NumberLiteral(_)
        | Expression::ModuleAccessExpression(_)
        | Expression::StringLiteral(_) => {}
    }
}
