---
default: major
---

Code that could be read two ways is now an error that asks for `{ }` around the part you mean. This covers an operator after a braced branch or lambda (`if a { 1 } else { 2 } |> f`), a `|>` or `or` after a bare `else` branch, `&&` mixed with `||`, comparisons in a row (`a < b < c`), `!a == b`, `a or b |> f`, `a |> fn(x) x |> f`, and an `or` in a match guard. `x <-1` now tells you to write `x < -1`. A line can no longer start with `+`, `*`, `/`, `%`, or `-` and a space: put the sign at the end of the line above.
