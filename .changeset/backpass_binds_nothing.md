---
default: minor
---

A backpass can bind nothing. `<- f(x)` hands the rest of the block to `f` as a function of no arguments, `f(x, fn() { .. })`. So a line that starts with `<-` is a statement of its own, and the names that a backpass binds go on the same line as their `<-`.
