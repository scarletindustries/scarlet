---
default: minor
---

`scarlet/array` has `take(xs, n)`, the first `n` elements or all of them when there are fewer, `sort(xs, compare)`, which keeps equal elements in order, and `group(xs, key)`, which collects the elements into a map by a key. `int::compare` and `float::compare` give the `Order` that `sort` asks for. `scarlet/map` has `map_values(m, f)`.
