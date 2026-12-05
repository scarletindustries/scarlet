---
default: minor
---

`array::filter_map(xs, f)` calls `f` on each element, keeps what it gives as `Ok`, and leaves out the elements it gives `Err(Nil)` for. `string::split(text, "\n") |> array::filter_map(int::from_string)` gives the numbers in a text.
