---
default: patch
---

An interpolation, and a chain of `+` on strings, makes one string and nothing on the way to it. `a + b + c` made two, and each number in a `${}` was a string of its own first. What a program prints does not change, and the parts are worked out in the order they are written in, each once. Where one part is all the text there is, as in `"" + s`, the result is that part. A handle is closed where it was before.

`s + "ab"` runs 48% fewer machine instructions, `a + b + c` 67%, a chain of 8 83%, an interpolation of three parts 49%, of eight Ints 48%, of a Bool or a constructor with no fields 62% or more, and two strings of 1,000 bytes 30%. `int::to_string(n) + s` is 52% less. Of the benchmarks string_keys runs 28.8% fewer and strings 24.9%, and no other moved. A chain holds all of its parts until the last is there, so a function with one in it may take a few words more of stack in each call. A function that holds more than a frame has room for still has its joins made in pieces, so one of those makes more than one string.

`scarlet dis` lists a chain as one `StringConcatMany` of its parts, which may be numbers, and `scarlet run --counters` counts fewer cells, `Concat`s and `ToString`s.
