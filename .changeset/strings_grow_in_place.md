---
default: minor
---

`a + b` and `"${a}${b}"` put `b` behind `a` in `a`'s own cell, and make no new string, when nothing reads `a` again, nothing else holds it and it has room. What a program prints does not change. Whatever still holds `a` keeps the string it held. `scarlet/internal` has `strings_appended_in_place()`, which counts the joins that made no string.

A loop that adds one byte at a time runs 48% fewer machine instructions a turn at 100 bytes, 75% at 1,000 and 77% at 10,000, where it makes a tenth of the cells in half the heap. Adding 9 bytes at a time is 7% dearer at 90 bytes, 46% cheaper at 900 and 1% dearer past 2,016 bytes, where a string has an allocation of its own. A join of two strings that looks for room and has none is about 80 instructions dearer, which is 8% where both were made for it. A join of three parts or more, or with a number or a literal first, is as it was. Of the benchmarks string_keys runs 10.2% fewer machine instructions and makes 4.5 million cells fewer, strings 0.13% more, and no other moved.

`scarlet dis --instrs` shows the first part of a join that takes it as `move`, and `scarlet run --counters` counts fewer cells.
