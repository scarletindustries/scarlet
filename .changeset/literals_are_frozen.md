---
default: patch
---

A string or a binary that a program spells is part of the loaded program. Reading one makes no cell, so `internal::cells_made` is lower and a literal costs what a number does: a short one passed to a call was about 100 machine instructions dearer. Two strings compare, and a string hashes, without being copied out first. `s == "x"` is two to four times cheaper. A `match` on strings is cheaper by a sixth for a string that was made, and by up to two thirds for one that was spelt. A map lookup with a short string key is 60% to 70% cheaper. Of the benchmarks strings runs 30% fewer machine instructions, string_keys 21%, json 9% and deriv 5%. Showing several strings at once is up to a quarter cheaper, and `--audit` finds a slice of anything but a binary and a literal that the program does not have. `scarlet dis --instrs` shows a literal as a `Const`.
