---
default: patch
---

A loop over an array by `[h, ..t]` runs one VM instruction fewer in each turn, and nothing a program prints changes: the closures benchmark runs 2% fewer machine instructions. `scarlet dis --instrs` and `--counters` show the new instruction as `ArrayNext`.
