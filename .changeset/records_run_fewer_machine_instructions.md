---
default: patch
---

Making a record or a constructor, matching on it, updating it and reading its fields run fewer machine instructions, and nothing a program prints changes: of the benchmarks towers runs 14% fewer, cfold, queens and rbtree 12%, binary_trees 11%, nbody 10% and richards 7%. A record that is read for the last time just behind an update of it is now updated in place. Reading a long array can cost up to 1.7% more. `scarlet dis --instrs` and `scarlet run --counters` show a match that leaves fields out as `OpenSome2` to `OpenSome8`, and `scarlet dis --stats` counts a second question that is not asked again as `told`.
