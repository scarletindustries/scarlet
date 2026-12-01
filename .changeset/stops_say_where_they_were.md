---
default: major
---

A program that stops because it is out of heap or stack, or because it came to something that is not built yet, now says which functions it was in. They are under the reason on stderr, a line each (`  in main.fill`), the one that was running first and then those that called it. The first twenty are named and the others are counted. A function that was put into its caller, or that a tail call took the place of, is not among them, and neither is the top level of a module. A stop that is a bug in Scarlet has no such lines.

A big Int that an instruction looks at for the last time is freed there. Before, it was kept until its register was written again or its function returned, so a deep recursion that works out big Ints holds fewer of them. An operator or a comparison on big Ints takes about 20 more machine instructions for it.

The instructions that a program loads as are checked before it runs, as its Core IR is. A program that the check refuses, which would be a bug in Scarlet, stops before it prints anything. To compile and load a program takes 1% to 4% more machine instructions.

`scarlet dis --instrs` shows where each value ends: `end r3` on an Int that an instruction only looks at, `over r2 =` on a write to a register whose value ends, and `drop r3` in a return. `scarlet run --counters` has `cells_caught`, the cells that the VM gave up and no instruction said end there. It is 0, and a run with `--audit` stops if it is not.
