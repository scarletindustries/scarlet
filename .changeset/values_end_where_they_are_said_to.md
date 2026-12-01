---
default: patch
---

The VM gives up a value where the compiler says that it ends and nowhere else. It looks no more at what is in a register before it writes there, empties no register that a value is moved out of, and goes over no frame when a function returns. So programs run fewer machine instructions: tak 26.5%, rbtree 22.7%, cfold 18.2%, fib 18.0%, binary_trees 14.6%, deriv 14.1%, towers 12.4%, nbody 12.1%, and each of the 23 benchmarks at least 1.5%, 9.9% in the geometric mean.

Some code is dearer. An Int that nothing uses, that only some ways of a branch use, or that only a built-in looks at, may now cost a `Drop` instruction, where nothing gave it up before. A binary search of an array takes 2.1% more machine instructions, a read of a range by an index up to 2.7% more, and a loop that works out many Ints for nothing up to 35% more.

What a program prints, when it stops and the order of both are as they were. It makes the same cells, and a handle is closed no later. To compile and load a program takes what it took, but for a very long function with a great many Ints in it, which takes up to 5% more.

`scarlet dis --instrs` has `ConstOver`, `FieldOver` and `MoveOver`, which give up what they write over. `scarlet run --counters` counts them under those names. With `--audit=each`, a register that nothing holds has a word in it that stops the run when something takes it for a value's reference or reads a part of it.
