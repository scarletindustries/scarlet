---
default: patch
---

A function that calls itself and only looks at a value, as a walk down a list does, no longer gets a reference of its own to it when its caller reads the value again behind the call. It is lent the value, and lends on what it reads of it, so nothing is counted on the way. A value of which more than three fields are read at once is not lent, because it is cheaper to take apart. list runs 31.9% fewer machine instructions, deriv 5.3%, json 2.7% and cfold 1.1%. A return that gives up values is cheaper too (binary_trees 1.2%), and no benchmark runs over 0.3% more. What a program prints, and when it stops, is as it was. It makes as many cells, holds nothing for longer, and closes every handle where it did.

The compiler makes such a function again for the callers that lend to it, at most twice. Compiling, loading and running the programs of the tests and the examples takes 0.6% more machine instructions on average, 2.1% more at most. A program that is mostly such functions takes 3% more with ten of them and 9% with forty, and up to 16% where each is made again twice.

`scarlet dis` lists those with what each is a version of and the parameters that it is lent, and prints `lend` in front of an argument that is lent. `--counters` says how many arguments were lent.
