---
default: minor
---

A function that calls itself and is handed a lambda is compiled once more for that lambda, with the lambda in it, as long as it does nothing with the lambda but call it and pass it on. So `array::fold`, `map`, `filter`, `each`, `find`, `any` and `all`, `map::fold`, and loops of your own make no closure and call no value where the lambda is written at the call or captures what is. closures runs 19% fewer machine instructions, strings 9%, rbtree and nbody 3%, string_keys 0.5% and bounce 0.4%. No other benchmark moved. A recursion that goes on behind a call of itself is compiled for a lambda only where it calls the lambda often enough for what that captured. One closure that is handed to several loops costs more where they have no elements, up to 1.8 times with eight captures. This is done within a module, and for functions of the standard library in any module. Each module has its own copies.

Compiling takes no more for a program that hands no lambdas to loops, and up to 45% more machine instructions for a file of nothing else. The copies of a program have at most as much code as the program, or 2,000 nodes.

What a program prints, when it stops and the order of both are as they were. It makes no more cells, and a handle is closed no later. `internal::stack_depth` is one less in a lambda that is in a loop.

`scarlet dis` lists the copies behind the other functions, as `fold[fn]` for `array::fold` with a lambda and `fold[fn[double]]` where the lambda captured `double`, and says in front of each what it is a copy of. `scarlet dis --stats` counts the calls of copies as "called a clone".
