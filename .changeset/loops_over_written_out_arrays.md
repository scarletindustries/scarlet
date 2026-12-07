---
default: patch
---

A loop over a short array that is written out where the loop is called, like `array::fold([a, b, c], 0, fn(s, x) s + x)`, is now unrolled. The array is never made, and the loop runs a quarter to two thirds fewer machine instructions. This is done for up to eight elements, in functions other than `main`, unless the loop is the last thing the function does or is given something that may hold a file or a socket. Small functions that are composed up to six deep, where it was three, can run inside `array::map` and other loops without a call for each. The closures benchmark runs 56% fewer machine instructions. Nothing a program prints changes, but a stop may name fewer of the lambdas it was in.
