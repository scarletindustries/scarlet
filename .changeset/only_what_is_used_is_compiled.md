---
default: patch
---

A function of the standard library that a program does not use is no longer compiled with it, so a small program that imports a module starts with about 10% fewer machine instructions. `scarlet dis --fn` finds such a function only in a program that uses it. A map that has functions as its keys may list its entries in another order than before.
