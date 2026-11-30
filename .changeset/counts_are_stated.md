---
default: patch
---

The compiler now says where every value ends, and a program is checked for that before it runs. It says of each value that is read whether the function gives it away, lends it or copies it, and of each that ends otherwise where it is dropped, Ints, strings and values of any type among them. A checker goes over every function when a program is loaded and refuses one in which a value would be freed twice, used after it was freed or never freed. A program that the compiler made is never refused, unless there is a bug in the compiler, and then the run stops before it starts and names the function. The VM goes on counting by itself for now.

A tuple takes its elements, a closure what it captures, a global what it is set to and a call the function value that it calls, where they are read for the last time, so a reference is neither added nor given up for it. closures runs 3.0% fewer machine instructions, json 1.5% and nbody 1.3%, and no other benchmark moved by more than 0.4%. A string that ends in front of a call is given up there and not at the end of its function, which is an instruction more: the dearest program of the tests and the examples runs 3.2% more of the VM's. What a program prints, and when it stops, is as it was. It makes no more cells, and a handle is closed no later.

Compiling takes up to 3.8% more machine instructions, and compiling and loading up to 5.6%, for a file of 500 matches in a row.

`scarlet dis` prints `give` in front of a value that ends where it is only looked at, and `copy` in front of one that is kept there and read again. One `drop` may name several values.
