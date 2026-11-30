---
default: minor
---

The compiler puts a small function, a function that is called in one place, and a lambda that is made where it is called in the place of the call. It does so within a module, and from the standard library into any module. A call of another module of yours stays a call. `result::then`, `option::map`, `option::unwrap` and pipes of them make no closure and no `Option` or `Result` on the way. json runs 41% fewer machine instructions, bounce 29%, towers 22%, rbtree and queens 18%, spectral_norm 16%, richards 15%, fannkuch 11%, permute 10%, map_churn 9% and list, strings, string_keys, storage, deriv and nbody 0.4% to 5%. No other benchmark moved. A function whose one call is behind a branch that is seldom taken may make each call of the function around it up to about 50 machine instructions dearer. Compiling takes no more machine instructions for an empty program, 4% more for one that imports most of the standard library, 8% to 15% more for json and richards, and up to 68% more for a file of nothing but small functions or `result::then`.

A program makes no more cells than it did, but for a rare record that is taken apart and put together again where two branches meet, and a handle is closed no later. Prints, stops and the order of both are as they were. `internal::stack_depth` counts the frames there are, so it gives a smaller number inside a function that was inlined, and `internal::cells_made` may.

`scarlet dis` names in front of each function those that were inlined into it, and lists every function as before. `scarlet dis --stats` counts what was inlined and why.
