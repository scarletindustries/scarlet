---
default: major
---

A map with String or Binary keys, or with keys that hold them, lists its entries in a different order than before. The hash takes the bytes of one eight at a time, the last few too, where it took those one by one. The order still depends only on what the map holds, and is the same on every run and every machine. A map none of whose keys holds a String or a Binary lists them as it did.

A lookup by a String key of up to 64 bytes runs 19% to 35% fewer machine instructions, which is 22% to 35% when it finds the key and 19% to 30% when it doesn't. A `map::set` with a short one runs 14% fewer. `==` of two strings that are not the same literal is up to 17% cheaper. Binaries are compared and hashed a word at a time, so `==` of two of 100 bytes takes a seventh of what it did, and a lookup by one of 100 bytes a sixth. A pattern with a literal prefix is 3% to 54% cheaper. `==` of two binaries of different lengths is 2% dearer, and so is `==` of two constructors with no fields, and a lookup by an Int past 2^50 is 3% dearer. Of the benchmarks string_keys runs 7.3% fewer machine instructions, map_churn 1.6%, richards 1.0% and json 0.5%.
