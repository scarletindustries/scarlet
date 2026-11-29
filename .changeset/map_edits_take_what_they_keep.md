---
default: patch
---

`map::set` takes the key and the value it is given when nothing reads them again, as it already took the map. A set of a value that is a record is 1% to 7% cheaper in machine instructions, and a set or a delete of a map that something else holds up to 10%. `map::from_list` is 12% to 18% cheaper, `map::merge` 11% to 25% and `map::filter` 16% to 35%, because each is a loop of its own now and calls no closure for each entry but the one it is given. Two things are dearer: a set at a string or record key that the map already has and that the program reads again, by about 9 instructions of 620, and compiling a program that imports scarlet/map, by 0.7 to 0.8 million, which is 1.1% to 1.7% of a small program's whole run. What a program prints does not change. `scarlet dis --instrs` and `scarlet run --counters` show `MapSet` and `MapDelete` for every edit of a map.
