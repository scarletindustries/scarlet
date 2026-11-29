---
default: minor
---

`string::join(parts, separator)` and `string::concat(parts)` put an array of strings together. They take time in proportion to how many parts there are and the string they make, whatever else holds them, so they are the way to build a long string from many. `string::replace` and `binary::concat` work the same way now. Each of the four makes one cell, or none when a string or a binary that is there is all of the result, or nothing is replaced. `int::from_string` gives its `Result` without an `Option` in between.

A replacement of four places in a row of 43 bytes is 5,720 to 1,430 machine instructions with everything round it, of 180 places in 2,000 bytes 326,000 to 27,000, and one that finds nothing in 10 bytes 1,440 to 680. A join of 10 strings of 6 bytes is 8,940 as a fold and 1,700 as `string::join`, and of 1,000 it is 2.8 million and 118,000. `binary::concat` of 5 binaries of 4 bytes is 15,900 to 1,350. `int::from_string` is 27% cheaper for a short Int. `binary::append` and a binary literal made of binaries write whole words: two of 4 bytes are 2,460 to 820, and 4 bytes behind 400 are 53,000 to 1,150. Of the benchmarks strings runs 16.4% fewer machine instructions and makes 1.8 million cells fewer, and no other moved.

`binary::concat` of one binary that is no slice gives that binary. A program that measures `internal::cells_made` sees fewer cells.
