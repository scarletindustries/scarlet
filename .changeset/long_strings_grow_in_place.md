---
default: minor
---

A loop that puts parts on the end of a long string or binary takes time in proportion to what it makes. Past 2,016 bytes each part used to copy everything that was there, or everything once in eight bytes. Now `s + x`, `s + "," + x`, `"${s}${n}"`, `binary::append(b, x)`, `<<b:binary, n:8>>` and `<<b:binary, n:8, x:binary>>` write behind what is there when nothing reads it again and nothing else holds it, for up to eight parts. What a program prints does not change, and whatever else holds the string or the binary keeps what it held.

A string of a million bytes put together nine at a time takes 339 machine instructions a turn where it took 127,972, and a byte at a time 301 where it took 16,280. At 10,000 bytes those are 354 for 2,787 and 281 for 607. Below 2,016 bytes nothing is gained. Peak memory of such a loop is the same or less.

A string or a binary that something was put behind past 2,016 bytes, and that a program keeps, holds up to twice its bytes for as long as it is kept, and that counts against the heap's 16 GiB. Below 2,016 bytes a join of two parts costs what it did, and one of three parts or more whose first is a string that is used up there costs up to 24 machine instructions more (1% to 4%), and one of binaries 25 to 52 more (1% to 5%). A string of a little more than a power of two bytes that something is put behind once and that is kept costs up to 7% more to make. Of the benchmarks string_keys runs 0.3% and strings 0.2% fewer machine instructions, and no other moved. `string_build` is a new one.

A function that calls itself is now lent a string or binary that it joins something to, where its caller still holds it.

`scarlet/internal`'s `strings_appended_in_place()` counts joins of more than two parts too, and `scarlet run --counters` counts fewer cells.
