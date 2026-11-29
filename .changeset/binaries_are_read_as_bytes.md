---
default: minor
---

Binaries are read and written without a big number or a list of bytes in between. What a program prints does not change. `binary::byte_at` is one instruction, and 44% fewer machine instructions with everything round it. A pattern that reads an Int of up to 50 bits is 60 to 74% cheaper, so a loop of `<<x:8, ..rest>>` is 2,400 a byte to 830. `<<n:8>>` is 2,100 to 430, `binary::to_string` of 60 bytes 2,550 to 920 and of 3,000 73,000 to 3,700, `binary::from_string` 43 to 65% cheaper, `binary::index_of` of 4 bytes that are not among 1,000 56,000 to 1,600, and `binary::to_ascii_lower`, `binary::eq_ignore_ascii_case` and `binary::parse_int` 20 to 95%.

`binary::append(a, b)` and `<<a:binary, n:8>>` put `b` behind `a` in `a`'s own cell, and make no new binary, when nothing reads `a` again, nothing else holds it, no slice of it is left and it has room. Whatever still holds `a`, or a slice of it, keeps what it held. A loop that adds one byte at a time is 660 to 290 a turn at 100 bytes, 940 to 250 at 1,000 and 2,570 to 680 at 10,000, where it makes a tenth of the cells in half the heap. An append that looks for room behind `a` and finds none, as one of hundreds of bytes does, is 1 to 5% dearer.

Of the benchmarks json runs 17.7% fewer machine instructions, and no other moved by more than 0.8%. `scarlet dis --instrs` shows `ByteAt` and which appends take their first binary, and `scarlet run --counters` counts fewer cells and fewer drops. `--audit` finds a binary with bits behind its last one in its last word.
