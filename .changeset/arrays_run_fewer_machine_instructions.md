---
default: patch
---

Reading, writing, pushing onto and taking apart an array runs fewer machine instructions, and nothing a program prints changes: of the benchmarks fannkuch runs 37% fewer, storage 29%, queens 25%, sieve 21%, bounce 16% and closures 14%. `[h, ..t]` of a short array that something else holds can cost up to 6% more. `array::swap` is one instruction, which `scarlet dis` and `scarlet run --counters` show as `ArraySwap`.
