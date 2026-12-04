---
default: patch
---

Most arithmetic, comparisons, calls and returns run fewer machine instructions, and nothing a program prints changes. Over the benchmarks that is 4.1% fewer: mandelbrot runs 15% fewer, fib 12%, tak 10%, and no benchmark runs more. Multiplying two Ints costs 3 machine instructions more, so a program that does little else runs up to 3.5% more. In `scarlet dis --instrs` and `scarlet run --counters`, a `Ret` that gives something up is now a `RetDrop`.
