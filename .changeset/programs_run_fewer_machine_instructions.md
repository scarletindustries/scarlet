---
default: patch
---

Programs run fewer machine instructions, mostly because the VM no longer checks that each instruction it comes to is inside the program. A program of 65,536 VM instructions or more is still checked, and gains less or runs up to 2% more. Over the benchmarks that is 6.6% fewer: list runs 12% fewer, fib and tak 10%, and no benchmark runs more. Starting a program takes 1 MiB more memory and 0.7 million more machine instructions.
