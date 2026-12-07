---
default: patch
---

A loop runs one instruction fewer for each turn, and nothing a program prints changes: a loop that walks a list runs about 7% fewer machine instructions. `scarlet dis --instrs` shows a loop's test at its end too, where there was a jump to its start, and may show it as `JumpIfTag`.
