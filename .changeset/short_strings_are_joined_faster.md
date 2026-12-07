---
default: patch
---

Putting a short string behind another runs fewer machine instructions, and nothing a program prints changes: a loop that builds words a letter at a time runs about 20% fewer. Putting a string of more than eight bytes behind another can cost up to 4% more. `scarlet dis --instrs` and `scarlet run --counters` show such a join as `Append`.
