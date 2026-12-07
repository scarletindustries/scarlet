---
default: patch
---

Calling a function value is cheaper. A loop that does little else runs 14% to 33% fewer machine instructions when the function takes up to two arguments, and 12% to 17% fewer up to six. A call by name of four to six arguments is cheaper too. `scarlet dis --instrs` and `scarlet run --counters` show the new instructions as `CallValueFew`, `TailCallValueFew` and `Call4`.
