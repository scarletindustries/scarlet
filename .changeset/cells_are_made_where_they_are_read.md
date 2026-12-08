---
default: patch
---

A constructor or a tuple that only one branch uses, such as the error in `result::replace_err(r, Wrong(at))`, is now made only when that branch runs, and nothing a program prints changes. Parsing the JSON benchmark runs 3% fewer machine instructions.
