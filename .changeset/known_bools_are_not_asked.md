---
default: patch
---

A Bool that the branches of an `if` or a `match` give as `True` or `False`, as in `(x, hit) = if x > 500 { (500, True) } else { (x, False) }`, is not asked again where the program goes on by it. Nothing a program prints changes. bounce runs 10% fewer machine instructions.
