---
default: patch
---

Putting an Int behind a binary, as in `<<acc:binary, n:8>>`, takes half the machine instructions when nothing else holds `acc`, because no binary is made of the Int first, and nothing a program prints changes.
