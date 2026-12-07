---
default: patch
---

A function that holds more than 200 values and reads a field of the same field of a record twice, like `r.a.x + r.a.x`, no longer stops with an internal error.
