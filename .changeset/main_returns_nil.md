---
default: major
---

`main` must return `Nil`. What it returned was thrown away, so an `Err` that came out of it was lost and the program looked as if it had worked. Handle it in `main`, and call `os::exit(1)` if the program should fail.
