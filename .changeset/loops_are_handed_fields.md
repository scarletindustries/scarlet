---
default: patch
---

A function that calls itself with a new record of two to four fields each time, as `fn go(s State, n Int) { .. go(State(..s, count: s.count + 1), n - 1) }` does, is handed the fields instead and makes no record for each turn. A loop like that runs up to 61% fewer machine instructions, and permute runs 14% fewer. One that ends at once or after one turn can run up to 13% more. Nothing a program prints changes. `scarlet dis` shows a second function with the same name, and says that it is handed the fields.
