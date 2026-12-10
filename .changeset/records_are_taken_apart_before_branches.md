---
default: patch
---

Where a `match` or an `if` asks about a field of a record, and every branch then updates the record or is done with it, the record is taken apart before the branch. A field that a branch takes apart or cuts is then held by nothing else. A loop that takes the first element off an array in a record, as `match s.queue { [x, ..rest] -> go(S(..s, queue: rest)) .. }` does, no longer copies the array in each turn and runs up to 2.8 times fewer machine instructions. towers runs 8% fewer. Nothing a program prints changes.
