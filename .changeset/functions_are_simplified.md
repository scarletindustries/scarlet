---
default: minor
---

The compiler takes out of each function what it need not do. A tuple that an `if` or a `match` makes and the next line takes apart is never made, a match on what a match around it has found is not asked again, `if a && b` makes no Bool, a field that is read twice is read once, a value that is made again of its own parts (`Err(e) -> Err(e)`) is the one it was, and a negative number and a binary literal are constants. bounce runs 31.7% fewer machine instructions, richards 5.7%, nbody 3.5%, queens 3.1%, json 2.5% and deriv 1.5%, and no other benchmark runs more VM instructions. Compiling most programs takes 1% to 3% more machine instructions, and one in which a rule is used on each line up to a quarter more.

A program may make fewer cells than it did, which `internal::cells_made` says, and never more. A handle is closed no later than it was. It may be closed earlier, where the last thing that read what held it is not read again: in `Held(..h, conn: redial(h.port), port: h.port + 1)` the old connection is closed before `redial` runs.

`scarlet dis --stats` says how often each rule was used in each function.
