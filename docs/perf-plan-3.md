# The third speed plan

The steps go on from `docs/perf-plan-2.md`, which ends at 38. All gains are machine instructions unless they say cycles.

## Is it saturated?

**No, but nearly.** The loop, the loader, memory and arrays are saturated: nobody found anything there that passes the stop rule. The compiler has one more round in it, and the built-ins one step. Six ideas pass as rough prototypes. Built as one binary they run 0.973 of the machine instructions, so nothing is counted twice, and the score goes from 0.543 to about **0.528**. Two more pass by hand only, and could bring it to 0.52 or 0.525. After that we stop.

We checked the pricing with a few short runs:
- **The two rows that looked worse in cycles are not.** Run in turns, map_churn and string_keys take the same cycles in both binaries. The 16% and 12% were noise, so the six together are about 0.97 in cycles too.
- **One idea was left out.** Step 39 gets only part of its hand version. On top of steps 39 to 44, the hand versions still take 6.9% off nbody and 9.5% off towers (0.7% of the geomean). That is step 45.
- **The refutations hold.** The map prototype left out one thing, looking a node up once, which is at most 4% (from the trace). Lent elements stay under 5%. The `Take` that leaves a hole is not needed.

## Build now, in this order

None needs the owner or a new VM instruction. "Built" is a prototype on the whole board. Cycles are in brackets. For every step: it also did not pay if a row loses 1%, or if cycles rise on a row whose instructions changed.

| step | what to build | evidence and gain | risk | it did not pay if |
|---|---|---|---|---|
| 39. Take a record apart | In `rc.rs`, where an update is the last use of a quiet record of 2 to 8 fields and no call is in front, open it and make it again. A price decides. | Built: geomean 0.85%, nbody 11.2% (6), towers 7.1% (13) | Medium. A wider gate made towers 16% worse. The prototype's table of field types must be done properly. | nbody gains under 6% or towers under 4% |
| 40. Make a cell in each way that reads it | `sink.rs` copies a constructor into up to 4 ways, then simplifies again. | Built: 0.57%, permute 12.6% (6) | Low. Bound the compile time, as it clones each function. | permute gains under 6% |
| 41. Open tuples | Let `Open` name a tuple in `rc.rs`, both checkers and the loader. | Built: 0.29%, json 6.5% (6) | Low | json gains under 5% |
| 42. Constant Bools into joins | `told.rs` copies a join for a Bool that a way gives as a constant. By hand it is 10%, and bigger limits do not get the rest, so find out why first. | Built: 0.25%, bounce 5.4% (9) | Low. Step 21's three rules on handles and reads hold here too. | bounce gains under 5% |
| 43. Cheap built-ins | One small function for each of nine built-ins, and short searches by words. Dispatch once, so bounce does not pay 0.35%. | Built: 0.28%, strings 5.6% (8), json 1.3% | Low | strings gains under 5% |
| 44. Copy what a forward jump goes to | A pass in front of `turn.rs`. Leave out drops of constants, and don't loosen the checker. Try `Const` then `IntAdd` as `IntAddK` in the copy (binary_trees 3.6% more, a count times a price). | Built: 0.52%, binary_trees 3.3% (7), cfold 3.2%, deriv 1.9%, tak 1.7% | Medium. 9 of 42 test programs did not load with the prototype. | the geomean gains under 0.5% once all programs load |
| 45. Step 39 over branches | Open the record in front of a branch when every way on updates or drops it (towers). Then over a call of a loop that calls nothing (nbody), only if no recursion's frame gets wider. | By hand, on top of 39 to 44: towers 9.5% (8), nbody 6.9% (1). 0.7% is the most. Count on half. | Medium. It is the gate that went wrong before. Prototype first. | towers gains under 5%. Leave out nbody's half if its cycles do not move. |
| 46. Record fields as arguments | Where a function takes its record apart and nothing more is held over a call, pass the fields. It must also fire on a call's result, or permute gets nothing. | By hand, on top of 39 to 44: permute 15.7%, 0.7% | Medium. Over 150 lines, mostly for one row. Prototype first. | permute gains under 8% |

## What happened

The gains of a step are its build against the one before it, less the empty program, from when it was built. Later the steps were made narrower where they had made something else dearer, and no row of the board changed for that by more than 0.4%.

**All six together** run 0.965 of the machine instructions of the binary from before step 39, and 0.957 of the cycles. So the score goes from 0.543 to about 0.524. No row lost. The rows that gained 1% or more are permute 13.1%, bounce 12.0%, nbody 11.2%, json 10.8%, strings 9.8%, towers 7.1%, binary_trees 5.1%, cfold 3.2%, deriv 3.1% and tak 1.7%. The 75 programs of the tests and the examples print what they did. They take 0.2% more on average, which is mostly compiling and loading them, and 0.8% at most.

**Steps 45 and 46** on top of those run 0.990 of the machine instructions, and the score goes from 0.523 to 0.518. The rows that moved are permute 14.2% and towers 8.5%. The 75 programs print what they did and take up to 3% more, which is compiling them.

### Step 39

Built, and kept: nbody 11.2% (cycles 7), towers 7.1% (cycles 13), 0.85% of the geomean. No other row moved.

- **The price was fitted again**, on loops over records of 2 to 8 fields with 1 to 3 set and 0 to 8 read, of numbers, strings and lists, held by one and by two. With the prototype's price a record of 8 fields with two set was up to 35% dearer. A field that is set to something the program goes on using was still up to 22% dearer, because only a constructor that takes all of its parts has a short instruction. Such a record is now updated as before. Of 2,500 such loops made at random none is dearer by more than half a percent now, and a record that is read four times and has three fields set is 15 to 37% cheaper.
- **What is replaced counts only when it is taken apart for good.** The prototype also counted a list that is read and put back, which was up to 21% dearer.
- **No table of types.** A local that is made here only goes from the `Open` to the `Ctor`, so nothing has to be known of its type.
- **Cells made go up**, as they must: an update in place makes none. The space is the old record's, so the peak is the same.
- **For step 45:** a record that is put together again out of reads, with no `Update` (as `update.rs` leaves one whose new values take long), still opens what it replaces before itself. Turning that round is the same gain.

### Step 40

Built, and kept: permute 12.7% (cycles 9), 0.58% of the geomean. No other row moved. permute makes a quarter fewer cells.

- **What pays is an update and nothing else.** The simplifier already knows the fields of a cell in front of a branch, so a way that only reads fields does not need a cell of its own. It joins a cell with its update only where that is all that reads the cell, and that is what copying it gives.
- **The frame rule is the step's own.** The simplifier joins a cell with an update over a call too, and then holds the cell's parts over that call. So a cell whose update stands behind a call is not copied.
- **Compile time.** Looking costs one walk over a function. Only a function that has such a cell is cloned and simplified again. Compiling takes up to 0.7% more with all six steps (`scarlet dis` of six programs).
- **For later:** `s = S(..)` in front of `if n % 2 == 0` is left as it is, because an Int operation may stop the run and nothing is moved past it.

### Step 41

Built, and kept: json 6.5% (cycles 6), 0.30% of the geomean. No other row moved.

- **An `Open` names what it takes apart**, a constructor or a tuple of so many (`Whole`). The Core checker asks the tuple's type for its length, and the VM compares the header as it does for a constructor.
- **Tuples have a rule of their own.** With the rule for records, a loop over an array of pairs that reads one of the two was 9% dearer, because the array goes on holding the pair. So more than half of a tuple has to be read. A loop that reads both is 3 to 8% cheaper, and reading two of three is 1 to 3% dearer there. A tuple that nothing else holds is 9 to 24% cheaper, with all that is around it in the loop.
- **A tuple of more than eight is left alone**: one that is held was 5% dearer.
- **So is a tuple in a record that is kept.** The VM reads that and its parts with no count (`FieldLent`), and opening it was up to 19% dearer.

### Step 42

Built, and kept: bounce 10.3% (cycles 12), 0.49% of the geomean. No other row moved.

- **Why the prototype got half:** it copied what is behind a join once for each way, as `told.rs` does for a case. bounce has three ways to each of two joins, and what is behind the first is the rest of the loop. So the limits only let the second through, and with bigger ones the copies of the second were too much. Two of the three ways give the same Bool. Now what is behind is there once for each Bool, which is one copy more and not two, and the hand version's 10% is all there.
- **The limit for it is 64 nodes** in the place of 48. bounce's loop has about 50.

### Step 43

Built, and kept: strings 10.1% (cycles 11), json 4.5% (cycles 4), bounce 1.3%, richards 0.6%, 0.75% of the geomean. No row lost.

- **The stack is most of it.** With a function for each, strings gained 4.7% and json 4.4% before anything else was done. json's part is probably mostly `binary::slice_bits`, which no longer makes a value that may be a big Int of each bound. That part was not measured alone.
- **The dispatcher only jumps**, so there is one jump by a table for all those that have a function. There are 23 of them and not nine: every cheap one that was left behind a second jump was 3% dearer, and now none is.
- **Searching by words** gave strings 4.2% more, and keeping up to eight pieces on the stack 1%. The first try of the search was 75% dearer for `aaaaaaab` in 64 times `a`, so it also asks for the needle's last byte. For one byte it stops at 32, where `memchr` is as good. A needle that overlaps itself was up to 35% dearer to split at, as eight spaces are in an indented line, until the search went on behind each place that it found.
- **`ArraySplit` was not touched.** Taking `[k, v]` apart is still about 260.

### Step 44

Built, and kept: binary_trees 5.2% (cycles 9), cfold 3.2% (cycles 2), deriv 3.1% (cycles 3), tak 1.7% (cycles 3), bounce and permute 0.5%, storage 0.4%, 0.66% of the geomean. No row lost.

- **Nothing that gives up a register is copied**, and the checker did not change. That is what the nine programs of the prototype fell over. Leaving out only the useless drops would need to know what each register holds on each way, and it gains nothing on the board: without any of those copies the gain is the same.
- **A constant goes into the sum**: 1.8% of binary_trees, and it is the part of `Const` then `IntAdd` that is safe. But the constant itself may be left out only where its register is written before anything names it. At first it was left out wherever nothing read it, and some ordinary programs did not load: another way had left a string in that register, for the return to give up. Making one constant of `Const` then `IntAddK` is not done. Where every way to a place made a constant of it, a drop behind would find nothing to drop.
- **Three instructions in front of the last** are as good as five, and one is worth 0.5% less of these rows.
- **A loop's constants are found first.** A constant in a copy is there twice, so the loop made it again in each turn (up to 8% dearer).
- **Nothing is copied up to an `ArraySet` and the like.** They go on when they find what they look for, so no jump is left out.

### Step 45

Built, and kept: towers 8.5% (cycles 10 to 15, as the build has it), 0.38% of the geomean. No other row moved.

- **What pays is `match t.top { Disk(_, next) -> T(..t, top: next), .. }`.** The read in front of the branch counted what the branch then took apart. Now the record is opened there, so a count, a drop and a read are gone.
- **No way is dearer, by the price.** Taking `push_disk` apart too, as the hand version did, is 1% fewer instructions of towers and more cycles, and the price leaves it alone. Of 1,460 small programs made at random 340 changed. All of them are cheaper but ten, which are loops that are over at once on a record that something else holds too. Those take up to half as much again. A way out of a loop may lose what a turn gains, so a loop that goes round once never loses.
- **Every field is taken out.** An `Open` of some fields was up to 45 instructions dearer than one of all and a `Drop`. Step 39 still opens some.
- **Arrays gain the most.** In `match s.queue { [x, ..rest] -> go(S(..s, queue: rest)), [] -> .. }` the record held the queue while it was cut, so each turn copied. That loop runs 2.8 times fewer instructions and makes half the cells. No row of the board does it.
- **nbody's half was left out.** By hand it is 6.9% fewer instructions and 0.7% fewer cycles.
- **For later:** a way that keeps the record whole, as `[] -> s` does, stops it. That way would have to make the record again, and where something else holds it that is one more.
- **About cycles:** two builds that ran the same VM instructions for towers, from compilers that differ in one line, were 20% apart. So compare programs on one binary, or several builds.

### Step 46

Built, and kept: permute 14.2% (cycles 10), 0.67% of the geomean. No other row moved.

- **A worker, and not a changed function.** Only a call that makes the record for it hands over the fields. Every other goes to the function. So what is put where, and what a trace says, is decided before any of this. A loop that updated its record in place makes one cell, at its end.
- **It had to fire on a join.** permute calls `swaps` with a record that one branch makes and another gets from a call. With only the calls that make the record themselves permute gained 7.9%. Every way to the join has to make the record or get it from the recursion: in `go(xs[i] or Node(..))` the record is held by the array too, and taking it apart made that loop up to 63% dearer.
- **No frame is wider, and that takes a rule.** The fields are behind the other parameters, and a call that may come back holds parameters and nothing else. So most recursions that go on behind their call get nothing, as `x * 2 + go(rest, ..)` does, which would run up to 46% fewer instructions and take 10 to 30% more memory. That is question 2 again.
- **A record that goes from call to call stays.** `walk(right, walk(left, S(..s, ..)))` updates its record in place. With a worker it made a cell for each left subtree, and took up to 28% more cycles.
- **The types of the fields matter.** With fields of a type that nothing is known of, nothing may be moved or merged, and permute lost 10%.
- **A loop over a record is what it is for**, and the board has only permute. Of 420 recursions made at random over records of two to four fields 64 changed, and those run 10 to 61% fewer machine instructions and take no more memory. Dearer are only loops that are hardly run: one that is over at once takes up to 12% more when its caller makes a record of four fields for it, and one that is handed a record, goes round once and gives it back up to 13%.
- **Only where the function takes the record apart.** With records that are also handed to other functions richards lost 0.7%, because an update in place is cheaper than taking a record apart and making it.
- **Compiling.** The cost is in line with the program: a chain of 3,200 loops that each get a worker takes 65% more to compile, about 0.4M machine instructions for each, and one that gets none takes 6% more. In a real program a worker takes 1M to 2M. A call from outside of the recursion is changed only in a function of no more than 80 nodes, because going over a long `main` again took up to 9M.
- **For later:** a worker takes every field, also one that its body never reads. Behind `split` such a field is handed over twice.
- **For question 2:** queens is refused by `is_light` in `handed.rs`, and by the rule that a record is not read behind a call. What it would hold is four registers for one.

## Questions for the owner

1. **May the compiler join `map` and `fold` into one loop when both functions only compute?** Closures gains 14%, or 31% with `filter` (by hand). *Yes, if you want only one of these: real programs write this. It does name stdlib functions in the compiler.*
2. **May a recursion hold a record's fields in its frame in place of the record?** Queens gains 20% (by hand). *Yes, after step 46, if stack and heap together do not grow.*
3. **May the compiler turn two reads and two writes into a swap?** Permute gains 30% (by hand). *No. It is one spelling, and `array::swap` is there.*
4. **May one instruction do two operations (steps 35, 36, 38)?** About 1.25%, estimated. *No. The rule is worth more.*
5. **May an Int be told by its sign bit (step 34)?** About 0.8%, estimated. *Not until the checker proves that an operand is an Int.*
6. **May Core IR have loops (step 37)?** About 0.85%, estimated. *No. Too much rests on jumps going forward.*
7. **Should results come back in registers (steps 24 and 25)?** It was json 6.5% at most, and step 41 likely takes some of that. *No.*

Yes to everything but question 7 would end at about 0.49. Yes to 1 and 2 only would end at about 0.51.

## Looked at and dropped

- **Map edits without `memmove`**: built twice, 1.1% at best and no fewer cycles.
- **Lent array elements and the global**: string_keys 4.5% at most, because literals are not counted.
- **A `Take` that leaves a hole**: steps 39 and 45 get most of it safely.
- **Dispatch at the end of each arm, 32-bit jump tables**: LLVM does not do the first, and the second saves nothing.
- **A constructor of constants made once**: binary_trees 4.4%, and it takes away what that row tests.
- **Under 5% of a row (mostly estimates)**: a path for string keys 4%, another hash 4% (changes the order of maps), deriv's late case 3.6%, rbtree's `Const(Red)` 3%, `ByteAt` 3%, spectral_norm's `i + 1` 2.4%, sieve's frees 2%, queens' `x + 0` 1%.

## Rows still slower than luajit-interp

| row | now | after steps 39 to 44 | why |
|---|---:|---:|---|
| sieve | 1.85 | 1.85 | A write to 5,000 elements walks a tree, where LuaJIT does a plain store. 10% is compiling. |
| permute | 1.19 | 1.04 | It spells its own swap as four checked array operations. Step 46 made it 0.89. |
| fannkuch | 1.10 | 1.10 | Array reads and writes are half of it, each with its checks, and the loops are calls (step 37). |
| queens | 1.09 | 1.09 | It keeps the old board, so each write copies an array. |
| nbody | 1.00 | 0.89 | It is level today, and step 39 puts it ahead. |

In cycles only sieve is slower, at 1.06.
