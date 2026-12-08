# The second speed plan

This is the build order for the second round of work on the interpreter's speed on one core, written on 4 December 2026 against 71d69465. The first round is `docs/perf-plan.md`, and only its step 50 is left, which belongs to processes.

## Summary

**Where the score is.** It is 0.8123. That is the geometric mean, over 23 benchmarks, of CPU instructions retired against LuaJIT with its JIT off. The first round started at 6.17. Eight of the 23 rows still lose to LuaJIT: sieve, fannkuch, queens, closures, permute, nbody, richards and towers. string_build loses too, and is shown apart from the score.

**Where this round should end.** We expect about 0.65. If every estimate below held, steps 1 to 33 would reach 0.60. We count on three quarters of that, because most of the VM steps are counted from machine code and none is built. Step 49 of the first round built 3.6% where its design said 7.8%. The steps that wait for the owner (34 to 38) would take the expected end to about 0.63.

**When to stop.** The work is done when a full measuring round finds nothing worth 0.5% of the geometric mean or 5% of one row.

## How to read the steps

Each gain is a percentage of what the steps before it left, so they multiply. They come from one model of the board (`perf-scratch/round2/probes/plan/model3.py`, outside the repo), which takes each step's CPU instructions off in this order. It uses the figures as they stood after two reviewers had attacked the list. Where we write "measured by hand", someone rewrote the benchmark's source the way the compiler would, and checked that it prints the same. "The toy" is a small interpreter that was compiled alone, and has the same dispatch as the real loop.

The rules from the first round hold:

- We use safe Rust and add no dependency.
- No program prints anything different, and no benchmark's source changes to make it faster.
- Each step is built alone, measured with `benches/run.py --baseline`, and reverted if it does not pay.
- Only instruction counts and the VM's counters are evidence.

A new arm in the interpreter loop can move rows it has nothing to do with by up to 0.75% either way. So judge a step by the whole board as well as by the rows it was for. A step has not paid when the geometric mean gains less than half of what is written here, unless one row gains 5% or more and no row loses 1%. The "did not pay" line of a step says what else to look at.

| steps | what they are | score if all hold |
|---|---|---:|
| 1 to 6 | the interpreter loop | 0.743 |
| 7 to 9 | recursion and repeated sums | 0.704 |
| 10 to 14 | arrays | 0.664 |
| 15 to 16 | calls of values | 0.648 |
| 17 to 21 | cells and fields | 0.628 |
| 22 to 27 | strings, loops, results, maps | 0.605 |
| 28 to 33 | small things | 0.599 |
| 34 to 38 | what waits for the owner | 0.580 |

## The order

### Step 1. Dispatch with no bounds check on the code

**Build.** In `steps` (`scarlet_vm/src/exec.rs`), hold the code as `&[Ins; 65536]` and fetch with `pc = pc.wrapping_add(1); let i = &ins[pc as u16 as usize]`. The addition has to come first and `pc` has to be a `usize`, because other forms give part of the saving back. `pc` then names the instruction that is running, so `code/emit.rs` writes every jump, entry and switch place less 1. `RetParts`, `NeedStack`, the aside pause, `At` and the traces change with it. The loader pads the code with a `Bad` that says the run went past the end. Make the array with `try_from` and an error path. A longer program runs the same loop, made generic over how it fetches.

**Evidence.** It was measured twice on the toy: 76.6 to 67.8, and 76.9 to 67.7, for a turn of 4 instructions. Dispatch goes from 9 machine instructions to 7.

**Expected gain.** 5.0%: mandelbrot 9, list 8, fib 8, binary_trees 7, tak 7, rbtree 7, deriv 6, cfold 6, nbody 6, towers 6. Every row gains.

**Risk.** A program takes 1 MiB more memory and about 0.7M more instructions to start. The second copy of the loop adds about 28 KB, and may change what is inlined into the first.

**It did not pay if** the disassembly still has a compare with the code's length, or tak gains less than 4%.

**What happened.** It is built, and gained more than was expected. The geomean of the 23 rows moved by a factor of 0.9342, where 0.95 was expected, and `benches/run.py` puts the score at 0.758, where the same run has 0.812 for the old binary. Dispatch is 7 machine instructions, with no compare with the code's length. Every row gains: list 11.8%, fib 10.6%, tak 10.1%, mandelbrot 9.5%, binary_trees 8.4%, rbtree 8.4%, deriv 8.2%, nbody 7.0%, bounce, towers, spectral_norm and cfold 6.8% to 6.9%, permute 6.3%, fannkuch 6.2%, queens 5.6%, between 4.4% and 4.9% for richards, sieve, storage, json and string_keys, then closures 3.4%, map_churn 2.4% and strings 1.5%. string_build, which is beside the score, gains 3.4%. VM instructions by kind, cells and heap words are the same on every row, and the listings of 102 programs are the same byte for byte. Cycles moved less than instructions did, from 0.57 to 0.56 of LuaJIT's, because the processor guesses a test that always goes one way.

Not all of it is the fetch. A build with the old fetch and the two changes to arms below is 0.9956 of the board. By its counts, `JumpIfFalse` is 0.2% to 0.3% of that.

How it was built, and where the design was wrong:

- **`pc` means what it did**, the place behind the running instruction. The design had the addition first, so that `pc` would name the running one, and every jump, link, trace and pause would change with it. Both orders were built, and both give the same 7 instructions and a board within 0.0001. So `code/emit.rs`, `RetParts`, the pauses and the traces are as they were.
- **The fetch alone made the board dearer**, by 2.4% with the addition last and by 3.0% with it first. Dispatch was 10 machine instructions, because what the loop carries from one instruction to the next was in two machine registers, with a move between them. The machine code before registers are given out (`-print-after=register-coalescer`) showed two causes. `ArrayGet`, `ArraySet`, `ArraySlice` and `MapGet` read where a miss goes to before they knew that they missed. And `JumpIfFalse` kept one byte of the value that it would name in an error, which the compiler then carried round the whole loop. Now the first four read the place only when they jump, and the error is worded out of line. That also takes `JumpIfFalse` from 24 or 27 to 17, which is most of what step 4 was for.
- **The loader fills a program of fewer than 65,536 instructions up to that many with stops** (`Code::fill`), and puts one behind a longer program. `steps` gives the first copy of the loop only an array of 65,536 instructions whose last is a stop, and every other program runs in the second (`exec/fetch.rs`). Without the test of the last one, a run past the end of a program of exactly that length would go on at the first instruction and end as if it had finished. A run past the end stops as it did and names the same function.
- **The order of the loop's parameters matters.** With the code first, the start of the stack was no longer in a machine register, calls and returns were 1 to 3 dearer, and the board was 0.9417. With it last it is 0.9342.

What it costs. Starting any program is 0.7 million machine instructions dearer, which is 1.4% to 1.9% of the empty program, and takes 1 MiB more. Nearly all of that is the system handing over 64 pages. The 67 programs of the tests and the examples that run to their end are 0.9986 of what they were together: those that work gain up to 10.7%, and those that only print something lose up to 1.9%. A smaller array for a small program would need one more machine instruction in dispatch, which is worth 2.65% of the board, so there is none. The binary is 29 KB bigger. A program of 65,536 instructions or more runs in the second copy of the loop, which gains less and is dearer for some. With 90 large functions in front of each benchmark, and the cost of compiling them taken off, the geomean was 0.990 and 0.995 in two measurements. Those that take many cells apart lose: binary_trees 1.9%, cfold 1.7% and rbtree 0.7%. `Open2` and `RetParts` are 3 machine instructions dearer there, `Call` 5 and `Call1` 1.

Carried on:

- To step 4: `JumpIfFalse` is 17, and only `Not` (28 or 31) is left. 0.2% to 0.3% of the 0.4% is taken.
- To step 5: a `Ret` that gives nothing up is 23 already, before the split. Judge the step by what it takes off that.
- To step 6: the link still holds the place behind the call, which the loader knows as well.
- To every step that touches the loop: look at the machine code of dispatch first. If a `mov` is in it, or stands in front of the jumps back to it, some arm carries a value in another register than the others do. Taking two such values out was worth 8.6% of the board here.

### Step 2. Hold a small Int as an offset

**Build.** In `value.rs`, make a small Int's word `0xFFFC << 48` plus the number, where it is two's complement under the tag now. Then `IntAddK` is one addition and one test of the answer. `IntAdd` needs the carry as well, and `IntSubK` the borrow. `IntSub`, the multiplications, the divisions and the comparisons keep today's test of both operands. `JumpUnlessIntEqK` compares the whole words first.

**Evidence.** Measured on the toy with step 1's dispatch: `IntAdd` 23 to 20, `IntAddK` 20 to 17, `IntSubK` 21 to 17, and `IntMul` 26 to 27.8. We checked by arithmetic that the tests refuse every word that is no small Int, with two million random pairs for `IntAdd`. They found one hole in the first proposal: the Float 0.0 less 1 passed as an Int. The borrow test closes it, and measures the same.

**Expected gain.** 1.4%: fib 5.5, tak 4, spectral_norm 3.5, sieve 2.4, binary_trees 2.

**Risk.** It changes the table that every tag comes from, so it goes early. We did not measure an array index. It should cost no more, because subtracting the offset and comparing with the length also refuses everything that is not an index.

**It did not pay if** the rows that multiply (string_build, closures) lose more than fib and tak gain.

**What happened.** It is built, and the geomean moved by a factor of 0.982, where 0.986 was expected: fib gains 6.5%, spectral_norm 5.0%, tak 4.6%, sieve 2.7%, binary_trees 2.5%, fannkuch, permute and storage 2.1% each, and no row loses. `IntAdd` is 20 machine instructions (it was 23 before steps 2 to 6), `IntSub` 22 (23), `IntAddK` and `IntSubK` 17 (21 and 22), `IntRSubK` 20 (21) and `IntMul` 29 (26). closures and string_build, which multiply, gain 0.2% and 0.9%. A program that does little but multiply two Ints pays: a loop of `a * b * c * d * a * b` is 3.5% dearer.

- **An `IntAddK` with a number below 0 has the hole that the plan closed for `IntSubK`**: the Float 0.0 and -1 make the highest word there is. So the two hold a number that is never below 0 (`Amount`), and the loader makes `x + -3` a subtraction. The lowest small Int has no small Int as far above 0, so a program that adds or takes away exactly -1125899906842624 runs one `Const` more. No program of the tests, the examples or the benchmarks does any of this.
- **An index is tested once.** How far a word is above the word of 0 is past the end of every array and table for all that is no index, so `ArrayGet` is 2 less and the test that it is a small Int comes only where it misses. Written as another result of the read, the test cost fannkuch 3%. As a second condition of the arm that misses it costs nothing.
- `JumpUnlessIntEqK` compares the words first and is 12 where it goes on (15). `JumpUnlessInt` holds the word that the number would have, and is 1 less.
- The tests go over every edge and two million random pairs of words of every kind, for each of the five operators that test their answer. Nothing outside `value.rs` does arithmetic on the word of a small Int. `array/flat.rs` and the table of a switch ask how far it is above the word of 0 (`Value::past_zero`), and `map.rs` counts its size up and down with `Value::moved`. A map's hash is of the number, so no map changes its order.

### Step 3. Make the Float arms cheaper

**Build.** In `exec.rs`, let `float_slow` read the registers again, so that the fast path never moves the operands through integer registers. Test the answer with `z - z == 0.0`, which is true exactly when `z` is finite.

**Evidence.** Measured on the toy with step 1's dispatch: a turn with 4 Float operations goes from 133.5 to 115.6. Each change alone gives about half.

**Expected gain.** 0.9%: mandelbrot 12, nbody 6, spectral_norm 2.5.

**Risk.** Very small. No instruction is new.

**It did not pay if** mandelbrot gains less than 5%.

**What happened.** It is built, and the geomean of the 23 rows moved by a factor of 0.988, where 0.991 was expected: mandelbrot gains 13.7%, nbody 7.2% and spectral_norm 3.0%. binary_trees and cfold gain 1.0%, which is where the compiler put other arms. A Float operation is 18 machine instructions where it was 22, one with a constant 17 where it was 21, and a comparison with its jump 1 or 2 less. Cycles gain more than instructions do, because a word no longer goes from one kind of register to the other and back: all five steps of this group together take mandelbrot from 3,086M to 1,986M.

- A constant was still loaded into an integer register, because it was held as a value. It is held as an `f64` now, which is 1 of the 4 that an operation with a constant gains.
- The comparisons and `FloatNeg` read their operands again out of line too, and a `match` on a Float compares with no look at what kind of word it has.

### Step 4. Compare words in `JumpIfFalse` and `Not`

**Build.** Both arms call `view()`, which tells every kind of value apart. Compare the word with `False` and `True`, and send anything else to a cold function that words the error.

**Evidence.** The arms cost 24 and 27 today (measured), and `JumpUnlessTag`, which does the same kind of work, costs 15 and 18. The form that keeps the typed stop saves about 10, which is an estimate.

**Expected gain.** 0.4%: bounce 2.7, queens 2.4, richards 1.8. Step 1 has since built the `JumpIfFalse` half and taken 0.2% to 0.3% of that: bounce 1.3 to 2.1, queens 1.2 to 1.8, richards 0.9 to 1.4. `Not` is left.

**Risk.** Very small.

**It did not pay if** `Not` is not at least 5 machine instructions cheaper. The gains of bounce and queens are mostly in step 1.

**What happened.** It is built, as the last of the five. `Not` is 18 machine instructions where it was 28 or 31, and `JumpIfFalse` is 14 when it goes on and 16 when it jumps, where it was 17. The geomean moved by a factor of 0.9994, which is in the size of what was left: queens gains 0.5%, bounce 0.4%, richards 0.3% and list 0.2%, and no row loses. No benchmark runs a `Not` often.

Built straight after step 3, the same change made list 1.5% to 1.8% dearer, because the end of the arm of `Not` took a place from the end of `FieldLent`. After steps 5, 6 and 2 it moved no other arm. `JumpIfFalse` was also built with a comparison of each of the two words (13 and 19) and through an `Option<bool>` (19 or 20), which were worse.

**Steps 2 to 6 together.** They were built in the order 3, 5, 6, 2 and 4, as step 4 moved other arms when it came earlier, and each is measured against the one before it. Together they take the score of `benches/run.py` from 0.758 to 0.727, a factor of 0.959 where the plan counted on about 0.963. Every row gains: mandelbrot 15.5%, fib 11.8%, tak 9.9%, spectral_norm 7.5%, nbody 7.3%, binary_trees 5.6%, cfold 4.7%, deriv 3.6%, then 1% to 3% for the others but richards (0.6%), closures and strings (0.2% each). string_build, which is beside the score, gains 1.4%. VM instructions, cells and heap words are the same on every row, and the listings of the 102 programs of the tests, the examples and the benchmarks too, but that a return is one of two kinds. The 67 of those programs that run to their end are 0.993 of what they were together, and none is more than 0.4% dearer. A program of 65,536 VM instructions or more, which runs in the second copy of the loop, gains as well: with 90 large functions in front of each benchmark the geomean is 0.96 to 0.97. Starting a program costs what it did.

Carried on:

- To every step that touches the loop: arms that end alike share their end, and all but one pay a jump for it. With LLVM's merging of ends off (`-enable-tail-merge=0`, tried once in the middle of this work) six rows were 0.9% cheaper together, where the toy showed nothing. It is a flag for the whole binary, so it was not used.
- The start of the stack is still loaded from memory at each call and return, which is one machine instruction each.
- To step 16: a `Call` has 8 bytes of arguments beside its `to`, so it has room for a `Back` only if they take one less.
- To step 18: `Open3` is 56 to 61 machine instructions where it was 53 to 58, and `Open4` and `Open5` are 1 dearer on their shortest ways. It came with step 6, since when the arm moves three of the loop's values to other registers before it starts. No benchmark is dearer for it, but a loop that does little but take cells of three fields apart is (2.3%).
- `IntMul` ends with a jump to a store that other arms share, which is 1 of the 3 it lost. A step that moves arms should look whether it has its own again.
- To step 34: what is left for the sign bit is `IntSub`, the multiplications, the divisions and the comparisons.

### Step 5. A plain `Ret` for returns that give nothing up

**Build.** Split `Ret { src, gone }` into `Ret { src }` and `RetDrop { src, gone }`. `code/emit.rs` picks the plain one when the set is empty, which is 91% of returns.

**Evidence.** Counted in the machine code: 2 instructions read and test the set, and 2 load the jump table's address again. Only the first 2 are sure to go.

**Expected gain.** 0.5%: fib 2.4, tak 1.9, binary_trees 1.5.

**Risk.** Step 43 found that an arm's placement can make every return 4 dearer. Read the machine code.

**It did not pay if** `Ret` costs more than 23 after step 1.

**What happened.** It is built, and the geomean moved by a factor of 0.996, where 0.995 was expected: tak gains 2.5% and fib 1.5%. closures and binary_trees lost 0.3%, and step 6 gave it back. A plain `Ret` was 21 machine instructions after this step, where a `Ret` that gave nothing up was 23. In the final build, where `Ret` is 20, the split is worth 0.6%.

The compiler's return names no registers to give up, so `code/translate.rs` makes a plain `Ret`, and `code/moves.rs`, which finds what a return gives up, makes it a `RetDrop` when there is something. `code/emit.rs` has no part in it.

### Step 6. The loader makes a call's link word

**Build.** Put the finished `Link` in `Call0` to `Call3` and their `Share` forms, in place of `own` and `dst`. How each argument passes goes in the link's free top bits. `emit.rs` fills it in, and `Ins::operands` and `code/verify.rs` read it through an accessor.

**Evidence.** Measured on the toy: a call with its return is about 3 cheaper, in two separate measurements.

**Expected gain.** 0.5%: fib 2.7, binary_trees 1.7, cfold 1.5.

**Risk.** The checker reads what an argument is from field types, and must still be able to.

**It did not pay if** fib gains less than 1%.

**What happened.** It is built in another form, and the geomean moved by a factor of 0.992, where 0.995 was expected: fib gains 4.2%, tak 3.1%, binary_trees 2.5%, cfold 2.3%, deriv 2.1%. `Call0` is 19 where it was 22, `Call1` 23 (25), `Call2` 24 (28), `Call3` 28 (30), and those that share an argument 3 or 4 less. `Ret` is 20 (21).

- **The instruction holds half of the link and not all of it.** A whole link takes 8 bytes of the 16, and then `Call2` and `Call3` have no room to say how each argument is passed but in the link's free bits, so that one field of an instruction would say what another is. The instruction holds the half that says which register the result goes to and how big the frame is (`Back`), in 4 bytes. The call adds the place that it returns to, which is one machine instruction. So the fields' types still say what an instruction does with each register, and nothing that reads them changed.
- **The place is in the top half of the link now,** and the size of the frame at the top of the lower half. So a return takes its caller's start from the link in one instruction. A link has to look like a Float, so the loader takes no program of more than 2,146,435,072 instructions, which would be 32 GiB of them.
- `Call`, of four to six arguments, has no room for a `Back`, and puts it together as it did.

### Step 7. Work out an Int sum once

**Build.** `Known::key` in `scarlet_lower/src/simplify/known.rs` lists what is not done twice, and leaves Int arithmetic out. Add `IntAdd`, `IntSub`, `IntMul`, `IntDiv`, `IntRem` and `IntNeg`.

**Evidence.** Measured by hand: spectral_norm 5.1%, binary_trees 1.9%, towers 1.05%, permute 0.85%.

**Expected gain.** 0.4%: spectral_norm 5, binary_trees 2, towers 1, permute 1.

**Risk.** A value lives longer. A big Int is a cell, so do not hold one over a recursive call. It comes before step 8, which would otherwise be credited with part of this.

**It did not pay if** a deep recursion's stack gets bigger on any row.

**What happened.** It is built for sums that have nothing between them but what reads and computes, and the geomean moved by a factor of 0.9976, where 0.996 was expected: spectral_norm gains 4.8%, json, sieve and deriv 0.2%, and no row loses. No function of the 144 programs in the repository has a wider frame, and they load as 18 VM instructions fewer.

A sum that is kept over a call was built first, as the plan has it, and is 0.9963: binary_trees gains 2.1%, towers 0.8% and permute 0.2% more. But what is kept is a cell when it is a big Int, and then each frame of a recursion holds one. `x + 1` in front of a call and behind it, where `x` is one big Int that all the frames share, would hold as many cells as there are frames, where they held one. Nothing in the simplifier says that an Int is small, so a sum is not kept over a call, over anything that makes a cell, or into a branch. The last keeps frames as they were: in one lambda of `examples/life.sca` sums that went into branches made the frame 2 registers wider.

The stretch of the spine that a sum is in is part of its key (`Key::Int` in `simplify/known.rs`), so there is nothing to forget and nothing to undo. A sum of the same two values the other way round is another sum.

### Step 8. Split a recursive function into its test and the rest, and inline the test

**Build.** Add a pass in `scarlet_lower`, after a function is first simplified and before `rc` and `borrow`. Where a function that calls itself starts with tests and has a small way out that does not recurse, move each arm that recurses into a new function, the rest. What is left is a small wrapper. `callgraph.rs` marks the rest as the loop breaker, so the wrapper is no longer in a cycle, and `inline.rs` copies it at every call. Build that first. As a second commit, choose loop breakers for functions that call each other (storage, permute), and for a test that is itself a call (list).

**Evidence.** Measured by hand, twice: fib 3,307M to 2,652M, tak 10,319M to 7,051M, binary_trees 5,020M to 4,417M. cfold, deriv and towers gain too. The gain is taken at 80%, because steps 1 to 6 make calls cheaper. The second commit is taken at 40%, because its hand rewrites do more than the first commit's rule would.

**Expected gain.** 3.1% for the first commit: tak 29, fib 19, binary_trees 10, deriv 3, towers 2, cfold 1.5. 0.4% for the second: storage 4, permute 2, list 2.

**Risk.** Code size, compile time, and how much stack one level of a recursion takes. Keep step 37's `MORE` and `FEW` limits. An arm that asks the same `Switch` again costs 15 to 23, so move each heavy arm out by itself.

**It did not pay if** tak gains less than 15%, or peak memory rises on a deep recursion.

**What happened, the first commit.** It is built, and the geomean moved by a factor of 0.961 on top of step 7, where 0.969 was expected: tak gains 32%, fib 25%, binary_trees 12%, cfold 3.6%, towers 2.6%, deriv 2.2%, queens 1.6% and rbtree 0.3%. No row loses more than the 0.1% that compiling it costs more. Written by hand on the same tree, fib gained 20%, tak 32%, binary_trees 12%, deriv and towers 2.4% and cfold 0.5%. `scarlet_lower/src/split.rs` takes a function apart and `docs/core-ir-spec.md`, "Splits", says what goes where.

Over the programs of the tests and the examples, 58 of which run to their end and print the same, it and step 7 are 0.983 together and 0.999 in the geomean: bench_heavy gains 15%, and a program that does little but start pays up to 1.8% for compiling. A file of 1,500 functions like `fib` takes 1.64 times the machine instructions to compile and is 1.27 times the code, 400 that switch on seven constructors 1.62 and 1.37 times. cfold compiles 16% dearer, deriv 6%, and the others of the board 0% to 2%.

Where it went another way:

- **The head is put in the function's own rests and nowhere else.** Put at every call it was no faster, and deriv, whose caller lends the tree that it walks, was 3% dearer, because a caller that holds a value reads its parts with references of their own. A caller outside runs one `Enter` more.
- **A call keeps only what is needed behind it.** A head puts its short way in the frame of the rest, and that frame had to be a register wider for it. The size of a frame was the most that its function ever uses. Now each call says how much of the frame it keeps (`scarlet_vm/src/code/kept.rs`), and 92% of the calls in the repository keep less than all of it. A recursion that held 45 MB at a million levels holds 21 to 45, and none that was tried holds more, but for the sixteenth by which the stack grows.
- **An arm that only jumps is where a comparison of Ints jumps to.** The short way of `fib` was a jump over a jump. That is 5% of fib.
- **A trace is as it was, and so is `internal::stack_depth`.** What the head makes in the frame of a rest is noted with the function whose frame it would have been (`LoweredFn::within`).
- **Where more than two arms of a switch call the function, one rest has them all** and asks again. One rest for each is 2.3% better for deriv, and 5 times the compile time for a function of seven constructors.
- **A function that gives a tuple is not split.** It may have a worker, and what a head gives is no tuple that it builds, so the worker would be lost and a cell made for each call.
- **A function that takes and calls a lambda is not split, and neither are its clones.** Nothing on the board asked for it.
- **A function that holds a value whose end can be seen is not split**, and is put in no other of its ring. Two reviews found programs that printed something else: an argument that nothing reads ends before the next one is worked out when the body is there and not called, so a listener was closed and its port was free again. No row moved for leaving these out.

**What happened, the second commit.** It is built, and the geomean moved by a factor of 0.989 more, where 0.996 was expected: storage gains 14%, list 5.2% and permute 4.4%, and no other row moves. Written by hand they gained 13%, 5.2% and 4.8%.

- **A test may be a call**, when it does not call the function that is split. That is list. A short way may have 12 nodes where it had 8, for permute.
- **Functions that call each other are put in each other** (`Ring` in `callgraph.rs`). Those that call themselves stay calls, and so does one of each cycle that is left. Storage's `build` is in its `children`, and the record that the one gives and the other takes apart is never made. Permute's head is in its `swaps`. Two functions that call each other at each level take half the stack.
- **Only where the caller goes on.** A call that is last is a jump, and the frame is that of what it calls, as a trace says.
- **Not where one of them is a value in another**, because nothing follows what is done with that.

A file of nothing but 400 rings of three functions takes twice the machine instructions to compile and is 1.9 times the code.

### Step 9. Inline a small recursive function into itself once

**Build.** With step 8's loop breaker, let a rest of up to about 60 nodes be copied into itself one level. The level is part of the inliner's key, so it ends. Try several size limits.

**Evidence.** Measured by hand on top of step 8: fib 15.2%, tak 13.3%, binary_trees 9.7%. 3.1 of binary_trees' 9.7 is a sum worked out once, which is step 7.

**Expected gain.** 1.4%: fib 13, tak 11, binary_trees 6.

**Risk.** Frames are wider, though there are half as many.

**It did not pay if** compile time rises by more than the rows gain, or the peak stack grows.

**What happened.** It is built, and the geomean moved by a factor of 0.975 more, where 0.986 was expected: fib gains 17%, tak 14%, binary_trees 13%, cfold 9%, and list and towers 1%. No row loses. The three steps together are 0.925 (`benches/run.py`): tak runs 41% fewer machine instructions than before step 7, fib 37%, binary_trees 24%, storage 14%, cfold 12%, list 6%, permute and spectral_norm 5%, towers 3%, and deriv and queens 2%. These count compiling the program.

- **What counts is how much the rest grows by**: its nodes for each call that it makes of itself, up to 120. A limit on its size alone made deriv 5% dearer and permute 1%. With 90 list and cfold gain less, and with 60 tak gains nothing.
- **Compiling costs more where there is a recursion to put in itself.** Machine instructions of `scarlet dis --instrs`, against before step 7: cfold 1.44 times (1.16 at step 8), deriv 1.06, `examples/interpreter.sca` 1.03, the other rows of the board and the examples that were looked at no more than 1.01. A file of nothing but 1,500 functions like `fib` is 2.8 times (1.64 at step 8) with 2.4 times the code, and 400 rings of three functions 3 times. Each function costs no more than that however many there are. Of 58 programs of the tests and the examples that run to their end the geomean is 0.997 and the total is 0.973. The worst is `joins.sca`, at 1.033, which does little but start.
- **The stack takes no more at any level.** At a million levels nine of ten recursions that were tried hold as much as before or less, down to a third. The tenth is one that is not split, and it holds 3% more at that length and 1% less at others, because the stack grows by a sixteenth at a time.
- **An Int that ends where no instruction can say so gets a `Drop`.** It used to stay in its register until something else was written there. Two levels in one frame, and a sum that is worked out once and passed twice, each left a big Int in every frame of a deep recursion that had held none. So the loader does not do that any more, for any function, and `Ints` and `CloneOf::deep` are gone. No row moved by more than 0.1% for it, but for permute, which gains 0.4%. The programs of the tests and the examples run as many machine instructions as before it (1.0002), and small generated programs that do little but work out Ints run about 1.5% more VM instructions.

**What the steps behind this one should know.** A recursion that is worth anything is now in functions of its own (`Origin::Rest`), and a call in one keeps fewer registers than its function has. `LoweredFn::within` has to be carried over by whatever makes new locals of old lines, or a trace loses a level. Compiling is what these steps cost, and `fz/ints107.py` in the scratch folder finds a frame that holds an Int for too long.

### Step 10. Write to an array in place through a function that makes no calls

**Build.** `array_set` gives its answer back through memory and saves 12 registers on every write. Add `set_near`, not inlined and with no calls in it, which gives back a small enum in a register (done, past the end, or far). It takes a small Int index, an array that nothing else holds, a value that needs no count, and an old element that needs no free. It walks a tree in the same function. Everything else is far, and runs today's code.

**Evidence.** A write costs 96 to 99 for a short array and 241 at 5,000 elements (measured). We expect 65 to 70 and about 140. It has not been compiled.

**Expected gain.** 1.7%: sieve 19, fannkuch 10, permute 8.

**Risk.** A write that turns out to be far pays 20 to 25 more until step 11.

**It did not pay if** the function still saves more than two registers, or sieve gains less than 8%.

**What happened.** It is built, and the geomean moved by a factor of 0.978, where 0.983 was expected: sieve gains 22%, fannkuch 12%, permute 9.8% and spectral_norm 2.1%. queens, which writes to arrays that something else holds, lost 1.5% until step 11. A turn of a loop that writes to a short array is 113 machine instructions where it was 149, to one of 700 elements 174 (272), and of 5,000 190 (294). 43 of each are the loop. `set_near` saves no registers.

- **An old element that has to be freed is not far.** `set_near` gives it back, and the loop frees it.
- **It puts the array in its register itself.** The loop would have to keep the array over the call to do that.
- **A value that stays in its register as well needs a reference first.** `set_lent` gives it one and then asks `set_near`. A turn with such a write is 165 machine instructions where it was 169, and 224 at 700 elements (288).

**What the steps behind this one should know.** A function saves no registers only if there is no call in it, also on ways that are never taken, but for one that is the last thing it does, which is a jump. So any other call is a function of its own, which the loop asks next. That one is handed the instruction (`&Ins`) and not its operands, because the loop would have to keep those over the first call. References to the operands do not help, because the Rust compiler makes values of them. An operand that only a debug build reads is not handed over in a release build, so the first use of one costs the loop three instructions.

### Step 11. One fast path for copying a short array

**Build.** In the flat array code, write a copy for 4, 8, 16 and 32 slots that takes a freed cell, copies the words as a local array so that no library copy is called, counts up elements that are cells in the same pass, and makes the edit. Call it from step 10's function, from the push that outgrows its cell, and from `[h, ..t]` on an array that is held elsewhere. Where nothing else holds the old array, its references move and its cell goes straight on the free list. A refused copy must give up nothing that it was not handed.

**Evidence.** A write that copies 8 elements is about 580 with its free, and a push that makes the array grow is 437 to 517 dearer than one that does not (measured). The new prices of about 170 and 150 are estimates, and the gain counts on only about half of the difference.

**Expected gain.** 1.4%: queens 15, storage 8, fannkuch 4, bounce 2.

**Risk.** 1 to 2 KB of code. Arrays whose elements are cells gain less.

**It did not pay if** queens gains less than 7%.

**What happened.** It is built, and the geomean moved by a factor of 0.976 more, where 0.986 was expected: queens gains 25%, storage 14%, fannkuch 6.1%, nbody 2.8%, bounce 1.0% and json 0.9%. A turn that writes to 8 elements that something else holds, and frees the copy, is 377 machine instructions where it was 709, and to 32 it is 529 (951). Where the elements are cells, 8 of them are 760 (901). Filling an array to 10 elements is 210 a push (267).

- **The copy is made in this way only in a freed cell of the same size**, and when the array fills more than half of its slots. Anything else runs the code that was there, after a few tests more.
- **`[h, ..t]` copies in this way only an array with no cells in it.** With cells the code that was there is as fast, and the copy made it 3% to 17% dearer.
- **`[h, ..t]` of a short array that something else holds is dearer where no copy is made in this way**, by 2% to 6%: 599 machine instructions a turn for 5 Ints (564), and 954 for 8 cells (924). So are a push on 17 cells, by 2% to 3%, and a write past the end of a tree, by 6%.
- **A tree that something else holds gains nothing.** A write to one is 1% to 2% dearer.

**What the steps behind this one should know.**

- **A copy has to put each element in the slot that it always had.** A freed array gives its elements up in the order of its slots, and a handle among them is closed then. A copy that began at the first slot closed handles in another order.
- **The Rust compiler makes a call of any loop that stores `Nil` a few times over**, and a call saves registers. `fill_nil` is written so that it does not. `flat_in_freed` and `flat_beside` still have that call, which is something for step 18.
- **Most of what is left of a copy is freeing it**, which is step 27's.

### Step 12. Swap two array elements in one operation

**Build.** Add `ProbeOp::ArraySwap` to `scarlet_ir`. The lowering puts it where `array::swap` reads both elements and writes both back. When `xs` has both indices it goes on with the new array. Otherwise it runs the old code. The VM's arm calls a function that makes no calls, for a short array that nothing else holds. Anything else does both writes after one copy.

**Evidence.** The four instructions of a swap are 297 (measured). We expect about 70 once steps 1 and 10 are in. fannkuch does 2.5M swaps. permute does 2M, but it writes its own swap with `or 0`. No one has shown a rule that sees through that, so it is not counted.

**Expected gain.** 1.1%: fannkuch 23.

**Risk.** A new probe in every pass over Core IR. The first plan rejected an array swap because nothing had measured a gain for it.

**It did not pay if** fannkuch gains less than 10%.

**What happened.** It is built in another form, and the geomean moved by a factor of 0.987 more, where 0.989 was expected: fannkuch gains 24%, and permute 0.9%. A turn that swaps is 130 machine instructions for a short array where it was 277 (and 345 before step 10), 225 at 700 elements (498), and 408 for 8 elements that something else holds (554). A swap with an index past the end is 114 (165 before step 10), and 176 at 700 elements (293). With one below 0 it is 117 (99).

- **`array::swap` is a built-in, and no rule looks for two reads and two writes.** The Scarlet function calls `array__swap`, which the lowering makes a probe, as it does `array__put`. Its miss gives the array back, which is what the function did. The function is still there, so a trace still names it.
- **A swap weighs eight nodes for the inliner** (`SWAP` in `callgraph.rs`), which is what its code weighed. When it weighed one, more functions were inlined, and handles that those held were closed earlier.
- **A swap that nothing reads does half of it**, when the array ends there. That is what was left of the old code, whose second write was dead: the element that the first write put out was given up before the array was, and a handle in it was closed first.

### Step 13. Push and `[h, ..t]` through functions that make no calls

**Build.** Give `array_push` and `array_uncons` the shape of step 10. As a second commit, make the edges of a tree cheaper: the next leaf becomes the head, and a full tail is hung on, without a scan.

**Evidence.** A push is 177 to 205 and an uncons 113 to 204 (measured). An emulator over the machine code splits them up. We expect about 58 and 60 for short arrays and about 110 and 100 in a tree. Not compiled.

**Expected gain.** 1.0%: bounce 10, closures 4, storage 4, nbody 2.

**Risk.** More special cases beside the general tree code. Judge the second commit by itself.

**It did not pay if** bounce gains less than 5%.

**What happened, the first commit.** It is built, and the geomean moved by a factor of 0.977 more, where 0.990 was expected for both: storage gains 17%, bounce 12%, closures 9.4%, nbody 5.2%, strings 2.4%, json 1.3% and richards 1.2%. Filling an array to 10 elements is 160 machine instructions a push where it was 209, and to 700 it is 159 (213). A step of `[h, ..t]` over 10 elements that something else holds is 131 (163), and over 700 166 (226). Neither function saves registers. A step whose first element nothing wants, `[_, ..t]`, is as short, because the function gives the element back and the loop frees it: 176 over 8 cells that something else holds (202 before step 10), and 136 over 700 Ints (226). A push of a value that stays in its register is 211 with a step of `[_, ..t]` (230).

**What happened, the second commit.** It is built, and the geomean moved by a factor of 0.996 more: closures gains 5.3%, bounce 3.2% and storage 0.5%, and no row loses more than 0.4%. A step over 5,000 elements is 137 machine instructions where it was 175, and a push 148 (164). A step over 3 elements that something else holds is 4% dearer, and over 10 2%.

- **The next leaf becomes the head in two steps, as it did.** The last element of the head leaves the array with no head, and the step after that takes the leaf. To do both at once copied more branches of a tree that something else held.
- **A leaf that something else has too becomes the head as it is**, where it was copied. That makes a cell less. A program that goes on to change such an array in more than one way may make a cell or two more. Fewer than one in 500 generated programs did, and all of them together made fewer.

### Step 14. Read a long array without looking at everything twice

**Build.** When the short-array test of `ArrayGet` fails, `array_get` tests the array and the index again. Give the long case a function that makes no calls and shares step 10's walk.

**Evidence.** `array_get` is 115 of the 167 that a read costs at 700 elements (emulated). 36 to 40 off each read is the low end of the estimate.

**Expected gain.** 0.6%: spectral_norm 9, sieve 5.

**Risk.** Low. Reads of ranges and misses cost a few more.

**It did not pay if** spectral_norm gains less than 4%.

**What happened.** It is built, and the geomean moved by a factor of 0.995 more, where 0.994 was expected: spectral_norm gains 7.5% and sieve 3.5%. A turn that reads one of 700 elements is 193 machine instructions where it was 222, and one of 5,000 209 (238). Nothing got dearer: a read past the end is 166 (179), and one of a range 205 (208).

**Steps 10 to 14 together.** `benches/run.py` puts the score at 0.614, where the same run has 0.671 for the binary before step 10: fannkuch runs 37% fewer machine instructions, storage 29%, queens 25%, sieve 21%, bounce 16%, closures 14%, spectral_norm 10%, permute 9%, nbody 7%, and json, richards and strings 2%. No row runs over 0.2% more. The geomean is 0.915. While these steps were built, others put new functions in `scarlet/array`, and a program that imports it now takes 12M machine instructions more to compile. The figures of each step are from before that. They come to 0.913, and what a review found after that took another 0.2% off. Every row makes as many cells and takes as much of the heap as before, and runs as many VM instructions, but for fannkuch, which runs 17% fewer. Of 58 programs of the tests and the examples the geomean is 0.981 against a build of the same source without these steps, and the worst runs 0.2% more. What is dearer is under steps 11 and 12. An index of 2^50 or more is dearer too, by 14% to 19%.

**What the steps behind this one should know.** What is left of the price of a read, a write or a push is mostly tests: of what kind of cell it is, its size, its bounds, and on a tree the same for each level. No function on the short ways saves a register any more, so there is nothing left to gain there. A freed short array (step 27) and a write to a tree that something else holds, which is 2,390 machine instructions at 700 elements, are the dearest things on arrays now.

### Step 15. Unroll a loop over an array that is written out in the caller

**Build.** First raise `DEPTH` in `specialise.rs` from 3 to 6, and run `perf-scratch/round2/probes/calls/u/closures1.sca`, which is the closures benchmark with its fold unrolled by hand. Go on only if it falls from about 5,300M to about 2,800M. Then teach the simplifier that an array of up to 8 listed elements is a known value, so that `[h, ..t]` of it takes the hit with a known rest. In `inline.rs`, copy a loop that is handed such an array, and copy it again for the shorter one.

**Evidence.** The reviewers disagreed on whether `DEPTH` is what stops this, so we ran the probes again. A chain of three composed lambdas is specialised (2,742M) and a chain of four is not (4,841M). The same four lambdas composed as a balanced tree, which is 3 deep, are specialised (2,794M). The two differ only in depth, so the other limits are not the cause at that size. A chain of five, which the fold makes, has not been tried.

**Expected gain.** 2.1%: closures 39. The other rows gain nothing.

**Risk.** Three rules have to work together for one row. Folds over short literal arrays are common in real programs. Watch compile time as `DEPTH` goes up.

**It did not pay if** the first test fails, or closures gains less than 20%.

**What happened.** It is built, and the geomean moved by a factor of 0.965, where 0.979 was expected: closures gains 56%. No other row moved by more than 0.1%, and they run the same VM instructions. The first test passed: with `DEPTH` at 6, `closures1.sca` went from 4,396M to 1,976M. `scarlet_lower/src/unroll.rs` says which loops are unrolled and `docs/core-ir-spec.md`, "Unrolled loops", says where.

Off the board it is worth more than on it. A fold, a search, a map or a reversal over three or four elements that are written out runs 26% to 67% fewer machine instructions, and one that composes three lambdas and calls what comes of it 90%. One over nine elements or more gains nothing. Neither does one that is handed a function which its caller was handed, because nobody can tell what that captured.

- **Most of the work is in when it may not be done.** The array is a known value and the loop is put there a turn at a time, as planned. But the fuzzers for listeners found five ways in which one closed at another time or in another order. So nobody may be able to tell when anything ends that the loop is given, and neither for lambdas that are more than three deep. A function that holds two such values is left as it was, because they end in the order of their registers. And nothing else is put in another place for it: a function that is copied where it is called, or that clones are made of, has nothing unrolled in it, and any other counts as large as without.
- **It ends.** Room for all the turns of a loop is found before the first is put there, at most 200 nodes a function, and as much in all as the program has, or 2,000. A function with such a loop is simplified twice. A file of nothing but small functions with a fold over eight elements, or with folds in folds three deep, takes up to 1.08 times the machine instructions to compile. One of nothing but large ones, where all the folds are unrolled, takes 1.2 to 1.4 times, and does not grow faster than the file.
- **What runs once is left alone.** Unrolling what `main` does made the examples up to 2.8% dearer, because compiling it cost more than it saved. Of 74 programs of the tests and the examples the geomean is 1.005, and it is the same for compiling alone, which is most of what they do. The worst, `string_builders.sca`, is 1.03: it calls each of its functions once.
- **A clone that cannot have six lambdas in it has three.** At first it had one then, and lambdas that are composed as a tree, or have branches in them, ran up to 35% more machine instructions than before this step. Now they run as many as before, and 1% to 20% fewer with step 16. A clone has no room for six where they come to over 300 nodes, or to over 16 values that are held at once. A fold that composes functions from `fn(x) x` makes a chain that is one deeper than there are functions, so it is five of them that run without a call. A chain of `fn(x) g(f(x))` that is deeper than six is in no clone, as one deeper than three was in none before.
- **A trace says what it said of the loop.** `LoweredFn::within` may name a clone that was never made, as `main.fold[fn]`. It does not say what it said of the lambdas: a chain of four to six used to be called as values and is now in the loop, as one of three was.
- **A recursion holds four elements and not eight.** Those that are left are in its frame where they were in an array. With that, a recursion of 300,000 levels through a fold of one to four elements holds 42% to 80% of the memory that it did, and one of more holds what it did.

### Step 16. Cheap calls of values and of four arguments

**Build.** `Window::receive` in `frame.rs` takes a slice of unknown length and compiles to a copy routine. Pass a fixed array of six values. Add `CallValue1`, `CallValue2`, a one-argument `TailCallValue`, and `Call4`. Keep a table of 8-byte records beside `code.funcs` for value calls to read.

**Evidence.** `CallValue` is about 152, `TailCallValue` 114 to 133, and a `Call` of 4 arguments 98, where `Call3` is 32 (measured). The savings are estimates.

**Expected gain.** 0.3%: closures 2, towers 2, storage 1, because step 15 takes nearly all the value calls out of closures. It is worth about 1%, and 15 on closures, if step 15 fails. Every program that calls a function it was handed gains, which the board does not show.

**Risk.** Four new arms in the loop.

**It did not pay if** the cheap arms' machine code gets longer, or a call of a value still costs more than 90.

**What happened.** It is built, and the geomean moved by a factor of 0.998 more, where 0.997 was expected: storage gains 1.1%, closures 0.9%, towers and mandelbrot 0.7%, permute 0.6% and fannkuch 0.5%. tak is 0.4% dearer, and no other row more than 0.3%. The cells and the heap are the same on every row.

Off the board a turn of a loop that does little but call a value, with what the value does in it, runs this many machine instructions:

| the call | before | now |
|---|---:|---:|
| a value of no, one or two arguments that captured nothing | 171, 180, 206 | 144, 121, 141 |
| the same with one capture | 257, 280, 305 | 222, 213, 231 |
| the same in tail position, behind a call by name | 325, 336, 355 | 294, 297, 309 |
| a value of three to six arguments | 246 to 310 | 215 to 260 |
| a function of four arguments by name, none of which is shared (`Call4`) | 275 | 212 |
| one of four, five or six arguments by name, some of which are (`Call`) | 233, 255, 275 | 194, 210, 223 |

The call of a closure itself is about 75. What it is worth on the board is in two arms. `Call` is 49 machine instructions on its straight way where it was 146, because it copies an array of a known size. Storage, towers and mandelbrot run it 700,000 to 800,000 times each. Closures runs `CallValueFew`. No row runs `Call4` more than 600 times, and none runs `TailCallValueFew`, so these two are for programs that are not on the board.

The rest of what moved is arms that nothing was done to and that came out of the compiler a little longer or shorter. `Call3Share` is 2 longer, which is tak, and `IntMulK`, `Call1Share`, `CallValueWide`, `GetSelf` and `RetClosure` are 1 longer: a loop of nothing but `{ a * 3 + n } % 1009` is 1.2% dearer. So the cheap arms did get longer, by that much, and the step pays all the same. `Open2` is 1 shorter, which is what binary_trees gains. Permute runs none of the arms that were worked on either.

- **There are three new arms and not four.** One call of a value takes up to two arguments, and what is not there is passed all the same, as a word that nothing reads. That is 7 dearer than an arm for one argument alone, and it is there for none and for two.
- **What a call of a value reads is two words**, the closure's header and its function, and then one more of the table. Everything that is not like that goes the old way.
- **The loop is touchy.** The same fast path in the arms for any number of arguments, and another form of it out of line, each made fib 6% dearer. In the second the place in the code went to and fro between two machine registers, which is a move for every instruction. And where a new instruction stands in the list of them decides which arms end in one jump more. Beside the other calls these cost list 1.5% and deriv 0.8%. Where they stand now they cost neither.

**What the steps behind this one should know.** `perf-scratch/r2step15/m/ops_asm.py` finds the arm of every instruction in a release binary and how long its straight way is, and `pred.py` says what a change of those does to each row, without running one. It found in a minute what the board takes five for. Closures stands at 1,955M, and what is left there is the loops.

**Steps 15 and 16 together.** `benches/run.py` puts the score at 0.593, where the same run has 0.615 for the binary before step 15. The geomean is 0.963, of which step 15 is 0.965. Closures runs 56% fewer machine instructions, 45% fewer VM instructions, and makes 2% fewer cells. Every other row makes as many cells, takes as much of the heap and runs as many VM instructions as before.

### Step 17. Read a field with one bounds check

**Build.** `near_field` in `heap.rs` reads the cell's header with one bounds check and the field with another. Take the header and the field from one slice, and keep the header's test.

**Evidence.** `Field` is 34 and 10 of those are bounds checks (counted). 2 to 3 should go. Not built.

**Expected gain.** 0.5%: list 4, deriv 1.6, nbody 1, towers 1, richards 1.

**Risk.** Low. The form with no test at all is dropped (see below).

**It did not pay if** the arm's path is not at least 2 shorter in the disassembly.

**What happened.** It is built, and the geomean is 0.994 of what it was, where 0.995 was expected. On its straight way a `Field` is 22 machine instructions where it was 25, a `FieldLent` 19 where it was 22 and a `GetCapture` 21 where it was 25. The 34 above is from before steps 1 to 16.

One bounds check in the place of two is only part of that. The header's scan is now its top byte, so asking whether a field is there is one compare of the whole header. And the instruction says which word of the cell the field is in, so nothing is added up. The class is in the middle of the header for that, and a test of it costs one more. `ArrayGet` is 33 where it was 32 and `ByteAt` 47 where it was 46. Spectral_norm reads a long array 20 million times and is 0.8% dearer, which is three for each read. Sieve reads a short array and is 0.1% dearer. Loops that do little but read an array are 1.7% dearer for a long one and 0.7% for a short one.

We looked for a way round that and found none that is clean. A class at the top of the header is tested with a shift and a compare. In the middle, the Rust compiler makes it a mask, a constant and a compare. Two other numberings of the classes should cost no more than before, and neither was built. One halves how many constructors a program may have. The other gives short arrays the class that a freed cell has.

### Step 18. Take what is not work out of making cells and taking them apart

**Build.** One commit each in `heap.rs` and `exec.rs`:

- Keep the free lists of small sizes in a fixed array in `Heap`, with no length check.
- Put the ready header in the instruction, for `Ctor1` to `5` and `Open1` to `5`.
- Split `Open` into a form that has no cell fields to give up and one that has.
- End `new_cell`'s fast path without writing `Ok` to the Rust stack.

**Evidence.** Counted in the machine code: about 7 to 9 in a `Ctor2` and 8 to 10 in an `Open2`. Three quarters of that is taken. Nothing is built.

**Expected gain.** 1.0%: cfold 5, binary_trees 5, rbtree 4, bounce 2.

**Risk.** Each part is the size of the placement noise, so judge the four together as well.

**It did not pay if** cfold gains less than 2% after all four.

**What happened.** It is built, and the geomean is 0.970 of what it was after step 17, where 0.990 was expected. Each of the four parts paid, and so did a fifth, which is the same for record updates:

| part | the geomean, against the part before |
|---|---:|
| the fast path of a new cell writes no `Ok` | 0.999 |
| the free lists are a fixed array | 0.987 |
| the header is ready in the instruction | 0.994 |
| `Open` is split | 0.994 |
| `Update1` is done inside the loop | 0.997 |

On its straight way a `Ctor2` is 27 machine instructions where it was 36, a `Ctor5` 36 where it was 45, an `Open2` 28 where it was 39, an `Open5` 36 where it was 57, an `Update1` 33 where it was 36 and a `Tuple2` 26 where it was 33. Binary_trees, cfold and rbtree gain 11% to 12%, bounce 6%, deriv 5% and list 5%, with what step 17 gave them.

- **The free lists have a place for all 256 sizes that a header can name**, so the size needs no check. An empty list starts with an index that no arena has. The bounds check that has to be there finds that too, so there is no test for an empty list.
- **`Open` is split by what it reads, and not by what it finds.** `Open1` to `Open8` have a register for every field, so there is never one to give up. `OpenSome2` to `OpenSome8` are for a match that leaves some out. Both handle a cell that something else holds inside the loop, where only `Open1` and `Open2` did.
- **Two things were tried and taken out.** An `OpenSome` that reads the fields that it gives up out of the freed cell was 6% to 12% dearer. One that counts them down inside the loop was dearer where they are cells that nothing else holds, and no cheaper where something does.

Off the board, making a cell and taking it apart is 5% to 8% cheaper at every size from 1 to 8, a list that is mapped in place 16%, and an update in place 2% to 9%. An update that copies is 1% to 2% cheaper. One of four fields of a record of twelve is as it was.

### Step 19. Move a record's last reads in front of the update that they make copy

**Build.** The pass from step 44 in `rc.rs` stops at any line that names the cell. Let a read pass a record update whose base is that cell, so that the update can write in place. Keep the condition that nobody can tell when the value ends, and hold at most one moved read over a call.

**Evidence.** Measured by hand: nbody 4,090.6M to 3,850.0M, storage 3.07% and richards 1.18% cheaper.

**Expected gain.** 0.5%: nbody 6, storage 3.6, richards 1.

**Risk.** Low. A recursion's frame must not get a register wider.

**It did not pay if** nbody gains less than 3%.

**What happened.** It is built, and the geomean is 0.996 of what it was after step 18, where 0.995 was expected. Nbody gains 7.4% and richards 1.3%. Storage gains nothing, because it has no record updates any more.

Up to three last reads of a record go in front of an update of it. Reads are moved over no call at all, where one over a call was allowed above. A value that is held over a call can get a higher register than the record had, and then a recursion's frame is a register wider. Three programs of 200,000 levels took 2% more memory for that. In others that hand a record through a recursion it was worth a great deal, up to 42% of the machine instructions and a third of the memory. So it is worth another look by whoever makes the register allocator place what is held over calls first. Doing that for every function cost 0.06% more VM instructions, and was taken out again.

Off the board, an update with one, two or three reads of the old record behind it is 54%, 35% and 15% cheaper when nothing else holds that. When something does, the update copies all the same, and the reads are no longer done in one go: that is up to 2.4% dearer than after step 18, and still cheaper than before step 17.

### Step 20. Lend a field that is read out of a local the frame owns

**Build.** In `rc.rs` and `borrow.rs`, `x = Field(n)(y)` takes no count when every use of `x` only looks at it and `y` is held there anyway. Both checkers need to know which local a lent value hangs from, and refuse to give up, update or open that local while a lent part is live. `y` must not live longer than it does today, or handles close later and writes in place become copies. Build this simple case first. Taking a cell apart late, for deriv and cfold, comes second.

**Evidence.** A read that is shared and dropped costs 36 more than a lent one (measured). An emulator counts how often it happens. The late case is an estimate.

**Expected gain.** 0.6%: queens 5, deriv 4, richards 2, cfold 1.5.

**Risk.** Medium. A wrong answer about what is live is a read of a freed cell, which the checkers and the audit should stop.

**It did not pay if** queens gains less than 2.5%.

**What happened.** The simple case is built, and the geomean is 0.995 of what it was after step 19, where 0.994 was expected for both. Queens gains 8.7%, richards 1.9% and permute 1.1%.

It is in the loader (`code/lend.rs`) and not in `rc.rs` and `borrow.rs`. There it sees each read and each drop as it will run, and it only takes away a count and a drop that cancel out. So no value lives longer, and Core IR says what it did. The loader's own checker knows which register lends a part, and refuses a program that reads the part after that register was given up, taken from or written over. The checker of Core IR has nothing new to know: it goes on refusing a lent part of what the frame holds.

**The checker first refused programs that are right.** A review found it, and no random program had. When `t` has been matched as a `Named(name, _)` and is matched again inside, the arm for a `Leaf` can't run, but it is there and may read `name`. The checker said that a value with no cell lends nothing, and so `name` was gone. The simplifier takes such an arm out, but leaves a function alone that would hold more than 200 values at once, and one of up to about 250 still has registers for all. Now the checker forgets what lends `name` there. `oracle117.py --wide` makes functions of that size, and it finds the fault in more than half of its programs when the rule is taken out.

**The late case is not built.** Done by hand in deriv's source it is worth 3.6% there, which is 0.2% of the geomean at most. It needs a read to be copied into several arms with names of its own.

### Step 21. Do not ask again what a case has already said

**Build.** In the simplifier, when a case on an Int, a `Bool` or a constructor decides the ways into a join, and the join's body does a case on the same local, copy the body to each way and fold the second case. Keep a size limit like `matching.rs`'s.

**Evidence.** Measured by hand: towers 8.5% and rbtree 2.1% cheaper.

**Expected gain.** 0.4%: towers 7, rbtree 1.7.

**Risk.** Code grows where a body is copied. Copied bodies need fresh names.

**It did not pay if** towers gains less than 4%.

**What happened.** It is built, and the geomean is 0.996 of what it was after step 20, as expected. Towers gains 8.8%. Rbtree gains nothing: its second question is in another call by now, where no join leads to it.

It is a pass of its own (`told.rs`), behind all inlining. What is copied is at most 48 nodes, and a function gets at most 128 more. A file of nothing but functions that it applies to takes 1.15 to 1.32 times the machine instructions to compile, and a chain of 80 such questions 1.03 times.

Three things that it must not do were found by running random programs:

- **It must not change what is inlined.** A case on an Int used to say nothing to the simplifier. When it did so everywhere, a function got shorter and was inlined, and a handle that it was given closed sooner. Now it does so only in this pass.
- **It must not get in the way of a read that `rc` moves.** `rc` moves no read out of a branch, and none in a function of more than 200 locals. So nothing is copied that reads a part of what is also read outside, and no function of more than 160 locals is touched.
- **It must not end a handle sooner**, so every value that the copy names is one whose end nobody can see.

**Steps 17 to 21 together.** `benches/run.py` puts the score at 0.564, where the same run has 0.593 for the binary before step 17. The geomean is 0.951: towers runs 14.2% fewer machine instructions, cfold 12.4%, rbtree and queens 11.6%, binary_trees 11.0%, nbody 9.8%, richards 7.3%, permute and bounce 6.0% to 6.1%, deriv 4.9%, list 4.6%, storage 3.5%, json 2.8%, strings 1.6%, closures 1.5%, fannkuch 0.7%, map_churn 0.5% and string_keys 0.2%, and fib, tak and mandelbrot as many as before. Spectral_norm is 0.8% dearer, and no other row more than 0.3%. No row makes more cells or takes more of the heap. Nbody makes 800,000 where it made 1.8 million, and richards 2.7% fewer.

Loading a program costs a little more, because the checker has more to keep in mind and fields that could be lent are looked for. The 74 programs of `tests/programs` and `examples`, most of which do little but load, run 0.3% more machine instructions, and the worst 1.1%. All print what they did.

One random program (oracle102, 3110738) takes 134 words of the heap where it took 131, with as many cells made and as many live. Step 21 changed which of two dead values is given up first. That is accepted.

**What the steps behind these should know.** The header of a cell is count, class, size and scan, from the bottom up. An instruction that makes a cell or takes one apart has no room left when it has six fields. And a function of 200 to 250 held values is a case of its own for every pass behind the simplifier, so fuzz it: `perf-scratch/r2step17/fz/oracle117.py --wide`.

### Step 22. Build short strings without calls

**Build.** `Concat` has no fast path for a short literal put behind a short string that nothing else holds. Add a function that makes no calls for it, as step 10 does for arrays, with a path for the empty string and one for the byte that makes a new cell.

**Evidence.** Measured: one letter on the end of a short string is about 125, the first letter on `""` about 200, and the letter that needs a new cell about 315. string_keys does 8.5M of these. We expect about 70, 80 and 150, which are estimates.

**Expected gain.** 0.6%: string_keys 12, strings 2.

**Risk.** Low. The hash and the order of maps do not change.

**It did not pay if** string_keys gains less than 5%.

**What happened.** It is built, and the geomean is 0.992 of what it was after step 21, where 0.994 was expected. String_keys gains 15%, and string_build, which is beside the score, 6.5%. No other row moves by more than 0.3%. The cells and the heap are the same on every row.

A turn of a loop that puts a letter on the end of a string of up to eight bytes is 240 machine instructions where it was 290, with about 150 for the loop itself. The first letter, on `""`, is 130 cheaper, the second 160, and the ninth 190. A letter on the end of a long string is 130 cheaper as well, because the new way also goes into boxes.

- **`Append` is an instruction of its own.** It is a join of two strings that takes the first. The loader leaves out one whose second part is a number or a literal of more than eight bytes, so those and joins of three parts cost what they did. A test for it inside `Concat` cost every other join 15 to 60.
- **The arm hands over nothing but the instruction.** With its operands read in the loop, calls, returns and array reads each got 1 to 3 dearer, which was 0.4% of the board.
- **What is dearer:** putting a string of more than eight bytes behind another costs up to 4% more, which is what it costs to find that out. A hundred appends of 12 bytes to one string are 3.8% dearer, 400 are 1.8%, 1,600 are 0.3%, and 12 cost the same. It was 14% to 17% until the way from `Append` to the general join was made shorter. Every function call on that way shows.

### Step 23. Put the loop's test at the bottom

**Build.** In `code/moves.rs`, a loop ends in a `Jump` to its start. When the first instruction there is a compare-and-jump, emit a copy of it in place of the `Jump`. Use the opposite comparison where the loop goes on by falling through. `code/verify.rs` has to accept a jump to the place behind the first instruction.

**Evidence.** Measured twice on the toy: 76.8 to 68.7 and 76.9 to 69.1 for a turn.

**Expected gain.** 0.95%: list 6, storage 3, sieve 2.5, mandelbrot 2.5, tak 2, towers 2, string_keys 2.

**Risk.** Programs get one or two more VM instructions for each loop.

**It did not pay if** list gains less than 3%.

**What happened.** It is built, and the geomean is 0.988 of what it was after step 22, where 0.990 was expected: list gains 6.6%, mandelbrot 3.3%, storage 2.7%, sieve 2.8%, nbody 2.4%, fannkuch 2.1%, spectral_norm 1.9%, string_keys 1.4%, json 1.3%, and richards and map_churn 0.5% to 0.7%. No row is dearer than 0.2%. Those are the numbers of its first form. The last one leaves out a jump to the next instruction, and fannkuch gains 0.9% more.

Tak and towers gain 0.1% and 0.4%, where 2% each was expected. Few of their jumps go back to a function's start: tak runs 14.1M jumps where it ran 14.9M.

Most small programs run about 0.2% more, because the code is longer and they do little but load. Of the 74 programs of the tests and the examples, 40 are more than 0.1% dearer, and the worst is 0.5% dearer. The geomean of all 74 is 0.997, after step 26 too, because a few of them are long loops.

- **It is a pass of its own** (`code/turn.rs`), the last one, and not in `moves.rs`. Every pass in front of it can go on counting on jumps that go forward.
- **Up to three instructions in front of the test are copied with it.** Fannkuch asks an array for an element first, json a binary for a byte, and nbody's square root has three sums. Those gained nothing with the test alone.
- **Most loops go on where their test jumps**, as in `if n == 0 { acc } else { .. }`, and need no opposite. For those that go on where it does not, every comparison of numbers has an opposite already. A test for a constructor got one, `JumpIfTag`. A test of a Bool has none, and such a loop is as it was.
- **No turn runs more than it did.** A turn that ends the loop runs its test and at most a jump, where it ran a jump and the test.
- **The copies of one test go to at most 1,024 places together.** Past that a loop is left as it was. Without a limit, a match of 1,600 arms that each go round took four times the instructions and 30 times the memory to load.
- **The checker does not look whether the copy is one.** It asks of the place where a copy starts what it asks of a jump to the function's start, and goes on from there as from the start. Where the copy goes it has to have what comes there from the real start.

**What the steps behind this one should know.** A loop over an array (`[h, ..t]`) starts with an `ArrayUncons`, which goes on where it finds something, and has no form that jumps then. So it still runs a jump for each turn. Such a form would be worth about 3% of closures, 2% of bounce and 1% of nbody. A loop on `match a[i] { Some(x) -> .. None -> .. }` is the same, and gains 1% at most.

**Step 23b.** That form is built, and is called `ArrayNext`. A turn of a loop over an array is 7 machine instructions cheaper, of 91 to 144. Closures gains 2.4%, where 3% was expected, bounce 1.3% where it was 2%, strings 0.4% and nbody 0.1%, where 1% was expected: only a fifth of nbody's steps over an array go round to the start of their function. The geomean is 0.9989 of what it was, which is just short of half of what was expected. It was kept because it is small, its two rows gain more than half of theirs, and no row loses 1%. No row is dearer by more than 0.6%, and what is dearer runs the same VM instructions as before.

- **A new arm made `Const` dearer by one.** The compiler shares the ends of arms, and which of two arms has to jump to the shared end is as good as random. `Const` runs so often that this alone cost binary_trees 0.9%. It now reads its register first and then its value, so its end is like no other's and is not shared.
- **What a walk finds is still checked by `--audit=each`.** The check was behind the instruction. For this one it is where the instruction jumps to.

### Step 24. Leave the parts of a result where the callee has them

**Build.** A worker returns its first part as a plain `Ret` does, and leaves the others in fixed registers of its own frame, which the caller's window reaches. The allocator, `code/verify.rs`, the audit and the poison words have to treat those as live. Today's form stays where the window is too small.

**Evidence.** `CallParts` with `RetParts` is 178, where `Call2` with `Ret` is 57 (measured). We expect 76 to 105.

**Expected gain.** 0.15%: nbody 3.4. Build it only with step 25, which needs cheap parts.

**Risk.** Medium. Step 49 tried about six shapes and none of them left the parts in place.

**It did not pay if** two parts still cost more than 120, and then step 25 should use its fallback.

**What happened.** It is not built, because it was only to be built with step 25, and that is not built either. What a call with parts costs has not changed: two parts are about 115 dearer than one result, and each further part 30 to 50.

### Step 25. Give back records and `Ok((a, b))` in registers

**Build.** Widen `unbox.rs` from tuples to results with a few variants. The first part is the variant and the others are its payload, so the caller's match is a `Switch` on the first part and no return needs two ways back. Build `Ok((a, b))` first, and one-constructor records of up to 4 fields after it. If the shared slots are too hard to count, the fallback is one flat cell that holds the variant and the tuple's fields together.

**Evidence.** Measured by hand, twice: json 10.8% and permute 15% cheaper. json's hand version throws the error's payload away, so it does less than the pass has to. The flat cell wins nearly the same on a small program (206 of 208 for each `Ok((a, b))`).

**Expected gain.** 1.2%: permute 14, json 9, storage 3.

**Risk.** How `rc` counts a slot that variants share. Records need a size gate, because towers got 6% dearer by hand. Check first that json's `<-` closures are inlined.

**It did not pay if** json gains less than 4%.

**What happened.** It is not built. Both programs were rewritten by hand again, and most of the reason for it is gone. No pass was written, so these numbers say how much it could gain at the most.

- **permute gets nothing.** By hand it is 5.7% cheaper, where it was 15%, and half of that comes from passing a record's fields as arguments. Its record goes through a join, and the pass would leave it as it is.
- **json gains 3.7%.** The hand version that gains 9.8% also changes the functions that give back a string and its end. `scan_string` ends in a call of a closure, so it can have no worker, and those results stay as they are. With only `read_value` and the functions around it changed, and the error's payload kept, json goes from 3,579M to 3,446M.
- **storage gets nothing.** It makes no such results.
- **Step 24 would add to that.** If it takes 100 off a call, json gains another 2.8% (1.02M calls), and nbody the 3.4% written there.

That is about 0.4% of the geomean at best, where steps 24 and 25 were to give 1.35%. But a step also pays when one row gains 5% and none loses 1%, and json's 3.7% and 2.8% together are more than that. Step 24's share is an estimate, and nobody has measured what the other rows would lose. So it is the owner's choice: build the two together, mostly for json, or leave them because it is much work for one row.

What would make the gain bigger is a `scan_string` with no closure in it: if the inliner took `<-` apart where a function calls itself behind it, json's other half would be within reach.

### Step 26. A path with no calls for maps with small Int keys

**Build.** `map::get` in `map.rs` may call the hasher, so it saves 12 registers. Give small Int keys their own function with no calls, and give set and delete in place the same form. The hash does not change, so the order of a map does not either.

**Evidence.** A get is 150 to 265 and a set 230 to 349 (measured). About 50 off a get is counted from machine code. 30 off an edit is a guess.

**Expected gain.** 0.4%: map_churn 5.5, richards 3.

**Risk.** Low. It is one more copy of a short walk, which the random map test covers.

**It did not pay if** map_churn gains less than 3%.

**What happened.** It is built, and the geomean is 0.995 of what it was after step 23, where 0.996 was expected: richards gains about 7% and map_churn 3.5%. The cells, the heap and the order of every map are as they were.

These are the machine instructions of one turn of a loop that does little else, before step 22 and now, so step 23's gain of about 10 is in them.

| what a turn does | before | now |
|---|---:|---:|
| look up an Int in a map of 30 | 290 | 243 |
| look up an Int in a map of 5,000 | 343 | 298 |
| look up an Int that is not there | 241 | 201 |
| set an Int that is there | 352 | 256 |
| set it to a value that is still used afterwards | 315 | 221 |
| put one key in and take another out, in a map of 30 | 1,159 | 1,131 |

- **A key that the map has not gets its entry from the same walk.** The function that walked hands what it found to one that writes, as the last thing it does. That goes for a node with no room as well.
- **Deletes are as they were.** In the same form they were dearer, because nearly every delete has words to move and so a call to make.
- **`map::has` gains nothing.** It does not use this path.
- **What is dearer:** a lookup of a big Int is 3% to 4% dearer, and one in an empty map 1.4%. Building a map of 2,000 Ints is 1.4% dearer, and one of 300 or fewer costs the same within 0.5% or is cheaper. A set in a map that something else holds, and keys that are no Ints, cost what they did or less.

### Step 27. Say in a short array's header that no element is a cell

**Build.** Give class `ArrayFlat` a twin, one bit away. Freeing one of these only puts it on its free list, and copying one counts nothing. Makers set it when they saw no cell, writers clear it when they store one, and the audit checks it.

**Evidence.** Emulated before steps 11 and 18: freeing a short array of 8 is 110, of 32 is 212. We expect about 20.

**Expected gain.** 0.5%: queens 6, storage 3, fannkuch 2.

**Risk.** Every writer must keep the rule, and each pays about 3 for it. Measure what a free costs after step 18 and drop this step if it is under 60.

**It did not pay if** queens gains less than 3%.

**What happened.** It is not built, because the other rows pay more than queens and fannkuch gain. A free was still dear enough to try: without its walk over the slots, freeing an array of 8 is about 80 cheaper. Three forms were built and measured. The numbers are against the old binary, and the tree without this step was at 0.977 then.

| form | geomean | queens | what it costs |
|---|---:|---:|---|
| the top bit of the header's scan | 0.979 | 0.929 | permute and bounce 2%, closures 2%, sieve 1.4%, json 1.3% |
| the same, but not for the arrays that trees are made of, and with fewer tests | 0.981 | 0.946 | sieve 6.5%, permute 1.8%, storage 1.3% |
| a bit of the class, with no words to walk, so freeing anything else costs nothing more | 0.983 | 0.946 | permute 6.5%, storage 6%, bounce 3%, sieve 1.9% |

- **The price is in reading and writing, not in freeing.** Every write to a short array has to ask what it writes, and every read has to look past the bit. The plan's 3 for a writer is about right, but arrays are read and written far more often than they are freed.
- **Looking at the slots when an array is freed** is no better. With eight asked at a time, queens and fannkuch gain 1.6% where the array is one of another's parts, and arrays of cells cost 2% to 5% more.
- A later try would have to know the elements' type when the program is compiled, so that nothing is asked while it runs.

**Steps 22 to 27 together.** Three of the six are built, and the 23 rows of the score run 0.975 of the machine instructions that they ran before, less startup. No row is dearer by more than 0.02%, and none makes more cells or a bigger heap. Against LuaJIT's interpreter the score goes from 0.564 to 0.550. The rows for steps 22 and 23 in this table are of their first forms. Both were changed later, and what that gave is counted under step 26.

| after | against the start of step 22 | against the step before |
|---|---:|---:|
| step 22 | 0.992 | 0.992 |
| step 23 | 0.980 | 0.988 |
| steps 24 and 25 | not built | |
| step 26 | 0.975 | 0.995 |
| step 27 | not built | |

### Steps 28 to 33. Small things

Each of steps 28 to 32 is under the stop rule by itself, and together they are worth about 1%. Build them after step 27, one at a time, while they stay small. Any that does not move its row by half of what is written did not pay.

| step | build | evidence | gain | risk |
|---|---|---|---|---|
| 28. A table for byte cases that lie apart | `near` in `code/translate.rs` allows a table only when one place in four is used. Allow one for three or more literals within 256. | json tests each of 3.87M characters against three literals. The prices after steps 1 and 2 are estimated. | 0.1%, json 2.5 | A match whose first case nearly always fits is about 10 dearer. |
| 29. Do not make a cell that the next branch only drops | Move a constructor into the one branch that uses it. | json makes a `ParseError` for each string before it knows of an error, 0.8M times, at about 100 each (estimated from counts). | 0.1%, json 2 | Low. `result::replace_err` gains everywhere. |
| 30. Make a loop's constants once | In `code/translate.rs`, put a `Const` that every turn reaches in front of the loop. Needs step 23. | `Const` is 14 (measured). How many of storage's can move is not counted. | 0.2%, sieve 3, storage 2 | It holds a register round the loop. |
| 31. Write constants in place, and lend globals | Put a number, a `Bool` or a string literal where a `const` is read. Read other globals without a count. Needs step 20's rule for lending. | richards is 1.5% cheaper with its constants written out (measured). The rest is estimated. | 0.25%, string_keys 4, richards 1.4 | Low. Keep to one compile and to the inliner's `same_unit`. |
| 32. Compile only what a program reaches | Do not check or lower a stdlib function that the program never names. | Checking sieve takes 10M more than the empty program, and running a program that only calls `array::length` takes 14.6M more (measured). The score counts this. How much is never named is an estimate. | 0.3%, sieve 3.5, json 1 | A stdlib function no program names must still be checked in the tests. The passes of steps 7 to 9, 12, 15, 21 and 25 push the other way. |
| 33. Put an Int behind a binary without making a binary | Add a `BitsOp` that appends an Int to a binary that nothing else holds. | A byte made from an Int is 632 to append, and a string's byte is 231 (measured). | 0 of the score, string_build 15 | Low, and outside the loop. |

### Step 28

**What happened.** It was built, measured and taken out, because it makes json slower. Json ran 6% fewer machine instructions with it and took 12% more CPU cycles (678M before, 760M to 786M with it). The CPU guesses a row of tests well, because nearly every character fails all of them the same way. It can't guess where one jump through a table goes.

So a table is for cases that really differ from turn to turn, and not for a few rare ones. This is also the first step where machine instructions and cycles disagreed, so the steps behind this one should look at both. A difference in cycles of up to 10% on one row can be luck with where the code lies: tak takes 1,006M to 1,128M cycles in builds that run the same instructions. What tells the two apart is whether the instructions of that row changed.

### Step 29

**What happened.** It is built, and the geomean is 0.9987 of what it was before, where 0.999 was expected. Json gains 3.1%, where 2% was expected, because it makes 0.8M cells fewer, and no other row moves.

- **It is a pass of its own** (`sink.rs` of the lowering), the last one before the arguments of tail calls are put in order. A constructor or a tuple that stands in front of a branch, with nothing between them that has an effect, is moved into the one way on that reads it. The constants that it alone reads go along.
- **No frame gets wider.** What the cell is made of is held where the cell was, so at most one value may be held for it that nothing else keeps. `ParseError(start, Utf8)` has one, as the other is a constant.
- **Nothing is seen to end elsewhere.** The cell is moved only when its parts hold no handle, no function and no value of an unknown type.
- **Its time is bounded.** It looks at no more than 64 lines in front of each branch, and it numbers the blocks of a function once to know who reads what. So it takes time in proportion to the function's length. The first build read the rest of the function again at each branch, and compiled a chain of 100 branches 38% slower. Now 75 more branches in such a chain take 8.9M machine instructions more to compile, and they took 7.2M before these steps.

### Step 30

**What happened.** It is built, and the geomean is 0.9972 of what it was after step 32, where 0.998 was expected: storage gains 3.6%, sieve 2.9%, strings 0.2% and bounce 0.15%, and string_build 1%. No row is dearer.

- **It is a part of the pass that puts a loop's test at its end** (`code/turn/constants.rs`), and not in `code/translate.rs`. By then each value has a register, and the pass gives the constant another one that nothing has. So register allocation and liveness know nothing of it.
- **A constant is kept** when no way round the loop is without it, and when nothing reads its register for another value as long as it is there. What a tail call passes stays where it is.
- **Only in a function that makes no calls.** There a wider frame has no other above it, so no recursion takes more of the stack. A loop that calls would also have to keep the constant over the call.
- **What it costs:** a call that goes round no turn at all makes the constant for nothing, which is about 11 machine instructions. At most eight constants of a function are looked at, so that a long function takes no longer to load.
- **The checker knows how many constants a loop keeps.** Where the loop starts again, the register of each has to hold something that is no cell. That it is still the constant is not checked, and rests on the pass.

### Step 31

**What happened.** It is built, and the geomean is 0.9963 of what it was after step 23b, where 0.9975 was expected: string_keys gains 5.1%, richards 1.8%, string_build 2.7% and strings 0.3%. No row is dearer by 0.2% or more.

- **A const is spelt where it is read** when it is a number, a string or a constructor with no fields (`translate.rs` of the lowering). So it is as if the program had written the number there: an instruction can hold it, and a test of it can be done when the program is compiled. A negative number is one constant too. A const of another module is still read from its global, unless that is the standard library's, as the inliner does it.
- **A global is lent by the loader's own pass** (`code/lend.rs`), which lends fields. A global that a function only looks at is a `GetGlobalLent`, which makes no reference, and there is none to give up. It needs no new rule in either checker, because a global is there until the run ends and so is like a lent parameter. A function of more than 254 values does not have it, as for fields.
- **`JumpIfTag` now always runs the same 7 instructions.** It shared its end with `JumpUnlessTag`, and with this step's new arm that one had to jump to it, which made list 1.8% dearer. Now `JumpIfTag` picks where to go without a branch.

### Step 32

**What happened.** Half of it is built: a function of the standard library that the program does not name is checked, but not compiled or loaded. The geomean is 0.9953 of what it was after step 31, where 0.997 was expected: sieve gains 5.4%, permute, queens and fannkuch 0.8% to 0.9%, strings, closures, bounce, string_build and nbody 0.3% to 0.6%, and json 0.3%. No row is dearer. Of the 74 programs of the tests and the examples most do little but start, and they run 0.90 of the machine instructions that they ran, and the best 0.79.

- **It is one walk over the checked program** (`reach.rs` of the lowering), from its own functions, its consts and its scripts' statements. All of its own functions are compiled, so that `scarlet dis` lists them.
- **The order of maps had to be kept.** A key that is a constructor is hashed by its type's number, and a type has its number by when the first function that is compiled asks for it. So in a program that can put something in a map, a function that does not run is still translated, and thrown away before it costs much. One order did change: a function as a key is hashed by its number, so a map with functions as keys may list its entries in another order than before.
- **A function that does not run has no number.** Code that runs and names one is a typed error of the compiler, and only code that is thrown away may name one.
- **What the steps behind this one should know.** When closures can be sent between programs, one program may name a function of the standard library that the other left out.
- **Checking only what is named is not built.** It would save at most 3.6M of sieve's 205M, and 5M of json's, which is 0.15% of the geomean. A module is checked before those that import it, so what they name is not known then, and it would have to be checked twice or in another order.
- **What is left of a small program's start** is mostly the scanner and the parser. Scanning takes about 620 machine instructions for a token, and parsing about 440 for a byte of source.

The tests of the loader now also go over a program that names every function of the standard library, because no other program has them all any more.

### Step 33

**What happened.** It is built. String_build gains 20%, where 15% was expected, and no row of the score moves. A byte made from an Int is 324 machine instructions to put behind a binary, and it was 650. String_build makes 0.2M cells where it made 2.2M.

- **It is the operation `AppendInt` of the instruction `Bits`,** so the main loop has no new arm. A pass of the lowering (`append.rs`) makes it out of the two operations that `<<acc:binary, n:8>>` was.
- **Only an Int that is the second of two parts.** With more parts, `acc` would be copied once for each where something else holds it. `binary::append(acc, <<n:8>>)` is as it was.
- **A big Int, and more than 64 bits, are still made a binary first,** and that goes behind `acc` in its cell. The first build made a new `acc` for each of those, so a loop of them took time with the square of its turns.

**Steps 23b and 28 to 33 together.** Six of the seven are built, step 32 by half, and step 28 is out. The 23 rows of the score run 0.986 of the machine instructions that they ran before, less startup, and string_build runs 0.760. No row is dearer by more than 0.4%, which is towers. Against LuaJIT's interpreter the score goes from 0.550 to 0.543, both measured in one run.

The rows below were measured when each step was built, but for the last, which is the finished tree.

| after | against the start of step 23b | against the step before |
|---|---:|---:|
| step 23b | 0.9989 | 0.9989 |
| step 31 | 0.9951 | 0.9963 |
| step 32 | 0.9905 | 0.9953 |
| step 30 | 0.9877 | 0.9972 |
| step 28 | taken out later | |
| step 29 | 0.9864 | 0.9987 |
| step 33 | 0.9863 | 0.9999 |

**What costs more than before.** A const that is an Int of more than 51 bits is about 14 dearer to read, of 264, because it is spelt and each read counts it. A loop that ends before its first turn is 11 dearer. Tak takes about 10% more cycles and fib 4%, and list takes 10% fewer. All three run the same machine instructions as before, so that is luck with where the code lies (see step 28).

## Steps that wait for the owner

The steps above need no new decision. The ones here do. In the order we would build them:

### Step 34. Test an Int by its sign bit

**Build.** The operand of an Int instruction is a small Int, whose sign bit is set, or a big Int's cell, whose sign bit is clear. So one test of the sign is enough. After step 2 this is left for the comparisons and the multiplications.

**Evidence.** Measured on the toy: 2 off each of those.

**Expected gain.** 1.1%: tak 4, fib 3, towers 2.

**The question.** A compiler mistake that hands a negative Float to an Int instruction would give a wrong answer in a release build, where it stops the run today. Decision 1 of the first plan promised a leak or a typed stop. Nothing in `code/verify.rs` proves that an operand is an Int. We recommend that it learns to, and that this waits until it does.

**It did not pay if** tak gains less than 2%.

### Step 35. Test a tag and read a field in one instruction

**Build.** `TagField { dst, src, i, tag, to }` and its lent form, picked while `code/translate.rs` translates a match arm that starts by binding a field. Build it after steps 17, 20 and 23.

**Evidence.** Measured on the toy at today's dispatch: 11 a pair, so about 9 now. list's loop has two pairs a turn, and step 23 already takes one of them, so list gains half of what was first claimed.

**Expected gain.** 0.6%: list 6, deriv 3, rbtree 3, binary_trees 1.

**The question.** Decision 4 allows an instruction that is one Core construct with a fact built in. This one is a switch and a field read. Is a match arm that binds a field one construct?

**It did not pay if** list gains less than 3%.

### Step 36. Multiply and add Floats in one instruction

**Build.** `FloatMulAdd`, with forms for the two subtractions, where a product has one reader and that is next. It rounds twice, as now. It must not use the CPU's fused instruction, which rounds once and would change what programs print.

**Evidence.** Measured on the toy before step 3: 43 to 25 a pair. Step 3 takes about a quarter of that.

**Expected gain.** 0.5%: mandelbrot 5, spectral_norm 3, nbody 3.

**The question.** It joins two Core operations, which decision 4 does not allow today.

**It did not pay if** mandelbrot gains less than 3%.

### Step 37. Put a loop in the place of its call

**Build.** A Core IR construct for a join that its body may jump back to. The inliner then puts a function that only calls itself in tail position where it is called. Start with loops whose parameters are numbers or lent.

**Evidence.** A merged loop saves 57 a call, and 93 when the loop returns a `Bool` that is then tested (measured on small programs). The rows are those prices times the board's counts, and no benchmark was rewritten.

**Expected gain.** 0.8%: list 6, fannkuch 5, json 2.4, storage 1.6.

**The question.** `docs/core-ir-spec.md` says every jump goes forward and there are no loops. The Core checker, `rc`, `borrow`, liveness and the loader's one-pass check all rest on that. One reviewer would drop this and the other would build it last. The source bears out the first one's reason and the counts bear out the second one's gain. We put it here because it is the most work and risk in the plan for under 1%.

**It did not pay if** a rewrite of list by hand, which should be done first, gains less than 5%.

### Step 38. Read and write an array at an index plus or minus a constant

**Build.** `ArrayGetAt` and `ArraySetAt`, which add a signed byte to a small Int index before the range check.

**Evidence.** sieve does one `IntSubK` for each of its 0.72M reads and writes. About 12 saved for each is an estimate.

**Expected gain.** 0.3%: sieve 5. This is the weakest step here. Build it only if sieve still matters by then.

**The question.** It joins two operations, as step 36 does.

**It did not pay if** sieve gains less than 3%, or any other row loses as much as it gains.

## Where the reviewers disagreed, and how it is settled

- **Does `DEPTH` stop the closures row (step 15)?** It does at four lambdas. We ran the probes again.
- **Can a field be read with no test of the cell's header?** It cannot be done safely. A freed cell's header is 0, which is what stops a read of one today. Step 17 keeps the test.
- **Does permute gain from the swap (step 12)?** Nobody has shown that it can, so only fannkuch is counted.
- **Do storage, permute and list gain from splitting recursion (step 8)?** The first commit's rule covers functions that call themselves and start with a plain test. storage and permute are mutual recursion, and list's test is a call. They are a second commit with less than half of the gain.
- **What is working out an Int sum once worth (step 7)?** It is worth twice what the first list said. We measured binary_trees again, at 1.9%.
- **Are there two wins in calls of values?** No. Steps 15 and 16 take the same calls out of closures, so the second counts only what is left.
- **Does the offset form keep every typed stop (step 2)?** The first proposal did not, for a Float 0.0. With the borrow test it does, at no cost.

## What was dropped, and why

- **Reading a field without the header's test.** It is worth 1% more than step 17. A read of a freed cell would give an old word, whose count might then be raised, and that would corrupt another cell. This breaks decision 1.
- **Returning a sum in one instruction.** After steps 8 and 9 what is left is about 0.15%, which is the size of the noise that a new arm makes.
- **Branching on a `Bool` array element in one instruction.** It is worth about 0.1%, it helps two rows, and nothing was compiled.
- **Two copies of a small loop, so that the moves at its end go.** After step 9 tak's body is too big for it, and nbody alone is about 0.2%. Nothing was built or rewritten.
- **One block for a long array until it is shared.** Nothing was measured. It adds a form to every array operation and lets one instruction cost the array's length.
- **Leaving out the size that a freed cell's link holds.** The audit steps over free cells with it, and it costs one instruction.
- **A compiler flag that stops the ends of arms being merged.** It saved nothing on the toy with step 1's fetch.
- **Returning a constant in one instruction.** It is under 0.16%, and step 8 inlines most of those returns.
- **Reuse tokens for freed cells.** They are worth at most 0.3% before the cost of holding one, and under 0.15% after step 18.
- **Proving array indices in range, and splitting off the test for a wanted result in `ArrayGet`.** They are worth 0.12% and 0.18%.
- **Reading two captures with one set of checks.** It is worth 0.13%, and step 15 removes most of those reads.
- **Not counting the cells that are made.** It is worth 0.24% and changes exact counters that the tests hold.
- **Typed storage for arrays of one kind, and a remembered last leaf.** No gain was found in either.

## The floor for each losing row

The first two columns are times LuaJIT. "Expected" is after steps 1 to 33, with three quarters of the estimated gain. "All hold" is what the model gives if every estimate is right, and we think of it as the floor under today's rules. The steps that wait for the owner move these by up to 0.12.

| row | now | expected | all hold | what is left |
|---|---:|---:|---:|---|
| sieve | 2.85 | 2.1 | 1.9 | A write to a 5,000-element array walks a tree and costs about 140. LuaJIT does a plain store. 5% or more of the row is compiling. |
| fannkuch | 2.03 | 1.4 | 1.2 | Each flip copies an array once. A read or write needs the type and range checks of safe Rust. |
| queens | 1.83 | 1.4 | 1.25 | The program keeps the old board to go back to, so each of its 1.58M writes copies an array. |
| closures | 1.66 | 1.1 | 0.9 | It stands or falls with step 15. Without that it stays near 1.3, with step 16 in its full form. |
| permute | 1.64 | 1.2 | 1.1 | Its swaps are four instructions, and no rule sees through its `or 0`. |
| nbody | 1.43 | 1.2 | 1.1 | Floats are 37% of it, and each needs a test that its answer is finite. Step 36 is the only idea left. |
| string_build | 1.28 | 1.1 | 1.05 | Appending to a long string and formatting a number. It does not count in the score. |
| richards | 1.18 | 1.05 | 1.0 | About 2M updates copy a task of 8 fields, because the map holds it while the program changes it. |
| towers | 1.17 | 0.97 | 0.9 | Record updates of five fields, which were dearer when taken apart by hand. |

What cannot go in safe Rust is the same in every row. Dispatch is 7, each operand costs 2, a window check is 3 to 5 at each call and return, and a cell has to be tested and found inside the heap each time.

## What we are least sure of

- **Steps 10 to 14, 17, 18 and 27.** They rest on counts for code that no one has compiled. They are about 8% together.
- **Step 15.** One row, and a chain of five lambdas has not been tried.
- **Step 25.** How a slot shared by two variants is counted is not designed.
- **Compile time.** The score counts it, and nobody priced what the new compiler passes add.
