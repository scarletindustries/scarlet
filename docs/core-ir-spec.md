# Core IR: typed ANF between the compiler and the VM

This was the plan for Core IR, and the IR it describes is built. Some of the plan has since changed. The old bytecode VM is gone, so there's no `emit` to bytecode: the new VM (`docs/vm-design.md`) reads Core IR itself. The IR's types live in `crates/scarlet_ir/src/core_ir/`, and the passes over it live in `crates/scarlet_lower/`. The sections below say where the code now differs from the plan.

**Goal**: replace the single-pass compiler from AST to bytecode with `AST → Core → passes → backend`, where Core is typed A-normal form (ANF). In ANF every operand is a named local, so nested expressions become a chain of `Let`s. Every optimisation in `docs/type-directed-memory-design.md` runs as a pass from Core to Core. Types are erased exactly once, when the backend reads Core.

## Why we need it

See `docs/type-directed-memory-design.md`. Phase 2 put Perceus on the AST walker and made `bench_typed` slower. That's because a forward walk over the AST can't know where a value is last used, so it hedged by leaving `Nop` holes at every read. In ANF, finding the last use is a simple linear scan. Koka, Lean (LCNF), Swift (SIL) and OCaml (Lambda) all run Perceus, ARC or mode inference on an IR of this shape.

## The IR

This is the shape today, cut down (`crates/scarlet_ir/src/core_ir/mod.rs`):

```rust
pub struct CoreFn<S: Stage> {
    pub params: Vec<CoreBind>,
    pub body: CoreExpr<S>,
    pub ret_ty: RTy,
    pub results: Results,             // One, or Parts(types) for a worker
}

pub struct CoreBind {
    pub id: LocalId,
    pub ty: RTy,                      // indexes Program::pool
}

pub trait Stage { type Use; type Rc; }
pub enum Raw {}                       // Use = LocalId, and nothing makes an Rc
pub enum Counted {}                   // Use = Use, Rc = ()

pub struct Use { pub local: LocalId, pub pass: Pass }
pub enum Pass { Lend, Give, Copy, Part }

pub enum CoreExpr<S: Stage> {
    Let { bind: CoreBind, rhs: Atom<S>, body: Box<Self> },
    LetParts { binds: Vec<CoreBind>, callee: Callee<S>, args: Vec<S::Use>, body: Box<Self> },
    SetGlobal { slot: GlobalSlot, value: S::Use, body: Box<Self> },
    Join { id: JoinId, params: Vec<CoreBind>, cont: Box<Self>, body: Box<Self> },
    Drop { rc: S::Rc, locals: Vec<LocalId>, body: Box<Self> },
    Open { rc: S::Rc, cell: LocalId, whole: Whole, fields: Vec<(u16, CoreBind)>,
           body: Box<Self> },
    Switch { scrut: S::Use, cases: Cases<Self>, default: Option<Box<Self>> },
    If { cond: S::Use, then: Box<Self>, els: Box<Self> },
    Probe { op: ProbeOp, args: Vec<S::Use>, binds: Vec<Option<CoreBind>>,
            hit: Box<Self>, miss: Box<Self> },
    Ret(S::Use),
    RetParts(Vec<S::Use>),
    TailCall { callee: Callee<S>, args: Vec<S::Use> },
    Jump { to: JoinId, args: Vec<S::Use> },
    NoArm,
}

pub enum Whole { Ctor(VariantRef), Tuple(usize) }  // a tuple of so many

pub enum Cases<E> {                   // each arm with the keys that lead to it
    Variant { ty: TypeId, arms: Arms<u16, E> },
    Int(Arms<i64, E>),
    Float(Arms<FloatKey, E>),         // 0.0 and -0.0 are one key
    Text(Arms<ConstId, E>),
}

pub enum ProbeOp {
    ArrayGet,
    ArraySlice,
    ArraySet,
    ArraySwap,                        // an array with two elements in each other's place
    ArrayUncons,                      // the first element, and the array of the others
    ArraySplit { len: u32, more: bool, from: u32 },
    MapGet,
}

pub enum Atom<S: Stage> {
    Local(S::Use),
    Const(ConstId),
    Load(Load),
    Nil,
    Bool(bool),
    Ctor { variant: VariantRef, fields: Vec<S::Use> },
    Update { base: S::Use, variant: VariantRef, sets: Vec<(u16, S::Use)> },
    PrimOp { op: PrimOp, args: Vec<S::Use> },
    Intrinsic { intrinsic: Intrinsic, args: Vec<S::Use> },
    Closure { func_idx: FuncIdx, captures: Vec<S::Use> },
    Call { callee: Callee<S>, args: Vec<S::Use> },
}

pub enum Callee<S: Stage> { Known(FuncIdx), Self_, Local(S::Use) }
```

A body is `Raw` until `rc`, the last pass, has stated every count in it, and `Counted` after. An operand of a raw body is a `LocalId`, and there is no `Drop` or `Open` in one, because nothing makes its `Rc` (`Infallible`). A pass over raw bodies says so with `match *rc {}`. An operand of a counted body is a `Use`, which says what becomes of the frame's reference to it ("Counts" below). `Program` holds counted bodies only.

`Update` is `base`, a `variant`, with other values at the fields in `sets`. It is what a record update `R(..base, f: x)` becomes when holding `base` until `x` is computed cannot be seen and the variant of `base` is known (`scarlet_lower/src/update.rs`). Any other record update reads each field it keeps, straight after the base, and makes a new `Ctor`.

`Join` is the one place control comes together. `body` runs, and a `Jump` in it to `id` gives `params` their values and goes on with `cont`. `cont` reads what was bound before the join, sees nothing bound in `body`, and cannot jump to `id`, so every jump goes forward and there are no loops. What is done for several ways at once is a `Join`:

- A branch whose value is used further on is the body of one with a parameter, and each of its ends jumps with the value. `x = if c { 1 } else { y }` is

```
join j0(%3:0) after
  if %0
    let %2:0 = c0
    jump j0(%2)
  else
    jump j0(%1)
```

  and what comes next is the continuation, which the printer puts level with the join, because it runs next.
- What a `match` goes on with where nothing in front has fitted is the continuation of a join with no parameters, when several ways lead there.
- The body of an arm that several ways through the tree lead to is the continuation of one that takes the names the body reads, so it is lowered once.

A `Switch` goes to the arm that has the value's key, and to the default when none has. One with no default has an arm for every value there can be, because the checker saw to it that a match is exhaustive. Where a way through a tree is one no value takes, it ends in `NoArm`, which stops the run. No value's fields are read by a `Switch`: a field is a `Let` of a `Field`, on the ways that use it. `Open` reads fields out of a cell that is known to be the `whole` it names, a constructor or a tuple of so many elements, and gives the cell up, all in one. A field it does not name is given up with the cell.

A `Probe` asks for something that may not be there: an element of an array, a slice of one, an array with another element or with two changed over, some of the elements of an array of some length, or what a map has for a key. Where it is there, `binds` has a place for each value that the op finds, and `hit` runs. Where it is not, `miss` runs, with nothing bound and every operand as it was. A place may be none, for a value that nothing reads, and then that value is not found. `ArraySet` always has its place: where nothing reads the array that it would give, `rc` makes it an `ArrayGet` that finds nothing, which asks only whether the array has the index. So `scarlet dis` shows `probe ArrayGet` for an `array::set` whose array is not used. `ArraySwap` is what `array::swap` is, and its hit is that the array has both indices. The result of `array::put(%0, %1, %2)` is

```
join j0(%4:0) after
  probe ArraySet(%0, %1, %2)
    | hit(%3:0) ->
      drop %1
      jump j0(%3)
    | miss ->
      drop %1, %2
      jump j0(%0)
```

Nothing else makes one of these operations: they are no `PrimOp`s, and a backend refuses an `Intrinsic` of their names. Another partial built-in is one more `ProbeOp`.

`ArrayUncons` and `ArraySplit` are what an array pattern is, and find several values. `ArrayUncons` is for `[h, ..t]`, and has a place for the first element and one for the array of the others. `ArraySplit` is for every other pattern, and for an array that has `len` elements, or `len` or more when it may have `more`. Its places are for the elements from `from` on, and, when there may be more, the last is for the array of what is behind the first `len`. A miss is an array of another length. One that cannot miss, because the length is known, has `NoArm` for its miss. `array::fold` is

```
probe ArrayUncons(%0)
  | hit(%3:2, %4:1) ->
    let %5:3 = call copy %2(%1, %3)
    tail call self(%4, %5, %2)
  | miss ->
    drop %0, %2
    ret %1
```

`CoreExpr::always_reached` gives the joins that every way through their body comes to. A value's join is one, unless a branch stops the run everywhere. What comes before such a join can be moved past it, and what is live after it is live all through its body.

The end of a spine is a `Ret` of a local, a `RetParts`, a `TailCall`, a `Jump` or a branch, so a constructor in tail position is a `Let` like any other. `SetGlobal` puts a value in a module-level slot, only in a toplevel and once for each slot. The slot has a reference of its own. Each local is bound in one place and each join declared in one.

Every operand names a local, every intermediate value is bound by a `Let`, and every bind has a type. A type is an `RTy`, an index into `Program::pool`, and `ResolvedPool::repr` says whether its values can be heap cells (`Repr`): a Float and a type whose constructors have no fields are a `Word`, and every other type is `Counted`. The compiler gives each named type its `Repr` when it gives it a `TypeId`, so no type in the pool is without one. A function's name travels next to it on `LoweredFn`, not on `CoreFn`.

The plan also gave each bind a `region` (frame, process or immortal) for mode inference and an `alias` (unique or shared) for Perceus. Neither was built. What `rc` decides is in the IR instead, as the `Pass` of each operand and as `Drop` and `Open` nodes.

## Pipeline

1. **`lower`** (`crates/scarlet_lower/src/lower.rs`). This walks the elaborator's typed IR and builds ANF. Each subexpression becomes a `Let`, so the evaluation order that was implicit in the tree becomes explicit `Let` nesting. A `match` becomes a decision tree first ("Matches" below). The plan had `lower` walk the typechecked AST and resolve each type through the inference engine. `docs/typed-ir-spec.md` explains why it takes the typed IR instead, with every type already resolved.
2. **`immediates::rewrite`** turns the prelude's `True`, `False` and `Nil` constructors into `Atom::Bool` and `Atom::Nil`, and a `match` on a Bool into an `If`. This pass wasn't in the plan.
3. **`simplify`** (`crates/scarlet_lower/src/simplify.rs`) takes out of one function what it need not do ("Simplifying" below), puts other functions in the places of calls of them ("Inlining" below), makes a copy of a function that calls itself for a lambda that it is handed ("Clones" below), puts the turns of a loop over an array that is written out where the loop is called ("Unrolled loops" below), and splits a function that calls itself and goes on ("Splits" below). Last, a cell that one way on from a branch updates and others read is made in each (`sink.rs`), what a case has told is not asked again behind a join (`told.rs`), what puts an Int behind a binary is made one operation (`append.rs`), and a cell that one way on from a branch reads is made there (`sink.rs`). Every function is lowered before the first is simplified.
4. **`handed`** (`crates/scarlet_lower/src/handed.rs`) gives some functions that go round with a record a worker that takes its fields ("Fields" below), and `simplify` goes over those that changed once more. This pass wasn't in the plan.
5. **`tail_args::schedule`** computes the arguments of each tail call in the order that lets each take the place of the parameter it replaces. It moves only constants and Int and Float operations. This pass wasn't in the plan.
6. **`unbox`** (`crates/scarlet_lower/src/unbox.rs`) gives some functions that build a tuple a worker ("Parts" below). This pass wasn't in the plan.
7. **`rc::count`** (`crates/scarlet_lower/src/rc.rs`) states every count, and turns a raw body into a counted one ("Counts" below). It is what is left of Perceus, which the plan had here under that name.
8. **`verify`** (`crates/scarlet_ir/src/core_ir/verify.rs`) checks the counts of the whole program where it is loaded, whoever made it, and the VM takes nothing else ("Counts" below).
9. **The VM** loads the result and turns each function into register instructions once, when the program loads. The plan had an `emit` step to stack bytecode here instead.

Later passes can slot in between `lower` and the backend: mode inference to set regions, and so on.

## Parts

A function gives back one value (`Results::One`) or the parts of a tuple by themselves (`Results::Parts`, of two to `MAX_PARTS`, which is eight). One of the second kind is a worker. `unbox` makes one for a function whose every way out returns a tuple that it builds, returns what a call of a function with a worker gives, or goes on as itself or as another such function, and that reads no closure. A tuple that it returns is read by nothing else there but reads of its parts, or a caller that keeps the tuple whole would build it again. It makes it only where some call takes the tuple apart, that is where nothing reads what the call gave but reads of its fields, or where the worker of another goes on as it, and only when the caller holds each part as the same kind (`Repr`) as the worker does. The worker is a copy of the function's body with each such return a `RetParts` of the tuple's parts, each call whose value is returned a `LetParts` of the other's worker, and each tail call going to the other's worker. The function keeps its index and its own body, so a closure, a call through a value, a call that keeps the tuple whole and a tail call from a function with no worker cost what they did. A call that takes the tuple apart, in any body, is a `LetParts` of the worker, and each read of a field of the tuple is the part. In a worker a call of itself is `LetParts` with `Callee::Self_`; in the function's own body it names the worker.

A `LetParts` binds each part as the frame's own, as a `Let` of a call binds its value, and a `RetParts` keeps each of its operands, as a `Ret` keeps its one. The checker refuses a call that takes back other values than its callee gives, as one value or as so many parts of each `Repr`, a return of other values than the function gives, a tail call between functions that give back different things, a closure of a worker, parts whose kinds (`Repr`) and number are not those of the function's `ret_ty`, and a `RetParts` operand of another kind than its part.

## Fields

A function that goes round with a record makes a record for each turn, and the next turn takes it apart. `handed` gives such a function a worker, which is a copy of it that takes the record's fields, behind its other parameters, in the place of the record. In the worker a read of a field is the parameter, an update is a constructor of what is kept and what is set, and a return of the record makes it. A call that makes the record just to hand it over goes to the worker with the fields, and the simplifier then leaves out the record. Where another way updates that record, it makes its own out of the fields.

- **Which functions.** One that comes back to itself, by its own calls or through others, that reads no closure and has no more than 300 nodes. It may read the record's fields, match on it, update it, hand it to itself in the same place and return it, and nothing else. The record has two to four fields, there are no more than six arguments with them, its type has no other constructor and nobody can tell when it ends (`quiet.rs`). The type of each field is what some read of it or some constructor in the program has for it. The first such parameter that a call makes a record for is the one.
- **Which calls.** One by name, in the same module, whose argument is a constructor or an update that nothing else reads whole. The argument may also come out of a join, when each way to the join makes it like that or gets it from a call of one of these functions, and at least one makes it. A record from anywhere else may be held by something else, and then taking it apart is dearer than handing it on. At least one such call has to be in the recursion. A call from anywhere else is changed only in a function of no more than 80 nodes, because a long one takes long to simplify once more. Every other call goes to the function, which keeps its index and its own body.
- **Where a recursion hands the record from call to call**, as `walk(right, walk(left, s))` does, only a constructor counts, and not an update. The update is made in place and makes no cell, where a worker would make one for each call that comes back. A recursion is taken for one of those when a call in it that goes on gives a value whose type is or names the record's. A worker has nothing to update in place, so in it an update counts too.
- **No frame is wider.** Neither the parameter in the function nor what a call hands over is read behind a call that goes on, so the fields are held over none where the record was. A callee's frame starts behind the last register that its caller needs, so the fields may not push up what else is held either. The other parameters have the first registers. So a call that goes on and may come back to its function holds those and nothing else, and it is not in the body of a join that returns behind it, because such a frame may hold an Int for another way to the join. This is asked of each such call in the function, and of each in the recursion that hands over the fields.
- **What a stop says.** A worker has the name of its function, and it is made when everything that is put in other functions is there. So a trace and `internal::stack_depth` say what they said.
- **What is lent.** The function calls its worker where it called itself, and still counts as one that calls itself (`borrow.rs`).

The workers are behind all other functions, as the clones and the rests are, and nothing makes a closure of one. `scarlet dis` prints `; fn#0 main.go that is handed the fields of a record` in front of it (`LoweredFn::origin`).

## Counts

A frame holds one reference to each value that may be a heap cell, from where the value is bound. A value whose type is a `Repr::Word` is never counted, and neither is one that a `Switch` found to be a constructor with no fields, in that case. Everything else is, whatever its type: an Int, a String and a value whose type is a variable too.

`rc` goes over a function once, from its end to its start, with what is live at each point.

- What an operand's place does with the value is in one table, `Takes`, which is `Looks`, `Shares` or `Keeps` (`crates/scarlet_ir/src/core_ir/sig.rs` for primitive operations, probes and built-ins, and `Atom::for_each_use` for the rest). A constructor's field, a closure's capture, an update's base and what it sets, an argument, a callee, what is returned, what a jump passes and what a global is set to are kept. So is the first part of a join of strings or of binaries, whatever the number of its parts, because the others may go behind it in its cell.
- An operand that reads its local last is given. Any other is lent to a place that only looks at it, and copied for a place that keeps it. Of the operands of one node that are one local only the last is given. A local with no cells is given wherever it is kept, because there is nothing to count.
- What nothing reads ends where it is bound, with a `Drop`. Where a `Switch`, an `If` or a `Probe` goes on in one of several ways, each starts with a `Drop` of what only the others read. The operand of a `Switch` or an `If` is lent, and so is one that a probe only looks at, so each way has a `Drop` of it when nothing there reads it again. What a probe keeps it takes on a hit, and on a miss it is as it was. A write that has become a test of its index (an `ArraySet` whose array nothing reads) has no item any more, so the item ends at its last read in front of it.
- A jump hands over its arguments and what its continuation owns. Everything else ends in front of it, so every jump to a join leaves the same.
- A return gives the value it returns, and a tail call what it passes. Everything else ends in front of them. `NoArm` stops the run, so nothing need end in front of it.
- A part that is read out of a value has a reference of its own, but for what is lent (below). Where a run of `Field` reads takes apart a value whose constructor a `Switch` around it has found, and the value ends there, the reads and its end are one `Open`. So are they where the value's type has no other constructor and says that its end cannot be seen (`quiet.rs`: it reaches no handle, no function and no type variable), and at least half of its fields are read (and at least nine where there are more than eight): a value that something else holds is dearer to take apart for less. A tuple is opened in the same way when its type cannot be seen to end (`Whole::Tuple` in the place of the constructor), but for more than half of its elements, and not when it has more than eight: what holds a tuple is often an array, which goes on holding it. Nor is it opened when it is a part of a value that is live behind the reads. The VM can read such a tuple and its parts with no count at all (`FieldLent`), because the value goes on holding them. What can be seen to end is not opened by its type, because an `Open` ends the value at the first read of the run, where the reads by themselves would end it at the last, and other values may end between.
- A value may be read in front of a line and for the last time behind it, as `s` is in `S(..s, v: set(s.v, i, x), n: s.n + 1)`. It would live past the line, so the write would copy `s.v`. `rc` moves such reads up to one in front (`Counter::gather`), over any `Let` that does not name the value and any `Join` that does not either and that every way through its body comes to, so the value ends there. What they read is held for as long as it was, because the value held it, and whatever else it held is given up sooner. That is done only where the value's type says that nobody can tell (`quiet.rs`), and only where there is something to gain: the reads become an `Open`, or a line that they go over may write to a part of the value. Nothing is moved over a `SetGlobal`. The last reads of a record may also stand behind an update of it, which then has to copy it. Up to three of those are moved to in front of the update, over anything but a call, so that the update is given the record and can write in it. Of the others one read is moved, which is held in the place of the value, so the frame holds no more across any line than it did. In a function that makes no call but in tail position up to three are moved: there is one frame of it at a time. And nothing is moved in a function of more than 200 locals, so that no function needs more registers than a frame has for it.
- An `Update` that is the last use of a record may be dearer than taking the record apart and making it again, when several fields are read in front of it too. `rc` then puts the reads where the first of them is, with a read of each field that is kept, and has a `Ctor` in the place of the `Update` (`Counter::made_again`). The reads are a run and become an `Open`. A price in machine instructions decides. It also counts a field that is set and whose old value is taken apart in front of the update: as long as the record holds that, it is taken apart as what something else holds. So the record goes first, and its reference to the old value is bound and dropped at once. It is done for a record of at most eight fields, of a type with no other constructor, that ends quietly, and over plain `Let`s that make no call, so no frame holds more over one. Each part of the new record has to end there: one that is also read behind it would be copied, and the VM has a short instruction only for a constructor that takes all of its fields. What is kept was in the record for all that time, and what is replaced ends sooner. The locals that it makes have a type that nothing is known of, because the pool of types is closed by then.
- A record may be read in front of a branch and be over on every way on from it, as `t` is in `match t.top { Disk(_, next) -> T(..t, top: next), Empty -> T(..t, errors: t.errors + 1) }`. The read counts `t.top`, and the branch then takes apart what the record holds too. `rc` takes such a record apart where it is first read (`Counter::ahead` in `rc/ahead.rs`). Each way has the fields in the place of its reads, and a `Ctor` in the place of its `Update`. A way may also have no use for the record, and then it gives the fields up where it starts. The rules are those of the point above: the record has at most eight fields and ends quietly, the reads stand in front of the branch with nothing but plain `Let`s in between, no call stands in front of where the record is over, and no part of the new one is also somewhere else. Every field is taken out, because the VM has a short instruction for that, and one that no way reads is dropped at once. It is done where one way gains, which is one that updates the record, or takes apart or cuts (`[x, ..rest]`) a field of it before the record is over, and where no way is dearer by the price. The one exception is a way out of a loop. It may be dearer by as much as a turn is cheaper, so a loop that goes round once never loses. A record that a way keeps whole is left alone, because that way would have to make it again.

A frame holds its parameters, so a caller that reads an argument again behind the call copies it, and the callee gives the copy up. A function that only looks at a parameter needs neither (`crates/scarlet_lower/src/borrow.rs`). A parameter *can be lent* when nothing in the body keeps it: it is in no place that `Takes` says keeps but the first of a join of strings or of binaries, it is not returned and no jump passes it, it goes to no function value, and every function that it is passed to can be lent it there. That is the greatest such set over the whole program, so a walk that calls itself can be lent what it walks. A join keeps its first part only so that the others may go behind it in its cell, and they never can where it is lent, because whoever lends it holds it too. In a version the join has a `copy` of it, and only looks at it. An Int cannot be lent, and neither can a parameter of a function that reads the closure it runs as. A `Repr::Word` is nothing to lend. Nor can a value be lent when a run of reads takes more than three of its fields, in a case that says which constructor it is: one `Open` takes them all out of a value that the frame holds, and of a lent one each is read by itself.

- A call lends an argument where the frame still holds the value behind the call, or where the value is lent to the frame itself, for each parameter that can be lent. A tail call can do the second alone, and once for each value, so it stays a jump. Every other argument is given or copied as before, to a callee that holds it. So nothing is held for longer because it can be lent: what a walk over a list frees as it goes, it still frees.
- The callee is then a *version* of the function (`LoweredFn::borrows`), which is the same raw body counted again. It comes behind every function and clone of the program, with the same name. `Borrows` says what it is a version of and which of its parameters are lent to it. A version is made where a call asks for it. It saves a share and a drop for each call and is a function more to compile and to load, so a frame that nothing is lent to asks only for one of a function that calls itself, nothing can be lent to a body of more than 80 nodes, and there are at most two versions of a function. When there are two, a call gets the one that is lent most of what it can lend, or the function itself. A closure is of the function itself, never of a version.
- In a version, a lent local is looked at and lent on, and copied where it is kept. It is not given, dropped or opened. A part that is read of it and that nothing keeps is lent with it, which the operand of the `Field` or `TupleField` says by `Pass::Part`. Any other part of it has a reference of its own, and so has an Int.

`scarlet dis` prints the mark of an operand only where it is not the usual one. That is a lend for what is looked at, and a give for what is kept, so `give %3` is the last read of a value that is looked at, `copy %3` is a value that is kept there and held here too, `lend %3` is an argument that is lent, and `part %3` is what a lent part is read of. It lists a version with what it is a version of and the parameters that are lent to it. A `Drop` of several locals is one line.

`verify` goes over a counted function once, forward, with a state for each local: owned, lent, ended, or not counted. It refuses

- a mark that its place does not take: a lend to a place that keeps, or a copy for one that looks;
- a local named where it is not bound, or after it has ended, and one given up that is not owned;
- anything owned that is left where a function returns or makes a tail call, or that is bound inside a join and left where a jump leaves it;
- jumps to one join that leave different values, and a jump to a join that is not around it;
- an `Open` as a constructor of what no case says is that one and whose type has others, as a tuple of what its type does not say is one of that length, or of fields that it has not, and a part read that its case or its tuple's type has not;
- a switch on a type's constructors that names one twice, or leaves one out and has no default;
- one that is lent to the frame and given, dropped or opened, a part read by `Pass::Part` of anything else, and a part of a `Repr::Word` read so;
- a call that lends what is not there behind it, lends for a parameter that the callee holds, or does not lend for one that is lent to it, and a tail call that lends one local twice;
- a version of no function, of another version, with other parameters or with none that are lent, one that reads a closure, and a closure of one;
- a call by name with another number of arguments than the function has, a closure of a function that is not there, and a global that is set twice or in a function.

It passes over a case that cannot be, because the cases around it have left its value no such constructor, which `rc` may have written drops in. What is left to walk is a list and what a branch changes is undone behind it, so it takes no stack and copies nothing. Two things that the plan for it asked are not asked. A field that is read of a value no case is of is not held against the value's type, because the simplifier may know the constructor of a value whose switch it took out, and the VM refuses a wrong read by itself. And a closure's number of captures is not in the IR.

The tests run it over every function of every program in the repository, over what `rc` makes of functions made at random, over every clone, and over what the loader makes of a function whose literals are cut in pieces. `rc/tests/ways.rs` in `scarlet_lower` goes through every way of a function one at a time, and the checker has to say the same of functions made at random and of each of those with one count changed. `scarlet_vm`'s `code/tests/mutants.rs` changes one count at a time in those of the repository and asks that each is refused ("Memory" in `docs/vm-design.md`), and `exec/tests/sig.rs` runs every primitive operation, probe and built-in, where it succeeds and where it fails, with each operand given and not, and holds what the VM did to each operand's count against `Takes`.

## Simplifying

A walk goes forward over a function's body with what is known at each point, and then back over it with what is read behind each point. There is one back first, and then at most five of each, and no more where a walk leaves nothing for the next. The body is a tree of lists while that goes on (`simplify/tree.rs`), so a walk takes no chain of boxes apart.

The walk forward (`simplify/forward.rs`, with what it knows in `simplify/known.rs`):

- **copy.** A local that is only another name for one is that one, when their types are the same as far as anything asks (`ResolvedPool::stands_for`): the same named type whatever its arguments, a tuple of as many elements, a function, or a type variable for the name, of which nothing is known. Where they are not, it stays a copy.
- **known part.** A field or an element of a value that is made in the function is what it was made of. A field that an update sets is what it was set to. One that the update keeps is what was read of its base before, and is never read of the base now, because the update may take the base over.
- **common.** A part read, a Float operation, an `ArrayLen`, a capture or a global (but for a toplevel's) that was worked out on the way here is not worked out again. An Int operation is not either where there is nothing between the two but what reads and computes (`Key::Int`). Over anything else it is worked out again, because a big Int is a cell, and a frame that held one over a call might be one of a great many. A comparison is worked out again too, because a branch on one that nothing else reads is one instruction, but not where its answer is known.
- **known variant, known bool.** A `Switch` or an `If` whose outcome is known goes on with that: the value was made here, is a constant, or a branch around this one has asked. A case that is found to be one that cannot be becomes a `NoArm`. Which constructors are left for a default is not worked out for a type of more than 64, and a case that a walk finds last may keep its body. A `Switch` with one way on is taken out where the way reads nothing of the value, because the VM asks nothing there, and a value that was kept up to it would be given up later than it was before.
- **known array.** In a turn of a loop that is unrolled ("Unrolled loops" below), the `ArrayUncons` of its array goes on with its hit, where the first element is known and the others are an array that is made of them, or with its miss when there is none. A pattern on any other array that is written out is asked as it was, so that a function is put where it was.
- **flipped.** An `If` on a `Not` is one on the Bool, with its arms changed over.
- **flattened.** Where a join only reads parts of a parameter, a jump that passes a tuple or a constructor made here goes to a join of its own, which takes those parts. What the join does is in that one only. A jump that passes anything else goes to the first join, which reads the parts and jumps on. No more than 16 parts are passed.
- **threaded.** Where a join starts with a branch on a parameter, a jump that passes a known Bool or constructor goes to what is done for it, which is a join of its own and takes the fields that it reads. An arm that does anything else with the value is not gone to. A join has at most four such ways past it, and none when it goes on with a `Switch` of more than 64 cases or is nested near 64 deep. A jump to a join that only jumps goes where that does, unless a branch goes straight to that join. What the join writes for the one it jumps to is written once then, and a jump there that each of them wrote for itself would cost a branch a jump over its next arm. One that gets past what the second join does goes on all the same.
- **moved.** A join whose one value is what the body of the next join branches on is moved in there, so that its jumps are seen to be ones that go past a branch. Where only constants are between a join and the branch on what it gives, they go in front of it, which the rule counts too. A default that a function is called with is one of these when the function has been inlined. Anything else in between, like `k = i * 2`, keeps the branch from being seen.
- **rebuilt.** A constructor or tuple of every part of another, read in the same branch, is that other. A part that is known, or was read in front of the branch, counts as read where the code reads it, as long as the other is made in the branch or for something besides its parts. Otherwise it would be made in front of the branch for nothing but this.
- **negated, folded.** A negative constant is a constant, and so is the sum or the difference of two Ints that are, when it fits 64 bits, and a comparison of them.
- **merged.** An update of a record that only it reads is made in that one's place: a constructor with other fields, or one update that sets the fields of both. Two updates are one only where nothing between them does more than read and compute, because what the first gives up is given up at the second. One sets at most 16 fields. A part is looked for through at most 16 updates.
- **bits.** The segments of a binary literal that are constants are one constant, up to 4,096 bits.

The walk back (`simplify/back.rs`):

- **dead.** A `Let` that nothing reads and that has no effect is left out, and so are a parameter that nothing reads and a join that nothing jumps to. An Int operation that nothing reads is kept, because a big one that finds no room stops the run. A cell that nothing reads is not made, so a run that would have had no room for it goes on. Leaving something out may leave something else with nothing that reads it, so where one walk back left anything out there is another behind the next walk forward, whatever that does.
- **one jump.** A join that one jump goes to is put where the jump is, as long as that nests no deeper than 64.

Nothing of the function is copied, so its code does not grow by more than a jump and its reads for each way into a join, but for what is inlined, the clones and what is told (below). `scarlet dis --stats` says how often each rule was used in each function (`LoweredFn::simplified`).

What a program can tell apart stays as it was, with two exceptions. It may make fewer cells and never makes more, which `internal::cells_made` says. And a value may be given up earlier than its last read in the source: in `Held(..h, conn: redial(h.port), port: h.port + 1)` the field is read once, before `redial`, so `h` and the connection it holds go there. Nothing is given up later. A value that a rule holds in a local for longer is one that something else in the frame held up to there, so nothing that was written in place is copied. A part that is taken out of what a value was made of, or read once for two, is held by the local up to where it was read, and the value that had it was held up to there before. A value that is not made again is held up to where it was made again, and each of its parts was held up to there. A function that would then hold more than 200 values at once, for which the VM would have to move values to its registers and back, is lowered again and left as it was.

A function runs fewer VM instructions or as many, but for two things that are known. A join that is put at the one jump to it is no more the last of its function, where it ran on into what is behind. The jump over the rest that it has then is one more on that way through. And a function that is split ("Splits" below) runs one `Enter` more when it is called from elsewhere and does not find its way out at once.

**What is told** (`told.rs`). Where the ways to a join part on a value and what is behind the join parts on it again, each way gets what is behind for itself, with names of its own, and the function is simplified once more. So each goes past a question that it knows the answer to. There, what a case says of an Int counts as well, and what there being no case for it says, as long as nobody can tell when anything ends that the other answers read. At most 48 nodes are behind such a join, and a function gets at most 128 more in all. One of more than 160 locals gets none. Nothing is copied that names a value whose end can be seen, because a way that goes past a question gives up sooner what only the other answers read. And nothing is copied that reads a part of a value which something outside the join reads a part of as well, because `rc` can move no read out of a branch, and the value would live longer. It is done when nothing more is inlined, so what is put where does not depend on it. The rule is counted as *told*.

A join may also be given a Bool, which some of the ways to it have as a constant and which is asked behind it, as `hit` is in `(x, hit) = if x > 500 { (500, True) } else if x < 0 { (0, True) } else { (x, False) }`. Then what is behind is there once for `True`, once for `False` and once for the ways that do not know, however many ways there are, each behind a join of its own that begins with the constant. It is done under the same rules, for what has at most 64 nodes.

**Cells made where they are read** (`sink.rs`). A constructor with fields, or a tuple, that stands in front of a branch and that one way on from it reads and no other is made in that way. So are the constants that nothing but such a cell reads. Between it and the branch may only be what has no effect, and none of that may read it, nor the branch. At most one of its parts may be kept for it alone, as that is held in the place of the cell, and nobody may be able to tell when any of its parts ends. At most 64 lines in front of a branch are looked at.

A cell that several ways on read is made in each of them, where one does nothing with it but update it (`sink::copy`). The function is simplified again, and the cell and its update become one. It is thrown away where they do not. Between the cell and the branch may be what may be there for a cell that is moved, and nobody may be able to tell when any of its parts ends. In the way that updates it no call may be in front of the update, as the cell's parts are held up to there. At most 12 cells of a function are looked at, and a cell is copied to at most four ways on, of at most 400 nodes each. So a function gets at most 36 nodes more, and is simplified once more.

**Ints put behind a binary** (`append.rs`). `<<a:binary, n:8>>` is a `BinaryFromInt` and a `BinaryConcatMany` of `a` and that. Where nothing else reads what the first makes, the two are one `BinaryAppendInt`.

`simplify/tests` holds each rule and what it must not do, runs functions made at random before and after each walk in an interpreter, and has the ownership checker go over every function of every program in the repository after each walk. The tests of matching run each match they make through the simplifier too.

## Inlining

As the walk forward meets a call it may put the body of what is called in the call's place (`simplify/copied.rs`), and walks that like the rest. So what the caller knows of the arguments is known in the body, and what the body makes is known behind it. `inline.rs` says what may be put where, from what `callgraph.rs` finds in all the functions as they were lowered: what names what, and the cycles of that, where naming is a call or the closure of a function.

| counted as | what is put there |
|---|---|
| inlined small | a function of at most 16 nodes, wherever it is called |
| inlined one call | a function that one call names and nothing else does, however large it is, where there is room for what it holds |
| inlined handed a lambda | a function of at most 60 nodes that is passed a closure that is made in the caller |
| inlined lambda | the function of a closure that is made in the caller, of at most 60 nodes, or 300 when it is handed to a loop, where the closure is called |
| inlined tests | the tests of a function that calls itself, where what comes behind them calls it ("Splits" below) |
| inlined in a ring | a function of at most 40 nodes, where one calls it that it calls too ("Splits" below) |
| inlined itself | what a function goes on as behind its tests, where that calls itself, when it grows by no more than 120 nodes ("Splits" below) |
| unrolled | a turn of a loop, where the array that the loop takes apart is written out in the caller ("Unrolled loops" below) |
| inlined lambda made once | the function of a closure that is made in one place and called in one place, however large it is, where there is room for what it holds and no copy of it is there already |
| called by name | nothing, but a closure that is made in the caller and holds nothing is called by its name |

A node is a line that does something or the end of a spine. A constant, a global, a copy and a `Join` are none. Nothing in a cycle is put anywhere, but for a lambda that is made once and called once, which nothing makes after that, for functions in a ring, which are in no cycle without those that stay, for a rest that is put in itself, which happens once, and for the turns of a loop, which each have one element less than the last. So the rules end. A function takes no more when it has 3,000 nodes, or 6,000 for a lambda, and what is put nests no deeper than 64.

A frame is as large as the most that is held anywhere in its function. So what is seldom come to should not make the frame of what is often called much larger. (When the limits here were chosen the VM went over a whole frame at each return, and every call started above the most that its caller held anywhere. Now a call keeps only what is needed behind it, so what a function holds elsewhere takes no stack in a deep recursion. The limits are as they were. They still keep functions within the registers that there are, and what a body holds across a call does count.) `simplify/held.rs` says how much a function holds and how much it holds across each call in it. A body may be put in the place of its one call as long as that and what it holds itself come to no more than 16 values more than the function held, when every run of the function comes to the call. Each branch around the call halves the 16, and one between eight arms halves it three times. A body is not put behind a branch in a function that is small and copied, either, when that would make it too large to be copied. And a function that with everything that was put in it holds more than 16 values and more than twice what it held is taken back: it is lowered again and simplified with no body of a one call that makes it hold more, and if that is still too much with nothing put in it.

`each` in `inline.rs` goes over the functions so that what one calls is simplified before it and is copied as that. What only one function names is left for that one, which is given it as it was lowered, after one walk back over it. Where it is not put there it is simplified from there, and the first walk back only looks (`walked_back`), because a second would leave out reads that the walk forward learns from. So a chain of functions that each call the next in one place is walked once, in the first. What a copy of a lambda still calls is gone over as any other function is. What was put in its one place, and what cannot run, is simplified by itself afterwards, because every function has a body in the table: the VM may be given a closure of it one day. No function's number changes.

`same_unit` is the one place that says whose code may go where: a module's in itself, and the standard library's anywhere. A call of another module of the user's stays a call, so a module's code depends on no other module but the standard library.

What keeps a program as it was:

- The arguments are locals already, and each stands where its parameter was, so nothing is worked out in another order. A call that the body ends in becomes a call that goes on, unless the call it is in was the last too. It is in the frame of the caller then, where the frame of the callee would have been replaced, so there are no more frames than there were.
- A body has an end at each `Ret`. They jump to a join with the rest of the caller, unless the body is one spine.
- A frame that calls a value last gives way to the frame of what it calls, and one that goes on is there until the call is over, with all its registers and whatever big Ints are still in them. What is called may come back to it, a great many times. So a body that calls a value last is put in front of something only where that value is known in the caller and is put there too, or holds nothing.
- A value that only the callee's frame held ends at its last read, as it did, because `rc` goes over the caller with the body in it. A big Int that an inlined body has worked out ends there too, when that read is an instruction on Ints, which has a mark for it ("Memory" in `docs/vm-design.md`). Where it is another, what is written to its register next gives it up, or the return of the caller, or a `Drop` (`Ends` in `code/moves.rs`, and "Memory" there). A turn of a loop leaves none behind.
- A type variable of the callee is what the call says it is (`ResolvedPool::instance`), as far as that says. One that it does not say stays a variable, of which nothing is known. Each variable of each module has a number of its own in the program (`Ids::rty`), so it is never taken for one of the caller's. A body gives its value as the type that the caller gives it.
- The closures that are made are as they were, with the same function's number and the same captures, so `==`, inspecting and the hash see no difference. One that is called where it is made and goes nowhere else is not made at all.
- A toplevel runs once, so nothing is put in one. It may call a clone. The slots of the module are set by then or are not, whether a function that reads one is called or is inlined in the function that calls it, because a function cannot set one.
- A function with a built-in that the VM does not run yet (`Intrinsic::runs`) stops the run when it is called, so it is put nowhere: what is in front of the call in the caller still happens.
- A function that would hold more than 200 values with what is put in it is simplified without. A level of a recursion may take more of the stack than it did, up to 16 registers or twice as many as before, because the limit above is the only one there is. It holds for every function, so a recursion that goes through a closure is no other case.

`LoweredFn::holds` says which functions a function has in it, through others too. `scarlet dis` prints that in front of it as `; inlined: fn#3 main.next`, because the code names none of them any more. A stop names the function that runs, which is the one they are in.

`simplify/tests/inlined.rs` holds each rule and what it must not do, and runs programs made at random in an interpreter before and after, with the same calls, the same values, and no more cells and no more frames than when each function is simplified by itself. The ownership checker goes over every function of every program in the repository after each walk, with what is put in it. The end to end tests of `scarlet_vm` run each program as it is and with its functions kept apart (`tests/common`, which puts each function in a cycle), so what a call does is tested as well as what is put in its place.

## Clones

A function that calls itself is not put anywhere as a whole, so a loop that is handed a lambda calls it as a value on every turn. Where the lambda is made in the caller, the caller calls a copy of the loop instead, a clone, which has the lambda in it (`specialise.rs`, called from the walk forward through `Host::turns` and `Host::clone_of` in `inline.rs`). `--stats` counts such a call as "called a clone".

- **Which parameters.** One that the function calls, and passes on as it is, in its place, whenever it calls itself. It may do nothing else with it (`Turns`). That is asked of the function when it has been simplified. A function that is a value in itself, or reads its own closure, has no clone.
- **Which lambdas.** One of at most 60 nodes as it was lowered that is in no cycle and whose function may be in the caller by `same_unit`. What is known of it is its function and, for each capture that is such a lambda, the same, six deep and no more than 64 in all (`Shape`). A chain of `compose(f, g)` is one deeper for each that is composed. It is three deep where somebody can tell when something ends that one of them captured or is called with (`quiet.rs`), in a clone, and in a function that stays without unrolled loops too ("Unrolled loops" below).
- **What the clone is.** The function with those parameters left out. It takes what the lambdas captured and is not known in their places, and makes the lambdas where it starts. Then it is simplified like any other function. The lambdas are put where they are called, nothing reads them any more, and they are left out.
- **What it is called.** `Key` is the module that asks for it, the function, and the parameters with their shapes, so two calls in a module that hand a function the same code share a clone. Two modules share none, also where all of it is the standard library's, and a function of another module of the user's has none. A clone is a part of the module that asks for it, and has nothing of any other in it but of the standard library.
- **A clone that is handed a lambda.** A clone that was made in the standard library, as `map::fold` makes one of `array::fold`, may be handed the lambda that was not known then. What is asked for is another clone of the function itself, for both, so a clone is made of what the program has and never of a clone. This is done once more and no further (`GENERATIONS`).
- **What is thrown away.** A clone that still makes one of its lambdas where it starts, which would be on every turn, or that would hold too much. Nothing but the simplifier can tell that, so what a function asks for is made straight behind it, and where one is thrown away all are and the function is lowered and simplified again. It may then ask for a clone that knows less: the lambdas three deep where they were deeper, and then the lambda alone, without what that captured (`ways`). A clone that would be too large is not made in the first place, and then that is asked for at once. What was not as it should be is not asked for again. What was thrown away with it is. The function may ask for any clone three times. The next three it may only ask for what was as it should be before. So however many lambdas are in no clone, they cost another none. The seventh time it may ask for nothing.
- **How large.** A clone starts with at most 300 nodes with its lambdas in it. All of them together start with no more nodes than the program has, or 2,000. A clone may hold up to 16 values, or twice what the function held. One of a function that goes on behind a call of itself may hold twice what the function held and no more, because there may be a great many frames of it. It takes at most 250 parameters.
- **What it is worth.** A function that goes on behind a call of itself passes itself, at each level, what its clone takes in the place of the lambda. Where that is more than the lambdas that are left out, each way through the function has to call them often enough: one call for each two values more, for each time it calls itself and goes on (`specialise::pays`). So `f(n) + sum(n - 1, f)` has a clone for a lambda that captured up to three, and a tree walk with one call and two of itself for up to two. One that calls the lambda on some ways only has a clone where that captured one or none. A loop passes what it has where it is, so any is worth it.

The functions that call themselves are simplified in front of what calls them, and so are the lambdas that are handed to them (`handed`), so that the clone has what those have in them. Such a lambda may come to have up to 300 nodes with what is put in it, and is copied all the same. It takes no function in the place of its one call that would make it larger than that.

The clones are functions like any other, behind all others in the table, so no function's number changes. Nothing makes a closure of one, so a function value, its hash and what it shows as are as they were. A clone is named for the function and its lambdas, `fold[fn]` or `fold[fn[double]]` where the lambda captured `double`, and `LoweredFn::origin` says of which functions. `scarlet dis` prints that in front of it, and lists it with its module.

What keeps a program as it was, beside what is said of inlining:

- What a lambda captured was held by the closure, and the closure by the loop until the turn that calls it no more. The clone takes it as a parameter, which dies at its last read, and the loop passed the closure on for at least as long as the clone passes that. The caller holds it in a local up to the call, where it held the closure, and no longer.
- The clone has types of its own. A type variable of the function is what the lambda says it is, as far as that says, and what is a variable of the lambda's is what the lambdas that it captured say. Only a local whose type is the variable changes.
- A clone is of the code of one function and one lambda, whatever the types are that they are called with, so the types are taken from those two and not from the call.
- `internal::stack_depth` is less by one in a lambda that a loop has in it, and fewer cells are made.

`simplify/tests/inlined/clones.rs` holds each rule, and the random programs of `simplify/tests/inlined/random.rs` have functions that call themselves and two lambdas. In the VM's tests each lambda is kept in a cycle too where functions are kept apart, so calls of values in loops are tested as before.

## Unrolled loops

`array::fold([a, b, c], 0, fn(s, x) s + x)` makes an array to take it apart again, an element a turn. Where the array is written out in the caller, the body of the loop is put in the place of the call, and as that comes to call the loop with the array of the other elements, once more (`unroll.rs`, `Host::turn` in `inline.rs`). The simplifier knows each first element, and behind the last that there is none. So nothing makes the array, and what each turn gives is known in the next. A fold that composes lambdas leaves one lambda, whose captures are all known, and a loop that this is handed to has a clone with all of them in it. `--stats` counts each turn as "unrolled".

- **Which loops.** One that only calls itself last, in one place, and does nothing with one of its parameters but to take the first element off it and to pass on the others in its place (`unroll::walk`). That is `array::fold`, `map`, `each`, `find`, `any`, `all` and `reverse`, and a loop of `[]` and `[h, ..t]` that a program writes itself. `array::filter` goes round in two places and is none. A clone is a loop like any other.
- **Which calls.** One that goes on. A loop that is called last takes the place of its caller's frame, and a trace says so. The array has at most eight elements, or four in a function that may be called again before it is done, where each frame would hold those that are left. Nothing else reads it.
- **Where.** In a function of the program, but not in the `main` that runs once, in a toplevel, in a clone or in a rest. A function is simplified without first, and with them when it turns out that there are some (`Has::held_back`). One that is copied where it is called, or that clones are made of, stays without, and they are unrolled where it is put. Any other counts as large as without them (`Has::counts_as`). So what is put where is as it would be.
- **How large.** All the turns of a loop, with the lambdas that it calls, are counted before the first is put there. Each turn notes the array of the elements that are left, and the turn that is handed that array was counted with the first (`Host::unrolling`). A loop that one of the turns comes to has an array of its own and is counted for itself. A function is given at most 200 nodes by loops, and a program no more than it has nodes itself, or 2,000. So loops in loops come to an end, whatever calls what.
- **Which lambdas.** One that the loop is handed and that calls something last which is not known here could not be put in front of what goes on ("Inlining" above), and would be made for a call. So the loop is called, and its clone has the lambda in it.
- **What ends.** The elements, and whatever else the loop is given, might end earlier: what the loop or its lambda never reads ends before the next of it is worked out. So nobody may be able to tell when any of that ends (`quiet.rs`). A lambda that is made in the caller ends as what it captured does. A function that the caller was handed itself may have captured anything, so a loop that is handed that is called. And values that end at one place do so in the order of their registers, so a function that comes to hold more than one value of which somebody can tell stays without (`is_loud`).
- **What a stop says.** A line of a turn is noted as one of the frame that the loop would have had, which is that of the clone where there would have been one (`Level`, in `LoweredFn::within`). So a trace and `internal::stack_depth` say what they said. A lambda that is put in a turn has no frame, as anywhere.

A function that comes to hold too much with a loop in it, or for a clone that has deep lambdas in it, is simplified again without both.

`simplify/tests/inlined/loops.rs` holds each rule, some of the random programs of `simplify/tests/inlined/random.rs` hand written-out arrays to such loops, and `scarlet_vm`'s `tests/unrolled.rs` runs such programs.

## Splits

A function that calls itself and goes on behind that (`f(n - 1) + f(n - 2)`) makes a call for each way out of the recursion, only to find that there is nothing to do. `split.rs` takes such a function apart when it has been simplified. What is left of the function is its *head*: its tests, and those of the ways on from them that give a value soon and call nothing, or only another function last. Each other way is a *rest*, a function of its own that the head calls last with what it reads. `inline.rs` puts the head in the place of each call of the function in the rests ("inlined tests"), so a rest calls rests and never the head. Before anything else is done with its rest, `fib` is

```
fn main.fib(%0)                        fn main.fib(%0)            ; a rest of it
  let %2 = IntLt(%0, 2)                  let %4 = IntSub(%0, 1)
  if %2                                  join j0(%5) after
    ret %0                                 if IntLt(%4, 2) jump j0(%4)
  else                                     else jump j0(call self(%4))
    tail call fn#2(%0)                   ...
```

- **Where the head goes.** Into the function's own rests and those functions that call it and that it calls (rings, below), and nowhere else. A caller outside lends to the function as before, and is no larger. It runs one `Enter` more.
- **Which functions.** One that starts with tests, at least one of which leads to a short way: at most 12 nodes. A test may be a call of another function. A loop is not split, and neither is one that calls a parameter, which clones are made of, that reads the closure it runs as, or that gives a tuple, which may have a worker. The heads in the rests of a function have at most 100 nodes together.
- **What a rest takes.** The values that it reads, at most three or as many as the function takes. A constant or a global is made again. Where a switch in the head has found the constructor of a value, the fields that the way starts by reading are read in the head. A way that reads one later cannot be a rest. Where more than two arms of one switch would be, one rest has them all, takes the value and asks again. An arm that no run comes to stays where it is.
- **A rest in itself.** A rest that calls itself and goes on is put in the places of those calls, one level deep, when it grows by no more than 120 nodes for that ("inlined itself"). What the copy calls it calls. So two levels of `fib` are one frame, with four calls behind two sums. A rest that ends as another function of its ring is not put in itself, because that call would be no jump there.
- **What ends.** None of this is done with a function that holds a value whose end can be seen (`quiet.rs`), be it a parameter or not. Such a value would end earlier: an argument that nothing reads ends before the next one is worked out, and not when all of them are there. Or it would end in another order, because two values that end at one place do so in the order of their numbers, which are others in the caller.
- **What a stop says.** A line that a frame of its own would have run is noted (`LoweredFn::within`), so a trace has a line for each level of the recursion and `internal::stack_depth` counts each.

Functions that call each other are a **ring**, when none of them is a value in another and they are no more than 16 (`Ring` in `callgraph.rs`). Those that call themselves stay calls, and so does one of each cycle that is left. Without those the others are in no cycle, so one of them can be put where another of the ring calls it and goes on. Each is gone over behind what it calls. A call that is last is a jump and stays one, because the frame is then that of what it calls, and a trace says so. What is put there still counts as a frame, as a head does.

The rests are behind all other functions, as the clones are, so no function's number changes, and nothing makes a closure of one. `scarlet dis` prints `; a rest of fn#0 main.fib` in front of it (`LoweredFn::origin`). `simplify/tests/inlined/rests.rs` holds each rule.

## Matches

`crates/scarlet_lower/src/matching.rs` makes a decision tree of a `match`, and `lower/arms.rs` writes the tree as Core IR. An arm is a row of checks, each of which is a place in the matched value and a pattern that it has to fit. The tree asks what the first row still has to know, and every row that asks it too is split by the answer, so nothing is asked twice on one way. This is the algorithm of Jules Jacobs' "How to compile pattern matching", which Gleam uses too. A place is read on the ways that use it and no other, and a name that only a guard or a body reads is read there. Where everything that is wanted of a constructor is wanted straight behind its test, its fields are read together, so that `rc` can make an `Open` of them.

A `match` on a `Probe` is the probe, whose arms are those of the tree's first `Switch`, and what a hit finds is where the tree would read the field. The `Option` or the `Result` is made only on a way that reads it whole, and a tree that does not begin with a switch on it is written over a value that is made. So it is when the value has a name that only the match straight after it reads. Any other use of a probe makes the value in both arms, which jump to a join or return (`lower/probes.rs`).

What a program can see of a match keeps its order. A guard runs when all the checks of its row hold, and the rows below are tried when it has failed. A size in a `<<>>` pattern is an expression of any kind, so what is behind it in its row waits until it has been read, unless the size is made of constants, which nothing can tell the reading of. An or-pattern that binds names tries each alternative with the rest of its row and the guard. One that binds none goes on with the first alternative that fits, so its row's guard and sizes run once. A row is never two rows with one guard or one size between them.

A row that does not ask what a question answers goes on in every branch of it, and that is what can make a tree grow without bound. Each match has an allowance for such copies, in proportion to its size. Once that is spent, the rows in front of the first one that would have to be copied are a tree by themselves, and the rest is the continuation of a join, which every way that fits none of them jumps to. So a tree is larger than the match by a factor at the most, but for one thing. An or-pattern that binds names, in a row with a guard or with a size that is not made of constants, tries each alternative with everything behind it. Where it is plain that only one alternative can fit, the first that does is the only one tried, as far as the allowance does not go. Otherwise the row is a row for each alternative, with no allowance, and several such or-patterns beside each other are a row for each combination. No match in this repository comes near its allowance.

An array's length is a question like any other, and the probe that asks it finds something for the first row that fits. Where nothing is left to ask for that row, it finds every element that the row names, and its tail when the array is the matched value itself. Where an element has to be asked of next, it finds that one alone, because the others are for nothing when it does not fit. Where nothing shorter is left and a row that takes anything longer comes next, the longer is asked for first, so a walk of `[]` and `[h, ..t]` is one `ArrayUncons` a turn and nothing at its end. Where several exact lengths are asked for, the length is read once (`ArrayLen`), and each is a test of that number. What else of an array is needed is found by another probe, where it is first needed, up to eight elements at a time once one has been found, so that a long pattern does not need a register for each of its elements at once. A tail that a field or an element has to be asked of first is taken by a probe of its own, once nothing is left to ask, and behind everything else that the arm names.

A guard, or a size that is not made of constants, may fail, and then the rows behind it may read the array again. A tail that the guard does not read is then taken where it has held. Where nothing reads the array again it is taken in front of the guard, so that the array, and what only it holds, is given up before the guard runs. A tail that waited is taken in front of a later guard once nothing else of the array is read. And where all that is asked of an array behind a guard is its length, that is read in front of it. What is read behind a guard is looked for in the next sixteen rows. Where there are more than that, they may ask for a length.

The tests hold the tree against an interpreter of the patterns as they are written (`matching/tests/oracle.rs`), over matches made at random, a third of them on a probe, and over every match of every program in the repository, and count the guards and sizes that run and what they are given.

## Constraints the plan set

- **Keep behaviour first.** `lower` and `emit` without Perceus had to reproduce the old bytecode's behaviour, with every test passing and `bench_typed` no slower than Phase 1. Only then would the Perceus pass go in.
- Phase 2's VM opcodes (`Op::Drop`, `Op::Reuse`, `is_unique`, `reuse_or_alloc` and the reuse path in `MakeEnum`) were the target, so they stayed. Phase 2's analysis in the AST compiler (`last_use`, `reuse_candidates`, `slot_tys` and the `Nop` holes) was deleted.
- Core is per function. A `CoreProgram` holds the functions and the module's toplevel.
- Core has a printer (`impl Display for CoreExpr`) for debugging and for golden tests (`crates/scarlet/tests/core_ir.rs`, which snapshots Core for a few programs).
- Once Perceus was on, `examples/bench_typed.sca` had to be no slower than Phase 1, and `dot_loop` had to show real reuse, with far fewer allocations than its two million. The second no longer holds, because nothing is reused in place.

## Prior art to read

Koka's `core/core.kk` and `backend/c/perceus.kk`, Lean's `Lean/Compiler/LCNF/*`, and Fig. 5 of the ICFP'22 frame-limited reuse paper, for where drops go.

## Out of scope

Mode inference (Phase 3), process arenas (Phase 4) and lowering to registers were left for later passes over the same IR. Core is what all of them build on.
