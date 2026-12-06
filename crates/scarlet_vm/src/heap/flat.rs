//! The cell of a short array: some slots, each of which holds a value, and behind
//! them one word that is none. [`crate::array`] says what that word is and which of
//! the slots are the array's.

use super::{
    CLASS_AND_COUNT, Cell, Class, DeadCell, Fault, Heap, Index, Kind, LEAST_WORDS, Make, STRIDE,
    class, scan, shelve, size, with_class, with_header,
};
use crate::value::Value;
use crate::word::low_u32;

const FLAT: Make = Make::of(Kind::ArrayFlat);

/// What a short array's header says in those bits when it has one holder.
const ALONE: u64 = with_class(1, Class::of(Kind::ArrayFlat));

/// The slots and the last word of a short array's cell, for its one holder to change.
pub(crate) struct Alone<'h> {
    pub(crate) slots: &'h mut [u64],
    pub(crate) last: &'h mut u64,
}

/// A slot of a short array's cell that has one holder, by where it is in the arena. It is that only
/// until something is made or freed.
#[derive(Clone, Copy)]
pub(crate) struct Slot(usize);

/// Some slots of a short array's cell: `n` of them from slot `at` on, and from the first on
/// past the last.
#[derive(Clone, Copy)]
pub(crate) struct Run {
    pub(crate) of: Cell,
    pub(crate) at: usize,
    pub(crate) n: usize,
}

/// Copy `from`, from `turn` on and then from its first on, to `to`.
#[inline(always)]
fn copy_turned<const N: usize>(from: &[u64; N], to: &mut [u64; N], turn: usize) {
    if turn != 0 {
        for (i, to) in to.iter_mut().enumerate() {
            if let Some(word) = from.get(turn.wrapping_add(i) & N.wrapping_sub(1)) {
                *to = *word;
            }
        }
        return;
    }
    // So few at a time go in registers. A copy of them all would be a call.
    let (strides, rest) = from.as_chunks::<STRIDE>();
    let (to_strides, to_rest) = to.as_chunks_mut::<STRIDE>();
    for (from, to) in strides.iter().zip(to_strides) {
        *to = *from;
    }
    let (fours, to_fours) = (rest.as_chunks::<4>().0, to_rest.as_chunks_mut::<4>().0);
    for (from, to) in fours.iter().zip(to_fours) {
        *to = *from;
    }
}

/// Put `Nil` in each of `to`, of which there are some times four.
// A loop of the same store would be a call.
#[inline(always)]
fn fill_nil<const N: usize>(to: &mut [u64; N]) {
    let nil = Value::NIL.bits();
    let mut fours = to.as_chunks_mut::<4>().0.iter_mut();
    let mut four = || {
        if let Some(four) = fours.next() {
            *four = [nil, nil, nil, nil];
        }
    };
    four();
    if N > 4 {
        four();
    }
    if N > 8 {
        four();
        four();
    }
}

/// How many slots a short array's cell has, which are as many as [`crate::array`] says.
#[derive(Clone, Copy)]
pub(crate) enum Slots {
    Four,
    Eight,
    Sixteen,
    ThirtyTwo,
}

impl Slots {
    const ALL: [Slots; 4] = [Slots::Four, Slots::Eight, Slots::Sixteen, Slots::ThirtyTwo];

    /// The header of a new cell with as many.
    #[inline(always)]
    fn header(self) -> u64 {
        let slots = match self {
            Slots::Four => 4,
            Slots::Eight => 8,
            Slots::Sixteen => 16,
            Slots::ThirtyTwo => 32usize,
        };
        FLAT.header(slots.wrapping_add(1))
    }
}

impl Heap {
    /// The slots and the last word of `cell`, when it is a short array's.
    #[inline(always)]
    pub(crate) fn flat(&self, cell: Cell) -> Option<(&[u64], u64)> {
        let (h, words) = self.arena.get(cell.index().at()..)?.split_first()?;
        if !class(*h).is(Kind::ArrayFlat) {
            return None;
        }
        let (slots, rest) = words.split_at_checked(scan(*h))?;
        Some((slots, *rest.first()?))
    }

    /// [`Self::flat`], when `cell` has one holder too.
    #[inline(always)]
    pub(crate) fn flat_alone(&mut self, cell: Cell) -> Option<Alone<'_>> {
        let (h, words) = self.arena.get_mut(cell.index().at()..)?.split_first_mut()?;
        if *h & CLASS_AND_COUNT != ALONE {
            return None;
        }
        let (slots, rest) = words.split_at_mut_checked(scan(*h))?;
        let last = rest.first_mut()?;
        Some(Alone { slots, last })
    }

    /// Slot `i` of `cell`, when it is a short array's, has the slot and has one holder.
    #[inline(always)]
    pub(crate) fn flat_slot_alone(&self, cell: Cell, i: usize) -> Option<Slot> {
        let at = cell.index().at();
        let h = *self.arena.get(at)?;
        let alone = h & CLASS_AND_COUNT == ALONE && i < scan(h);
        alone.then(|| Slot(at.wrapping_add(1).wrapping_add(i)))
    }

    /// Have each of two slots hold what the other does. They may be one.
    #[inline(always)]
    pub(crate) fn swap_slots(&mut self, Slot(a): Slot, Slot(b): Slot) {
        if let Ok([a, b]) = self.arena.get_disjoint_mut([a, b]) {
            std::mem::swap(a, b);
        }
    }

    /// A new cell of `slots` slots, the first of which hold `values` and their
    /// references, and the others `Nil`, with `last` behind them, in the space of a
    /// freed one. It is `None` when there is none of the size, and `values` has then
    /// been asked for nothing.
    #[inline(always)]
    pub(crate) fn flat_in_freed(
        &mut self,
        slots: usize,
        values: impl Iterator<Item = Value>,
        last: u64,
    ) -> Option<Cell> {
        let (cell, words) = self.freed(FLAT, slots.wrapping_add(1))?;
        let (behind, words) = words.split_last_mut()?;
        *behind = last;
        let mut left = words.iter_mut();
        for (v, word) in values.zip(left.by_ref()) {
            *word = v.bits();
        }
        for word in left {
            *word = Value::NIL.bits();
        }
        Some(cell)
    }

    /// A new cell of `words`, the last of which is behind the slots, in the space of a freed one.
    #[inline(always)]
    pub(crate) fn flat_with<const W: usize>(&mut self, words: [u64; W]) -> Option<Cell> {
        let (cell, to) = self.freed(FLAT, W)?;
        *to.first_chunk_mut()? = words;
        Some(cell)
    }

    /// A new cell of `W` words: `x` and its reference in its first slot, `Nil` in the others, and `last`
    /// behind them. It is in the space of a freed one.
    #[inline(always)]
    pub(crate) fn flat_of_one<const W: usize>(&mut self, x: Value, last: u64) -> Option<Cell> {
        let (cell, to) = self.freed(FLAT, W)?;
        let to: &mut [u64; W] = to.first_chunk_mut()?;
        let (behind, slots) = to.split_last_mut()?;
        *behind = last;
        let nil = Value::NIL.bits();
        // As in `fill_nil`, a loop of one store would be a call.
        for four in slots.as_chunks_mut::<4>().0 {
            *four = [nil, nil, nil, nil];
        }
        *slots.first_mut()? = x.bits();
        Some(cell)
    }

    /// The same of values, at the arena's end. One that is refused has asked `values` for nothing.
    #[inline(always)]
    pub(crate) fn flat_at_end(
        &mut self,
        slots: usize,
        values: impl Iterator<Item = Value>,
        last: u64,
    ) -> Result<Cell, Fault> {
        let n = slots.saturating_add(1);
        let at = self.room(n.saturating_add(1))?;
        let index = Index::new(at).ok_or(Fault::Full)?;
        self.arena.push(FLAT.header(n));
        self.arena.extend(values.take(slots).map(Value::bits));
        self.arena.resize(at.saturating_add(n), Value::NIL.bits());
        self.arena.push(last);
        self.made = self.made.wrapping_add(1);
        Ok(Cell::new(index, 0))
    }

    /// The same wherever there is room.
    #[inline(always)]
    pub(crate) fn flat_of(
        &mut self,
        slots: usize,
        values: &[Value],
        last: u64,
    ) -> Result<Cell, Fault> {
        match self.flat_in_freed(slots, values.iter().copied(), last) {
            Some(cell) => Ok(cell),
            None => self.flat_of_at_end(slots, values, last),
        }
    }

    #[inline(never)]
    fn flat_of_at_end(&mut self, slots: usize, values: &[Value], last: u64) -> Result<Cell, Fault> {
        self.flat_at_end(slots, values.iter().copied(), last)
    }

    /// A new cell of `slots` slots. From slot `at` on they hold `before`, whose references
    /// pass to it, then what `run` holds, and then `after` and their references. The others
    /// are `Nil`, and `last` is behind them. The caller gives the references of what `run`
    /// holds. There are slots for all of it behind `at`.
    #[inline(always)]
    pub(crate) fn flat_beside(
        &mut self,
        (before, run, after): (&[Value], Run, &[Value]),
        (slots, at): (usize, usize),
        last: u64,
    ) -> Result<Cell, Fault> {
        let new = self.blank(FLAT, slots.wrapping_add(1))?;
        let put = at.wrapping_add(before.len());
        self.copy_run(run, new, put);
        if let Some((behind, words)) = self.data_mut(new).split_last_mut() {
            *behind = last;
            let (room, words) = words.split_at_mut_checked(at).unwrap_or_default();
            room.fill(Value::NIL.bits());
            for (word, v) in words.iter_mut().zip(before) {
                *word = v.bits();
            }
            let end = before.len().wrapping_add(run.n);
            let mut left = words.iter_mut().skip(end);
            for (v, word) in after.iter().zip(left.by_ref()) {
                *word = v.bits();
            }
            for word in left {
                *word = Value::NIL.bits();
            }
        }
        Ok(new)
    }

    /// The same of what two runs hold, one after the other.
    #[inline(always)]
    pub(crate) fn flat_joined(
        &mut self,
        [a, b]: [Run; 2],
        slots: usize,
        last: u64,
    ) -> Result<Cell, Fault> {
        let new = self.blank(FLAT, slots.wrapping_add(1))?;
        self.copy_run(a, new, 0);
        self.copy_run(b, new, a.n);
        if let Some((behind, words)) = self.data_mut(new).split_last_mut() {
            *behind = last;
            for word in words.iter_mut().skip(a.n.wrapping_add(b.n)) {
                *word = Value::NIL.bits();
            }
        }
        Ok(new)
    }

    /// How many slots the short array's cell `cell` has.
    #[inline(always)]
    pub(crate) fn flat_slots(&self, cell: Cell) -> Option<Slots> {
        let h = self.header(cell.index()) >> 32;
        Slots::ALL
            .into_iter()
            .find(|slots| h == slots.header() >> 32)
    }

    /// The `W` words after the header of the short array's cell `cell`, which has as many.
    #[inline(always)]
    pub(crate) fn flat_words<const W: usize>(&self, cell: Cell) -> Option<&[u64; W]> {
        let (_, words) = self.arena.get(with_header::<W>(cell))?.split_first()?;
        words.first_chunk()
    }

    /// Whether there is the space of a freed cell for one of `W` words after its header.
    #[inline(always)]
    pub(crate) fn flat_freed<const W: usize>(&self) -> bool {
        let head = self.free.get(W.wrapping_add(1));
        head.is_some_and(|head| *head != 0)
    }

    /// A new cell with what the `N` slots of the short array's cell `cell` hold, from slot `turn` on and
    /// then from the first on, and so of `W` words, in the space of a freed one. The caller writes the last
    /// word, and gives the references of what they hold. It is `None` when there is no such space, and
    /// nothing has then changed.
    #[inline(always)]
    pub(crate) fn flat_twin<const N: usize, const W: usize>(
        &mut self,
        cell: Cell,
        turn: usize,
    ) -> Option<(Cell, &mut [u64; W])> {
        let (new, from, to) = self.flat_apart::<N, W>(cell)?;
        copy_turned(from, to.first_chunk_mut()?, turn);
        Some((new, to))
    }

    /// A new cell of twice as many slots, and so of `W` words. What [`Self::flat_twin`] puts in its slots
    /// is in the first `N` of them or in the `second`, and the others are `Nil`.
    #[inline(always)]
    pub(crate) fn flat_doubled<const N: usize, const W: usize>(
        &mut self,
        cell: Cell,
        turn: usize,
        second: bool,
    ) -> Option<(Cell, &mut [u64; W])> {
        let (new, from, to) = self.flat_apart::<N, W>(cell)?;
        let (a, rest) = to.split_first_chunk_mut::<N>()?;
        let b = rest.first_chunk_mut::<N>()?;
        let (room, put) = if second { (a, b) } else { (b, a) };
        copy_turned(from, put, turn);
        fill_nil(room);
        Some((new, to))
    }

    /// A new cell of `W` words behind its header, in the space of a freed one, for the caller to
    /// write, and the first `N` words of the cell `of`.
    #[inline(always)]
    fn flat_apart<const N: usize, const W: usize>(
        &mut self,
        of: Cell,
    ) -> Option<(Cell, &[u64; N], &mut [u64; W])> {
        let head = self
            .free
            .get_mut(W.wrapping_add(1))
            .filter(|head| **head != 0)?;
        let new = Cell::new(Index(*head), 0);
        let places = [with_header::<N>(of), with_header::<W>(new)];
        let [from, to] = self.arena.get_disjoint_mut(places).ok()?;
        let (_, from) = from.split_first()?;
        let (h, to) = to.split_first_mut()?;
        let (from, to) = (from.first_chunk()?, to.first_chunk_mut()?);
        // What is on the free list behind it is in its first word.
        *head = low_u32(*to.first()?);
        *h = FLAT.header(W);
        self.made = self.made.wrapping_add(1);
        Some((new, from, to))
    }

    /// Free the short array's cell `cell` of `W` words, whose one holder has moved what it held
    /// somewhere else. There is a free list for its size, because there is one for a longer cell.
    #[inline(always)]
    pub(crate) fn shelve_flat<const W: usize>(&mut self, cell: Cell) {
        let (index, space) = (cell.index(), W.wrapping_add(1));
        let words = index.at()..index.at().wrapping_add(LEAST_WORDS);
        if let Some(head) = self.free.get_mut(space)
            && let Some([h, next]) = self.arena.get_mut(words)
        {
            shelve(head, h, next, index, space);
        }
    }

    /// Free `cell`, when it is a short array's, its one holder has moved what it held somewhere else, and
    /// there is a free list for its size. Whether it did.
    #[inline(always)]
    pub(crate) fn free_flat(&mut self, cell: Cell) -> bool {
        let index = cell.index();
        let words = index.at()..index.at().wrapping_add(LEAST_WORDS);
        if let Some([h, next]) = self.arena.get_mut(words)
            && *h & CLASS_AND_COUNT == ALONE
            && let Some(head) = self.free.get_mut(size(*h))
        {
            let space = size(*h);
            shelve(head, h, next, index, space);
            return true;
        }
        false
    }

    /// Add a reference to what each slot of the short array's cell `cell` holds. Whether none of it
    /// is freed.
    #[inline(never)]
    pub(crate) fn share_flat(&mut self, cell: Cell) -> bool {
        let mut at = cell.index().at().wrapping_add(1);
        let end = at.wrapping_add(scan(self.header(cell.index())));
        let mut counted = true;
        // There are four slots at the least, and always so many times four.
        while let Some(words) = self.arena.get(at..end).and_then(|w| w.first_chunk()) {
            let words: [u64; 4] = *words;
            for w in words {
                if let Some(held) = Value::from_bits(w).as_cell() {
                    counted &= self.count_up(held);
                }
            }
            at = at.wrapping_add(words.len());
        }
        counted || self.none_freed(cell)
    }

    /// The end of a [`Self::share_flat`] where something is not counted.
    #[cold]
    #[inline(never)]
    fn none_freed(&self, cell: Cell) -> bool {
        let slots = self.flat(cell).map_or(&[][..], |(slots, _)| slots);
        !slots.iter().any(|w| self.is_freed(*w))
    }

    /// Copy what `run` holds to the slots of `new` from `put` on.
    #[inline(always)]
    fn copy_run(&mut self, run: Run, new: Cell, put: usize) {
        // Up to the cell's last slot, and the rest from the first one on.
        let slots = scan(self.header(run.of.index()));
        let near = run.n.min(slots.wrapping_sub(run.at));
        self.copy_words(run.of, run.at..run.at.wrapping_add(near), new, put);
        if near < run.n {
            let far = run.n.wrapping_sub(near);
            self.copy_words(run.of, 0..far, new, put.wrapping_add(near));
        }
    }

    /// Add a reference to what each of `slots` of a short array's cell holds.
    #[inline(always)]
    pub(crate) fn share_slots(
        &mut self,
        cell: Cell,
        slots: std::ops::Range<usize>,
    ) -> Result<(), DeadCell> {
        let first = cell.index().at().wrapping_add(1);
        let mut at = first.wrapping_add(slots.start);
        let end = first.wrapping_add(slots.end);
        // A share may write anywhere in the arena, so each lookup has to be made again
        // after it. A stride is copied out to make fewer.
        while let Some(words) = self.arena.get(at..end).and_then(|w| w.first_chunk()) {
            let words: [u64; STRIDE] = *words;
            for w in words {
                self.own(Value::from_bits(w))?;
            }
            at = at.wrapping_add(STRIDE);
        }
        while at < end
            && let Some(w) = self.arena.get(at)
        {
            self.own(Value::from_bits(*w))?;
            at = at.wrapping_add(1);
        }
        Ok(())
    }

    /// Add a reference to each of `values`, or at a freed cell to none of them.
    #[inline(always)]
    pub(crate) fn share_each(&mut self, values: &[Value]) -> Result<(), DeadCell> {
        for (n, v) in values.iter().enumerate() {
            if let Some(cell) = v.as_cell()
                && let Err(dead) = self.share(cell)
            {
                self.unshare_each(values.get(..n).unwrap_or_default());
                return Err(dead);
            }
        }
        Ok(())
    }

    /// Take back the references [`Self::share_each`] added.
    #[cold]
    #[inline(never)]
    pub(crate) fn unshare_each(&mut self, values: &[Value]) {
        for v in values {
            self.count_down(&[v.bits()]);
        }
    }
}
