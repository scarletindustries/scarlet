use super::*;
use crate::code::On;
use crate::heap::Cell;

fn nil_stack(len: usize) -> Vec<Value> {
    vec![Value::NIL; len]
}

fn int(n: i64) -> Value {
    Value::int(n).expect("small")
}

fn tuple(heap: &mut Heap) -> Cell {
    heap.tuple(&[Value::NIL]).expect("room")
}

/// A link gives back each of the three things it was made of, whatever the
/// other two are, and its word is never a cell's.
#[test]
fn a_link_holds_three_things_and_is_no_cell() {
    let last = Link::PLACES as usize - 1;
    let ends = [0, 1, 255, last - 1, last];
    for pc in ends {
        for own in [0u16, 2, 3, 255, 256, u16::MAX] {
            for dst in [0u8, 2, 127, 128, 255] {
                let back = Back::new(Room(own), Dst(Reg(dst)));
                assert_eq!((back.own(), back.dst()), (Room(own), Dst(Reg(dst))));
                let link = Link::new(pc, back);
                assert_eq!((link.pc(), link.back()), (pc, back));
                assert_eq!(link.below(), u32::from(own));
                assert_eq!(link.dst(), Dst(Reg(dst)));
                let word = Value::from_bits(link.0);
                assert!(word.as_cell().is_none(), "{word:?}");
                assert!(matches!(word.view(), crate::value::View::Float(_)));
            }
        }
    }
}

/// The frame that called another is below it, as long as its calls say and at the call.
#[test]
fn a_frame_knows_the_call_that_made_it() {
    let mut stack = nil_stack(WINDOW * 2);
    let mut win = window(&mut stack, 0).expect("a window");
    win.start(Link::new(0, Back::new(Room(0), Dst(Reg(2)))));
    let mut win = window(&mut stack, 7).expect("a window");
    win.start(Link::new(41, Back::new(Room(7), Dst(Reg(2)))));
    let caller = super::caller(&stack, 7).expect("one");
    assert_eq!((caller.pc, caller.base, caller.own), (40, 0, Room(7)));
    assert!(super::caller(&stack, 0).is_none());
    assert!(super::caller(&stack, 9000).is_none());
    // A frame that says it is longer than what is below it.
    let mut win = window(&mut stack, 7).expect("a window");
    win.start(Link::new(41, Back::new(Room(8), Dst(Reg(2)))));
    assert!(super::caller(&stack, 7).is_none());
}

/// A window is there when all 256 of its registers are, and not one before.
#[test]
fn a_window_is_whole_or_not_there() {
    let mut stack = nil_stack(WINDOW + 3);
    for base in 0..=3 {
        assert!(window(&mut stack, base).is_some(), "{base}");
    }
    for base in [4, 255, 259, 260, u32::MAX - 255, u32::MAX] {
        assert!(window(&mut stack, base).is_none(), "{base}");
    }
    assert!(window(&mut nil_stack(WINDOW - 1), 0).is_none());
}

/// A register's number finds the same place whichever window it is named in,
/// and the last register there is.
#[test]
fn a_register_is_its_number_above_the_windows_start() {
    let mut stack = nil_stack(WINDOW + 10);
    let mut win = window(&mut stack, 10).expect("a window");
    for n in [0u8, 1, 2, 128, 255] {
        win.set(Reg(n), int(i64::from(n) + 1000));
        assert_eq!(win.get(Reg(n)).small_int(), Some(i64::from(n) + 1000));
    }
    assert_eq!(stack[10 + 255].small_int(), Some(1255));
    assert_eq!(stack[10].small_int(), Some(1000));
    assert!(stack[..10].iter().all(|v| v.bits() == Value::NIL.bits()));
}

/// A write stores and looks at nothing, one over what ends gives that up, a take leaves the count
/// as it is, and an argument that is not taken is left with one more holder.
#[test]
fn each_way_to_a_register_counts_what_it_does() {
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let mut win = window(&mut stack, 0).expect("a window");
    let r = Reg(2);
    let (a, b) = (tuple(heap), tuple(heap));
    win.put(Dst(r), Value::cell(a));
    let arg = |moved| Arg { reg: r, moved };
    let shared = win.pass(heap, arg(false)).map(Value::as_cell);
    assert_eq!((shared, heap.held_by(a)), (Ok(Some(a)), Some(2)));
    assert_eq!(heap.release(a), Ok(()));
    let moved = win.pass(heap, arg(true)).map(Value::as_cell);
    assert_eq!((moved, heap.held_by(a)), (Ok(Some(a)), Some(1)));
    win.hit(Hit(r), Value::cell(a));
    win.put(Dst(r), Value::cell(b));
    assert_eq!(heap.live(), 2, "the write gave nothing up");
    win.hit(Hit(r), Value::cell(a));
    assert_eq!(heap.live(), 2);
    assert_eq!(win.put_over(heap, r, Value::cell(b)), Ok(()));
    assert_eq!((heap.live(), heap.held_by(b)), (1, Some(1)));
    assert_eq!(win.take(Taken(r)).as_cell(), Some(b));
    assert_eq!(heap.held_by(b), Some(1));
    win.set(r, Value::cell(b));
    assert_eq!(win.drop(heap, Dead(r)), Ok(()));
    assert_eq!(heap.live(), 0);
    // What is no cell goes and comes the same, and stays where it is taken from.
    win.put(Dst(r), int(7));
    assert_eq!(win.take(Taken(r)).small_int(), Some(7));
    assert_eq!(win.get(r).small_int(), Some(7));
    assert_eq!(win.put_over(heap, r, int(8)), Ok(()));
    assert_eq!(win.drop(heap, Dead(r)), Ok(()));
    assert_eq!(win.get(r).small_int(), Some(8));
}

/// A field that says whether it is written over gives up what is there when it does, and
/// otherwise looks at nothing there.
#[test]
fn a_write_gives_up_what_it_says_it_is_over() {
    let reg = Reg(5);
    for over in [false, true] {
        for hit in [false, true] {
            let mut stack = nil_stack(WINDOW);
            let heap = &mut Heap::default();
            let mut win = window(&mut stack, 0).expect("a window");
            let mut put = |heap: &mut Heap, v| match hit {
                true => win.hit_any(heap, &AnyHit { reg, over }, v),
                false => win.put_any(heap, &AnyDst { reg, over }, v),
            };
            assert_eq!(put(heap, int(1)), Ok(()), "nothing is there");
            let old = tuple(heap);
            assert_eq!(put(heap, Value::cell(old)), Ok(()));
            assert_eq!(heap.held_by(old), Some(1));
            assert_eq!(put(heap, int(2)), Ok(()));
            assert_eq!(heap.live(), usize::from(!over));
            assert_eq!(win.get(reg).small_int(), Some(2));
        }
    }
    // What is freed already stops a write that gives it up, which has written all the same.
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let mut win = window(&mut stack, 0).expect("a window");
    let dead = tuple(heap);
    win.put(Dst(reg), Value::cell(dead));
    assert_eq!(heap.release(dead), Ok(()));
    assert_eq!(win.put_over(heap, reg, int(1)), Err(DeadCell));
    assert_eq!(win.get(reg).small_int(), Some(1));
}

/// An Int that ends is given up where the run goes on the way that its mark is for, and leaves no
/// cell then. A small one is not looked at.
#[test]
fn an_int_ends_where_its_mark_says() {
    let marks = [
        (None, [false, false]),
        (Some(On::Every), [true, true]),
        (Some(On::Next), [true, false]),
        (Some(On::Jumping), [false, true]),
    ];
    for (ends, ended) in marks {
        for (next, ended) in [true, false].into_iter().zip(ended) {
            let mut stack = nil_stack(WINDOW);
            let heap = &mut Heap::default();
            let mut win = window(&mut stack, 0).expect("a window");
            let (a, b) = (tuple(heap), tuple(heap));
            let int_in = |reg, ends| IntSrc { reg, ends };
            win.set(Reg(2), Value::cell(a));
            win.set(Reg(3), int(5));
            win.set(Reg(4), Value::cell(b));
            let all = [2, 3, 4].map(|r| int_in(Reg(r), ends));
            let all = [&all[0], &all[1], &all[2]];
            assert_eq!(win.end_ints(heap, &all, next), Ok(()));
            assert_eq!(heap.live(), if ended { 0 } else { 2 }, "{ends:?} {next}");
            assert_eq!(win.get(Reg(3)).small_int(), Some(5));
            for r in [2, 4] {
                assert_eq!(win.get(Reg(r)).as_cell().is_none(), ended);
            }
            // So it is not given up again.
            assert_eq!(win.end_ints(heap, &all, next), Ok(()));
        }
    }
}

/// Handing a value on in two parts does what passing it does: the reference is
/// there before the value has left, and none is when the register's
/// own goes. What was added can be taken back, and then nothing has
/// changed.
#[test]
fn a_value_is_handed_on_in_two_parts() {
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let mut win = window(&mut stack, 0).expect("a window");
    let (a, plain) = (tuple(heap), int(4));
    win.put(Dst(Reg(2)), Value::cell(a));
    win.put(Dst(Reg(3)), plain);
    let arg = |n, moved| Arg { reg: Reg(n), moved };
    let unchanged = |win: &Window<'_>, heap: &Heap| {
        assert_eq!(heap.unique(a), Ok(true));
        assert_eq!(win.get(Reg(2)).as_cell(), Some(a));
        assert_eq!(win.get(Reg(3)).bits(), plain.bits());
    };
    for n in [2, 3] {
        for moved in [false, true] {
            assert_eq!(win.add(heap, arg(n, moved)), Ok(()));
            let added = n == 2 && !moved;
            assert_eq!(heap.unique(a), Ok(!added));
            assert_eq!(win.take_back(heap, arg(n, moved)), Ok(()));
            unchanged(&win, heap);
        }
        assert_eq!(win.add(heap, arg(n, false)), Ok(()));
        let v = win.hand(arg(n, false));
        assert_eq!(v.bits(), win.get(Reg(n)).bits(), "it is still there");
        assert_eq!(give_up(heap, v), Ok(()));
        unchanged(&win, heap);
    }
    assert_eq!(win.hand(arg(3, true)).bits(), plain.bits());
    assert_eq!(win.hand(arg(2, true)).as_cell(), Some(a));
    assert_eq!(heap.unique(a), Ok(true));
    // A freed cell has no reference to add or to take back.
    win.put(Dst(Reg(2)), Value::cell(a));
    assert_eq!(heap.release(a), Ok(()));
    assert_eq!(win.add(heap, arg(2, false)), Err(DeadCell));
    assert_eq!(win.take_back(heap, arg(2, false)), Err(DeadCell));
    assert_eq!(win.add(heap, arg(2, true)), Ok(()));
}

/// What `leave` and `rewrite` hold here: a cell in every register from 1 up,
/// for a frame of `own` registers.
fn filled(stack: &mut [Value], heap: &mut Heap, own: u16) -> Vec<Cell> {
    let cells: Vec<Cell> = (1..own).map(|_| tuple(heap)).collect();
    let mut win = window(stack, 0).expect("a window");
    win.start(Link::new(7, Back::new(Room(9), Dst(Reg(4)))));
    win.run_as(Value::cell(cells[0]));
    let rest: Vec<Value> = cells[1..].iter().copied().map(Value::cell).collect();
    win.receive_all(&rest);
    cells
}

/// A frame that ends gives up what it says, from the top down, and leaves everything else as it
/// is: its link, its closure, and the registers of which it says nothing.
#[test]
fn a_frame_that_ends_gives_up_what_it_says() {
    let sets: [&[u8]; 5] = [&[], &[2], &[2, 3, 64, 65], &[33, 4], &[5, 6, 7, 8, 9]];
    for named in sets {
        let mut stack = nil_stack(WINDOW + 1);
        let heap = &mut Heap::default();
        let cells = filled(&mut stack, heap, 100);
        let mut win = window(&mut stack, 0).expect("a window");
        let mut all = RegSet::default();
        named.iter().for_each(|r| all.add(Reg(*r)));
        let gone = Gone::of(&mut all);
        assert_eq!(gone.none(), named.is_empty());
        assert_eq!(win.leave(heap, gone), Ok(()));
        for r in 2..100u8 {
            let held = heap.held_by(cells[usize::from(r) - 1]);
            let left = i32::from(!named.contains(&r));
            assert_eq!(held, Some(left), "{r} of {named:?}");
        }
        assert_eq!(win.link().pc(), 7);
        assert_eq!(win.closure().as_cell(), Some(cells[0]));
        // Freed from the top down, so the one freed last is made again first.
        let mut up = named.to_vec();
        up.sort_unstable();
        for r in up {
            assert_eq!(tuple(heap), cells[usize::from(r) - 1]);
        }
    }
    // It stops at one that is freed already.
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let cells = filled(&mut stack, heap, 9);
    assert_eq!(heap.release(cells[3]), Ok(()));
    let mut win = window(&mut stack, 0).expect("a window");
    let mut all = RegSet::default();
    all.add(Reg(4));
    all.add(Reg(8));
    assert_eq!(win.leave(heap, Gone::of(&mut all)), Err(DeadCell));
}

/// A frame that a tail call takes over gives up what the call says, in order, and has the values
/// passed and the closure. No other register is looked at or changed.
#[test]
fn a_frame_taken_over_gives_up_what_the_call_says() {
    taken_over::<0>();
    taken_over::<1>();
    taken_over::<4>();
    taken_over::<8>();
    taken_over::<254>();
}

/// [`a_frame_taken_over_gives_up_what_the_call_says`], of a call that passes so many.
fn taken_over<const PASSED: usize>() {
    for named in [&[][..], &[CLOSURE], &[Reg(5), Reg(2), CLOSURE]] {
        let mut stack = nil_stack(WINDOW);
        let heap = &mut Heap::default();
        let cells = filled(&mut stack, heap, 20);
        let values = [0; PASSED].map(|_| Value::cell(tuple(heap)));
        let closure = Value::cell(tuple(heap));
        let mut win = window(&mut stack, 0).expect("a window");
        let mut was = *win.regs();
        assert_eq!(win.rewrite(heap, named, &values, closure), Ok(()));
        // Nothing is left to read where one was given up.
        for r in named {
            was[usize::from(r.0)] = left_of(was[usize::from(r.0)]);
        }
        for (r, cell) in (1u8..).zip(&cells) {
            let held = i32::from(!named.contains(&Reg(r)));
            assert_eq!(heap.held_by(*cell), Some(held), "{r} of {named:?}");
        }
        assert_eq!(win.link().pc(), 7);
        assert_eq!(win.closure().bits(), closure.bits());
        let regs = win.regs();
        for (i, v) in values.iter().enumerate() {
            assert_eq!(regs[i + 2].bits(), v.bits());
        }
        let rest = regs.iter().zip(&was).skip(2 + PASSED);
        assert!(
            rest.into_iter()
                .all(|(now, then)| now.bits() == then.bits())
        );
    }
}

/// What a register is made when nothing may read it is no cell that any heap has, and stops
/// whatever takes a reference to it or gives one up. The link and what is kept stay.
#[test]
fn a_stale_register_is_made_what_nothing_can_read() {
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let cells = filled(&mut stack, heap, 30);
    let mut win = window(&mut stack, 0).expect("a window");
    let mut kept = RegSet::default();
    [CLOSURE, Reg(4), Reg(255)]
        .iter()
        .for_each(|r| kept.add(*r));
    let was = *win.regs();
    win.poison(&kept);
    for (r, (now, then)) in (0..=u8::MAX).map(Reg).zip(win.regs().iter().zip(&was)) {
        let want = match r == LINK || kept.has(r) {
            true => *then,
            false => Value::POISON,
        };
        assert_eq!(now.bits(), want.bits(), "{r:?}");
    }
    assert_eq!(heap.live(), cells.len());
    let cell = Value::POISON.as_cell().expect("it looks like one");
    assert_eq!(heap.share(cell), Err(DeadCell));
    assert_eq!(heap.release(cell), Err(DeadCell));
    assert_eq!(heap.unique(cell), Err(DeadCell));
    assert!(heap.field(cell, 0).is_none());
}

/// What is in a register that the cell `v` was taken from.
fn left_of(v: Value) -> Value {
    match POISONS {
        true => Value::POISON,
        false => v,
    }
}

/// A debug build leaves that where a cell was taken from or given up, and nothing in the place of
/// what is no cell. Another leaves the word.
#[test]
fn a_debug_build_leaves_nothing_to_read_where_a_cell_was() {
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let mut win = window(&mut stack, 0).expect("a window");
    let r = Reg(9);
    let arg = Arg::moved(r);
    for way in 0..4 {
        let cell = tuple(heap);
        win.set(r, Value::cell(cell));
        let out = match way {
            0 => win.take(Taken(r)),
            1 => win.pass(heap, arg).expect("live"),
            2 => win.hand(arg),
            _ => {
                heap.share(cell).expect("live");
                win.drop(heap, Dead(r)).expect("live");
                Value::cell(cell)
            }
        };
        assert_eq!(out.as_cell(), Some(cell));
        assert_eq!(
            win.get(r).bits(),
            left_of(Value::cell(cell)).bits(),
            "{way}"
        );
        heap.release(cell).expect("live");
        win.set(r, int(3));
        assert_eq!(win.take(Taken(r)).small_int(), Some(3));
        assert_eq!(win.get(r).small_int(), Some(3));
    }
}

/// The frames are counted down the links to the one nothing called. There is no
/// count past a link that leads to no frame, whether it leads past the stack's
/// start, nowhere, or on from the frame at the bottom.
#[test]
fn the_depth_is_how_many_links_there_are_to_the_bottom() {
    let mut stack = nil_stack(WINDOW * 3);
    let frames = [(0, 0u16), (4, 4), (4 + 256, 256), (260 + 3, 3)];
    for (i, (base, below)) in frames.into_iter().enumerate() {
        let mut win = window(&mut stack, base).expect("a window");
        win.start(Link::new(1, Back::new(Room(below), Dst(Reg(2)))));
        assert_eq!(depth(&stack, base), Some(i + 1));
    }
    for (base, below) in [(4, 9), (4, 0), (4, 256), (0, 4)] {
        let was = stack[base as usize];
        let mut win = window(&mut stack, base).expect("a window");
        win.start(Link::new(1, Back::new(Room(below), Dst(Reg(2)))));
        assert_eq!(depth(&stack, 263), None, "{base} {below}");
        stack[base as usize] = was;
    }
    assert_eq!(depth(&stack, 263), Some(4));
    for base in [768, u32::MAX] {
        assert_eq!(depth(&stack, base), None, "{base}");
    }
    assert_eq!(depth(&[], 0), None);
}

/// What a taken register holds stays there, and its reference is whoever's it was given to.
#[test]
fn what_is_given_is_given_up_once() {
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let cell = tuple(heap);
    let mut win = window(&mut stack, 0).expect("a window");
    win.set(Reg(5), Value::cell(cell));
    let given = win.given(Taken(Reg(5)));
    assert_eq!(given.value().as_cell(), Some(cell));
    assert_eq!(
        (win.get(Reg(5)).as_cell(), heap.held_by(cell)),
        (Some(cell), Some(1))
    );
    assert_eq!(win.drop_given(heap, given), Ok(()));
    assert_eq!(heap.live(), 0);
    let again = win.given(Taken(Reg(5)));
    assert_eq!(win.drop_given(heap, again), Err(DeadCell));
}

/// A frame has its window and its slots, as many as the link of its callee can say, and each slot
/// is behind the window.
#[test]
fn a_frame_has_room_for_its_slots() {
    assert_eq!(with_slots(0), Some(Room::WHOLE));
    assert_eq!(with_slots(1), Some(Room(257)));
    assert_eq!(with_slots(MAX_SLOTS), Some(Room(u16::MAX)));
    assert_eq!(with_slots(MAX_SLOTS + 1), None);
    assert_eq!(with_slots(usize::MAX), None);
    for (own, has) in [(0, 0), (9, 0), (256, 0), (257, 1), (u16::MAX, MAX_SLOTS)] {
        assert_eq!(slots(Room(own)), has);
    }
    let link = Link::new(7, Back::new(Room(u16::MAX), Dst(Reg(9))));
    assert_eq!((link.below(), link.pc()), (u32::from(u16::MAX), 7));
    let mut stack = nil_stack(WINDOW + 20);
    let v = Value::int(5).expect("small");
    assert_eq!(set_slot(&mut stack, 10, Slot(9), v), Some(()));
    assert_eq!(stack[WINDOW + 19].bits(), v.bits());
    assert_eq!(slot(&stack, 10, Slot(9)).map(Value::bits), Some(v.bits()));
    assert_eq!(slot(&stack, 10, Slot(10)).map(Value::bits), None);
    assert_eq!(set_slot(&mut stack, 10, Slot(10), v), None);
}
