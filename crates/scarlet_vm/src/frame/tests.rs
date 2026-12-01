use super::*;
use crate::code::RegSet;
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
    let ends = [0, 1, 255, u32::MAX as usize - 1, u32::MAX as usize];
    for pc in ends {
        for own in [0u16, 2, 3, 255, 256] {
            for dst in [0u8, 2, 127, 128, 255] {
                let link = Link::new(pc, Room(own), Dst::fresh(Reg(dst)).into());
                assert_eq!(link.pc(), pc);
                assert_eq!(link.below(), u32::from(own));
                assert_eq!(link.dst(), Dst::fresh(Reg(dst)));
                let word = Value::from_bits(link.0);
                assert!(word.as_cell().is_none(), "{word:?}");
                assert!(matches!(word.view(), crate::value::View::Float(_)));
            }
        }
    }
}

/// A link says whether its result goes over something, and its word is no cell's then either.
#[test]
fn a_link_says_whether_its_result_is_written_over_something() {
    for reg in [0u8, 2, 128, 255] {
        for over in [false, true] {
            let dst = Dst {
                reg: Reg(reg),
                over,
            };
            let link = Link::new(u32::MAX as usize, Room(256), dst.into());
            assert_eq!((link.dst(), link.below()), (dst, 256));
            assert!(Value::from_bits(link.0).as_cell().is_none());
        }
    }
}

/// The frame that called another is below it, as long as its calls say and at the call.
#[test]
fn a_frame_knows_the_call_that_made_it() {
    let mut stack = nil_stack(WINDOW * 2);
    let mut win = window::<true>(&mut stack, 0).expect("a window");
    win.start(Link::new(0, Room(0), Dst::fresh(Reg(2)).into()));
    let mut win = window::<true>(&mut stack, 7).expect("a window");
    win.start(Link::new(41, Room(7), Dst::fresh(Reg(2)).into()));
    let caller = super::caller(&stack, 7).expect("one");
    assert_eq!((caller.pc, caller.base, caller.own), (40, 0, Room(7)));
    assert!(super::caller(&stack, 0).is_none());
    assert!(super::caller(&stack, 9000).is_none());
    // A frame that says it is longer than what is below it.
    let mut win = window::<true>(&mut stack, 7).expect("a window");
    win.start(Link::new(41, Room(8), Dst::fresh(Reg(2)).into()));
    assert!(super::caller(&stack, 7).is_none());
}

/// A window is there when all 256 of its registers are, and not one before.
#[test]
fn a_window_is_whole_or_not_there() {
    let mut stack = nil_stack(WINDOW + 3);
    for base in 0..=3 {
        assert!(window::<true>(&mut stack, base).is_some(), "{base}");
    }
    for base in [4, 255, 259, 260, u32::MAX - 255, u32::MAX] {
        assert!(window::<true>(&mut stack, base).is_none(), "{base}");
    }
    assert!(window::<true>(&mut nil_stack(WINDOW - 1), 0).is_none());
}

/// A register's number finds the same place whichever window it is named in,
/// and the last register there is.
#[test]
fn a_register_is_its_number_above_the_windows_start() {
    let mut stack = nil_stack(WINDOW + 10);
    let heap = &mut Heap::default();
    let mut win = window::<true>(&mut stack, 10).expect("a window");
    for n in [0u8, 1, 2, 128, 255] {
        let set = win.set(heap, Reg(n), int(i64::from(n) + 1000));
        assert_eq!(set, Ok(()));
        assert_eq!(win.get(Reg(n)).small_int(), Some(i64::from(n) + 1000));
    }
    assert_eq!(stack[10 + 255].small_int(), Some(1255));
    assert_eq!(stack[10].small_int(), Some(1000));
    assert!(stack[..10].iter().all(|v| v.bits() == Value::NIL.bits()));
}

/// A write gives up what the register held, a take empties it, and an argument
/// that is not taken is left with one more holder.
#[test]
fn each_way_to_a_register_counts_what_it_does() {
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let mut win = window::<true>(&mut stack, 0).expect("a window");
    let (a, b) = (tuple(heap), tuple(heap));
    assert_eq!(win.put(heap, &Dst::fresh(Reg(2)), Value::cell(a)), Ok(()));
    let arg = |moved| Arg { reg: Reg(2), moved };
    let shared = win.pass(heap, arg(false)).map(Value::as_cell);
    assert_eq!((shared, heap.unique(a)), (Ok(Some(a)), Ok(false)));
    assert_eq!(heap.release(a), Ok(()));
    let moved = win.pass(heap, arg(true)).map(Value::as_cell);
    assert_eq!((moved, heap.unique(a)), (Ok(Some(a)), Ok(true)));
    assert!(win.look(Src(Reg(2))).as_cell().is_none());
    assert_eq!(win.hit(heap, &Hit::fresh(Reg(2)), Value::cell(a)), Ok(()));
    assert_eq!(win.put(heap, &Dst::fresh(Reg(2)), Value::cell(b)), Ok(()));
    assert_eq!(heap.live(), 1, "the write gave the first cell up");
    assert_eq!(win.take(Taken(Reg(2))).as_cell(), Some(b));
    assert!(win.get(Reg(2)).as_cell().is_none());
    assert_eq!(win.set(heap, Reg(2), Value::cell(b)), Ok(()));
    assert_eq!(win.drop(heap, Dead(Reg(2))), Ok(()));
    assert_eq!(heap.live(), 0);
}

/// Handing a value on in two parts does what passing it does: the reference is
/// there before the value has left, and the register is emptied only when its
/// own reference goes. What was added can be taken back, and then nothing has
/// changed.
#[test]
fn a_value_is_handed_on_in_two_parts() {
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let mut win = window::<true>(&mut stack, 0).expect("a window");
    let (a, plain) = (tuple(heap), int(4));
    assert_eq!(win.put(heap, &Dst::fresh(Reg(2)), Value::cell(a)), Ok(()));
    assert_eq!(win.put(heap, &Dst::fresh(Reg(3)), plain), Ok(()));
    let arg = |n, moved| Arg { reg: Reg(n), moved };
    let unchanged = |win: &Window<'_, true>, heap: &Heap| {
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
    for n in [2, 3] {
        assert_eq!(win.get(Reg(n)).bits(), Value::NIL.bits());
    }
    assert_eq!(heap.unique(a), Ok(true));
    // A freed cell has no reference to add or to take back.
    assert_eq!(win.put(heap, &Dst::fresh(Reg(2)), Value::cell(a)), Ok(()));
    assert_eq!(heap.release(a), Ok(()));
    assert_eq!(win.add(heap, arg(2, false)), Err(DeadCell));
    assert_eq!(win.take_back(heap, arg(2, false)), Err(DeadCell));
    assert_eq!(win.add(heap, arg(2, true)), Ok(()));
}

/// What `leave` and `rewrite` hold here: a cell in every register from 1 up,
/// for a frame of `own` registers.
fn filled(stack: &mut [Value], heap: &mut Heap, own: u16) -> Vec<Cell> {
    let cells: Vec<Cell> = (1..own).map(|_| tuple(heap)).collect();
    let mut win = window::<true>(stack, 0).expect("a window");
    win.start(Link::new(7, Room(9), Dst::fresh(Reg(4)).into()));
    win.run_as(Value::cell(cells[0]));
    let rest: Vec<Value> = cells[1..].iter().copied().map(Value::cell).collect();
    win.receive(&rest);
    cells
}

/// A frame that ends gives up everything from its first parameter to its last
/// register, from the top down, and leaves its link and its closure. What is
/// not a cell may stay where it was.
#[test]
fn a_frame_that_ends_leaves_no_cell_but_its_closure() {
    for own in [3u16, 4, 100, 255, 256] {
        let mut stack = nil_stack(WINDOW + 1);
        let heap = &mut Heap::default();
        let cells = filled(&mut stack, heap, own);
        let mut win = window::<true>(&mut stack, 0).expect("a window");
        let mut all = RegSet::default();
        (2..own).for_each(|r| all.add(Reg(u8::try_from(r).expect("a register"))));
        let gone = Gone::of(&mut all);
        assert_eq!(win.leave(heap, &gone, Room(own).last()), Ok(()));
        // Those it has no room for are caught.
        assert_eq!(heap.caught(), usize::from(own.saturating_sub(66)));
        assert_eq!(all.len() as usize, heap.caught());
        assert_eq!(win.link().pc(), 7);
        assert_eq!(win.closure().as_cell(), Some(cells[0]));
        assert_eq!(heap.live(), 1, "{own}");
        assert_eq!(win.drop(heap, Dead(CLOSURE)), Ok(()));
        assert_eq!(heap.live(), 0);
        // Freed from the top down, so the one freed last is made again first.
        let again = tuple(heap);
        assert_eq!(again, cells[0]);
        assert_eq!(tuple(heap), cells[1], "{own}");
    }
    // A frame of no values has nothing to give up.
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let mut win = window::<true>(&mut stack, 0).expect("a window");
    let gone = Gone::default();
    assert_eq!(win.leave(heap, &gone, Room(2).last()), Ok(()));
}

/// A frame that a tail call takes over holds the values passed and no other
/// cell, whether it passes fewer than it had registers, as many, or more.
#[test]
fn a_frame_taken_over_holds_what_was_passed() {
    for own in [3u16, 6, 256] {
        for passed in [0usize, 1, 4, 8, 254] {
            let mut stack = nil_stack(WINDOW);
            let heap = &mut Heap::default();
            let cells = filled(&mut stack, heap, own);
            let values: Vec<Value> = (0..passed).map(|_| Value::cell(tuple(heap))).collect();
            let mut win = window::<true>(&mut stack, 0).expect("a window");
            let listed = |r: Reg| r.0.is_multiple_of(2);
            assert_eq!(win.rewrite(heap, Room(own), &listed, &values), Ok(()));
            let odd = (2..own).filter(|r| r % 2 == 1);
            assert_eq!(heap.caught(), odd.count());
            assert_eq!(win.link().pc(), 7);
            assert_eq!(win.closure().as_cell(), Some(cells[0]));
            assert_eq!(heap.live(), 1 + passed, "{own} {passed}");
            let regs = win.regs();
            for (i, v) in values.iter().enumerate() {
                assert_eq!(regs[i + 2].bits(), v.bits());
            }
            assert!(regs[2 + passed..].iter().all(|v| v.as_cell().is_none()));
        }
    }
}

/// A parameter of a frame that is starting gets its argument, and nothing else
/// changes.
#[test]
fn a_parameter_is_received_by_its_register() {
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let cells = filled(&mut stack, heap, 8);
    let mut win = window::<true>(&mut stack, 0).expect("a window");
    for n in [8u8, 254, 255] {
        let v = Value::int(i64::from(n)).expect("small");
        win.receive_one(Reg(n), v);
        assert_eq!(win.get(Reg(n)).bits(), v.bits());
    }
    assert_eq!(heap.live(), cells.len());
    assert_eq!(win.get(Reg(9)).bits(), Value::NIL.bits());
}

/// A write, and the end of a frame, that says that something ends there gives it up, and one that
/// does not say so gives it up and is counted. Where nothing is there is nothing to count. An
/// ordinary run counts nothing.
#[test]
fn what_ends_with_no_word_of_it_is_counted() {
    fn caught<const CHECKS: bool>(over: bool) -> usize {
        let mut stack = nil_stack(WINDOW);
        let heap = &mut Heap::default();
        let mut win = window::<CHECKS>(&mut stack, 0).expect("a window");
        let reg = Reg(5);
        let mut gone = RegSet::default();
        if over {
            gone.add(reg);
            gone.add(CLOSURE);
        }
        for _ in 0..2 {
            win.put(heap, &Dst { reg, over }, int(1)).expect("live");
            win.hit(heap, &Hit { reg, over }, int(1)).expect("live");
        }
        assert_eq!(heap.caught(), 0, "nothing was there");
        for ends in 0..5 {
            let v = Value::cell(tuple(heap));
            win.swap(if ends == 4 { CLOSURE } else { reg }, v);
            match ends {
                0 => win.put(heap, &Dst { reg, over }, int(1)),
                1 => win.hit(heap, &Hit { reg, over }, int(1)),
                2 => win.leave(heap, &Gone::of(&mut gone.clone()), Room(9).last()),
                3 => win.rewrite(heap, Room(9), &|r| gone.has(r), &[int(1)]),
                _ => win.run_on_as(heap, &|r| gone.has(r), int(1)),
            }
            .expect("live");
            assert_eq!(heap.live(), 0, "{ends}");
        }
        let old = tuple(heap);
        assert!(!win.ends_dead(heap, old, || over), "it is live");
        heap.caught()
    }
    assert_eq!((caught::<true>(false), caught::<true>(true)), (6, 0));
    assert_eq!((caught::<false>(false), caught::<false>(true)), (0, 0));
}

/// A register swapped gives what it held with its reference, and has the new
/// value with its own.
#[test]
fn a_swapped_register_gives_what_it_held() {
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let cells = filled(&mut stack, heap, 8);
    let mut win = window::<true>(&mut stack, 0).expect("a window");
    let new = Value::cell(tuple(heap));
    let old = win.swap(Reg(4), new);
    assert_eq!(old.as_cell(), Some(cells[3]));
    assert_eq!(win.get(Reg(4)).bits(), new.bits());
    assert_eq!(heap.live(), cells.len() + 1);
}

/// The frames are counted down the links to the one nothing called. There is no
/// count past a link that leads to no frame, whether it leads past the stack's
/// start, nowhere, or on from the frame at the bottom.
#[test]
fn the_depth_is_how_many_links_there_are_to_the_bottom() {
    let mut stack = nil_stack(WINDOW * 3);
    let frames = [(0, 0u16), (4, 4), (4 + 256, 256), (260 + 3, 3)];
    for (i, (base, below)) in frames.into_iter().enumerate() {
        let mut win = window::<true>(&mut stack, base).expect("a window");
        win.start(Link::new(1, Room(below), Dst::fresh(Reg(2)).into()));
        assert_eq!(depth(&stack, base), Some(i + 1));
    }
    for (base, below) in [(4, 9), (4, 0), (4, 256), (0, 4)] {
        let was = stack[base as usize];
        let mut win = window::<true>(&mut stack, base).expect("a window");
        win.start(Link::new(1, Room(below), Dst::fresh(Reg(2)).into()));
        assert_eq!(depth(&stack, 263), None, "{base} {below}");
        stack[base as usize] = was;
    }
    assert_eq!(depth(&stack, 263), Some(4));
    for base in [768, u32::MAX] {
        assert_eq!(depth(&stack, base), None, "{base}");
    }
    assert_eq!(depth(&[], 0), None);
}

/// What a taken register holds stays there until it is put somewhere or given up, and then
/// the register is empty. Its reference goes along and nothing else is counted.
#[test]
fn what_is_given_leaves_its_register_when_it_goes() {
    let mut stack = nil_stack(WINDOW);
    let heap = &mut Heap::default();
    let cells = [tuple(heap), tuple(heap)];
    let [a, b] = cells.map(Value::cell);
    let mut win = window::<true>(&mut stack, 0).expect("a window");
    win.set(heap, Reg(5), a).expect("live");
    win.set(heap, Reg(6), b).expect("live");
    let given = win.given(Taken(Reg(5)));
    assert_eq!(given.value().bits(), a.bits());
    assert!(given.is_in(&Dst::fresh(Reg(5))) && !given.is_in(&Dst::fresh(Reg(6))));
    assert_eq!(win.get(Reg(5)).bits(), a.bits());
    // It goes over what was there, which is given up.
    assert_eq!(win.put_given(heap, &Dst::fresh(Reg(6)), given), Ok(()));
    assert_eq!(win.get(Reg(5)).bits(), Value::NIL.bits());
    assert_eq!(win.get(Reg(6)).bits(), a.bits());
    assert_eq!(heap.held_by(cells[0]), Some(1));
    assert_eq!(heap.live(), 1);
    // Where it is already it stays.
    let given = win.given(Taken(Reg(6)));
    assert_eq!(win.put_given(heap, &Dst::fresh(Reg(6)), given), Ok(()));
    assert_eq!(win.get(Reg(6)).bits(), a.bits());
    assert_eq!(heap.held_by(cells[0]), Some(1));
    // What has become of it, whose reference it is, takes its place or goes where it was to.
    let moved = Value::cell(tuple(heap));
    heap.discard(cells[0]).expect("live");
    let given = win.given(Taken(Reg(6)));
    assert_eq!(win.put_for(heap, &Dst::fresh(Reg(6)), given, moved), Ok(()));
    assert_eq!(win.get(Reg(6)).bits(), moved.bits());
    let there = Value::cell(tuple(heap));
    win.set(heap, Reg(5), there).expect("live");
    let given = win.given(Taken(Reg(6)));
    assert_eq!(win.put_for(heap, &Dst::fresh(Reg(5)), given, moved), Ok(()));
    assert_eq!(win.get(Reg(6)).bits(), Value::NIL.bits());
    assert_eq!(win.get(Reg(5)).bits(), moved.bits());
    assert_eq!(heap.live(), 1);
    let given = win.given(Taken(Reg(5)));
    assert_eq!(win.drop_given(heap, given), Ok(()));
    assert_eq!(win.get(Reg(5)).bits(), Value::NIL.bits());
    assert_eq!(heap.live(), 0);
}
