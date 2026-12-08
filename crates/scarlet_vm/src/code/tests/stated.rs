//! What the loader makes of the counts that the compiler states, before it leaves out any.

use std::cell::RefCell;
use std::collections::BTreeMap;

use scarlet_ir::core_ir::{FuncIdx, verify};

use super::super::ins::{Ins, Label, Makes, Role, Src, VReg};
use super::super::moves::labels_by_place;
use super::super::translate::{Cells, Draft, Step, translate};
use super::super::{Source, Tables, Why, emit, literals, load_as, recheck};
use super::program;
use super::programs::changes::{change, changes};
use super::programs::{each_draft, every_program};
use crate::Audit;
use crate::stop::Broken;

/// What is known of a value that may be a cell by its type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Is {
    /// The frame holds a reference to it.
    Owned,
    /// It is a constant, of which nothing is counted.
    Constant,
    /// It is a constructor with no fields here.
    Plain,
    Gone,
}

type Held = BTreeMap<VReg, Is>;

/// What is known where two ways come together, at `to`. A run that stops there gives nothing up, so
/// what is held on one way only is no matter.
fn both(mut a: Held, mut b: Held, to: &Step, what: &str) -> Held {
    if to.stops() {
        let too = |is: &Is, other: Option<&Is>| {
            other.is_some_and(|other| (*is == Is::Gone) == (*other == Is::Gone))
        };
        a.retain(|v, is| too(is, b.get(v)));
        b.retain(|v, _| a.contains_key(v));
    }
    let only_there = |l: &Held, r: &Held| {
        l.iter()
            .find(|(v, is)| **is == Is::Owned && !r.contains_key(*v))
            .map(|(v, _)| *v)
    };
    let left = only_there(&a, &b).or(only_there(&b, &a));
    assert_eq!(left, None, "{what}: held on one way only");
    for (v, b) in b {
        let a = a.entry(v).or_insert(Is::Gone);
        *a = match (*a, b) {
            (x, y) if x == y => x,
            (Is::Plain, Is::Owned) | (Is::Owned, Is::Plain) => Is::Owned,
            (Is::Owned, _) | (_, Is::Owned) => panic!("{what}: {v:?} is {a:?} and {b:?}"),
            _ => Is::Gone,
        };
    }
    a
}

/// Go over `d` once, and check that each value ends once on every way through it.
fn ends_once(d: &Draft, what: &str) -> usize {
    let counted = |v: VReg| matches!(d.kinds[v.0 as usize], Some(Makes::Int | Makes::Any));
    let mut labels = labels_by_place(&d.labels).into_iter().peekable();
    let mut brought: Vec<Option<Held>> = vec![None; d.labels.len()];
    let params = d.params.iter().filter(|v| counted(**v));
    let mut now: Option<Held> = Some(params.map(|v| (*v, Is::Owned)).collect());
    let mut ended = 0;
    for (i, step) in d.steps.iter().enumerate() {
        while let Some((_, Label(l))) = labels.next_if(|(at, _)| *at == i) {
            now = match (now, brought[l as usize].take()) {
                (Some(a), Some(b)) => Some(both(a, b, step, what)),
                (a, b) => a.or(b),
            };
        }
        // Nothing comes here.
        let Some(held) = &mut now else { continue };
        let mut operands = Vec::new();
        step.operands(&d.lists, &mut |v, role| operands.push((v, role)));
        operands.retain(|(v, _)| counted(*v));
        for (v, role) in &operands {
            let written = matches!(role, Role::Write { .. } | Role::WriteOnHit { .. });
            let there = !matches!(held.get(v), None | Some(Is::Gone));
            assert!(written || there, "{what}: {v:?} has ended {step:?}");
        }
        // A jump takes nothing and writes nothing, but an Int may end there.
        let mut jumped = held.clone();
        for (v, role) in &operands {
            if let Role::End(on) = role
                && on.jumping()
            {
                let was = jumped.insert(*v, Is::Gone);
                assert_eq!(was, Some(Is::Owned), "{what}: {v:?} ends {step:?}");
                ended += usize::from(!on.going_on());
            }
        }
        step.targets(&d.lists, &mut |Label(l)| {
            let mut there = jumped.clone();
            if let Step::Ins(ins) = step
                && let Some(v) = ins.tag_of()
                && d.words.contains(&Label(l))
                && there.get(&v) == Some(&Is::Owned)
            {
                there.insert(v, Is::Plain);
            }
            let to = &d.steps[d.labels[l as usize]];
            let place = &mut brought[l as usize];
            *place = Some(match place.take() {
                Some(a) => both(a, there, to, what),
                None => there,
            });
        });
        if let Step::Ins(Ins::JumpUnlessTag {
            src: Src(v), tag, ..
        }) = step
            && !tag.is_cell()
            && held.get(v) == Some(&Is::Owned)
        {
            held.insert(*v, Is::Plain);
        }
        if let Step::TailCall { .. } = step {
            operands.sort_by_key(|(v, _)| *v);
            operands.dedup();
        }
        for (v, role) in &operands {
            if role.gives_away() {
                let was = held.insert(*v, Is::Gone);
                assert_ne!(was, Some(Is::Gone), "{what}: {v:?} ends again {step:?}");
                ended += usize::from(was == Some(Is::Owned));
            }
        }
        for (v, role) in &operands {
            if let Role::Write { .. } | Role::WriteOnHit { .. } = role {
                let is = match step {
                    Step::Ins(Ins::Const { .. }) => Is::Constant,
                    Step::Ins(_) | Step::End(_) | Step::TailCall { .. } => Is::Owned,
                };
                let was = held.insert(*v, is);
                let again = was == Some(Is::Owned);
                assert!(!again, "{what}: {v:?} is written over {step:?}");
            }
        }
        if !step.falls_through() {
            let ends = match step {
                Step::Ins(ins) => ins.leaves_frame(),
                Step::End(_) => false,
                Step::TailCall { .. } => true,
            };
            let left = held.iter().find(|(_, is)| **is == Is::Owned);
            assert!(!ends || left.is_none(), "{what}: {left:?} is left");
            now = None;
        }
    }
    ended
}

/// Every reference that a frame holds is given up by an instruction, once on every way, where
/// the loader leaves nothing out that the compiler says, also in a function whose literals are
/// in pieces. So nothing would be left for a write or a return to give up.
#[test]
fn every_reference_ends_by_an_instruction() {
    let (mut ended, mut functions, mut cut) = (0, 0, 0);
    every_program(&mut |program, what| {
        functions += each_draft(program, what, &mut |d, what| {
            ended += ends_once(&d, what);
            true
        });
        let source = &Source::new(program).expect("a whole program");
        for (f, i) in (&program.fns).into_iter().zip(0..) {
            for piece in [2, 5, 32] {
                let Some(core) = literals::in_pieces(&f.core, &program.pool, piece) else {
                    continue;
                };
                let what = format!("{what}: {} in pieces of {piece}", f.name);
                let (this, mut tables) = (Some(FuncIdx(i)), Tables::default());
                let d = translate(source, &core, this, f.lent(), Cells::Whole, &mut tables);
                cut += d.map_or(0, |d| ends_once(&d, &what));
            }
        }
    });
    assert!(functions > 3000 && ended > 20_000, "{functions} {ended}");
    assert!(cut > 300, "{cut}");
}

/// A function whose literal is cut in pieces is checked again as it is then, and stops where it
/// is called when its counts do not balance.
#[test]
fn what_is_cut_is_checked_again() {
    let items: Vec<String> = (0..300).map(|i| format!("text({i})")).collect();
    let src = format!(
        "fn text(n Int) String {{ if n < 0 {{ text(0) }} else {{ \"t${{n}}\" }} }}\n\
         fn long() Array(String) {{ [{}] }}\n\
         pub fn main() {{ println(long()) }}\n",
        items.join(", ")
    );
    let program = program(&src);
    let verified = verify(&program).expect("its counts balance");
    let again = recheck(verified);
    let cut = RefCell::new(Vec::new());
    let unverified = |wrong: bool| {
        let extra = emit::Extra {
            count: None,
            audit: Audit::Never,
        };
        let code = load_as(
            &program,
            &|f, body, core| {
                cut.borrow_mut().push(f.name.clone());
                let mut core = core.clone();
                let (place, _, how) = changes(&core)[0];
                if wrong {
                    change(&mut core, place, how);
                }
                again(f, body, &core)
            },
            extra,
        );
        let code = code.expect("it loads");
        let whys = code.whys.iter();
        whys.filter(|why| matches!(why, Why::Broken(Broken::Unverified(_))))
            .count()
    };
    assert_eq!((unverified(false), unverified(true)), (0, 1));
    assert!(cut.borrow().iter().all(|name| name == "long"));
}
