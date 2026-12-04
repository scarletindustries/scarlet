//! The loop is compiled twice: for a program that 16 bits can name every place of, and for a
//! longer one.

use super::spills::{every_quiet_program, prints};
use super::*;

/// How many instructions a program has, with the `Halt`, around the most that the first loop runs.
const LENGTHS: [usize; 7] = [4, 9000, 65_534, 65_535, 65_536, 65_537, 70_000];

/// A program of `len` instructions whose function does `last`, when it has added 1 to a 0 in `r0`
/// in each that it has room for.
fn counting_to(len: usize, last: Ins<Reg>) -> Code {
    let one = Ins::IntAddK {
        dst: Dst(r(0)),
        a: Src(r(0)).into(),
        k: SmallInt::new(1).expect("small"),
    };
    let mut body = vec![int(0, 0)];
    body.resize(len - 2, one);
    body.push(last);
    let lists = Lists::default();
    let code = code_of(ReadsClosure::Nothing, 0, 5, body, lists, ctors().0);
    assert_eq!(code.ins.len(), len);
    code
}

/// What a run of the only function of `code` gives.
fn given(code: &Checked) -> Result<u64, Stopped> {
    let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
    let mut m = Machine::new(code, &mut host);
    m.call(&code.toplevels[0], &[]).map(Value::bits)
}

/// Every instruction of a program runs, however many it has, and what is behind the last is a stop.
/// Only a program with one at every place that 16 bits name, and at no other, runs in the first
/// loop.
#[test]
fn a_program_of_any_length_runs_to_its_end() {
    for len in LENGTHS {
        let code = Checked::trust(counting_to(len, ret(0)).filled());
        let short = <&[Ins<Reg>; SHORT]>::try_from(code.ins.as_slice()).is_ok();
        assert_eq!(short, len < SHORT, "{len}");
        assert_eq!(code.ins.len(), SHORT.max(len + 1), "{len}");
        let behind = &code.ins[len..];
        assert!(behind.iter().all(|ins| ins.op() == Op::Bad), "{len}");
        let counted = Value::int(i64::try_from(len - 3).expect("small"));
        assert_eq!(given(&code), Ok(counted.expect("small").bits()), "{len}");
    }
}

/// A run that goes on behind the last instruction stops, and names the function that it came from.
/// It never comes to the first instruction, which ends a run.
#[test]
fn a_run_past_the_end_stops_whatever_the_length() {
    for len in LENGTHS {
        let code = || counting_to(len, int(1, 0));
        for (code, what) in [(code(), "as it is"), (code().filled(), "filled")] {
            let func = "test.function".to_string();
            let past = Stop::broken(Broken::RanPastEnd { func });
            let given = given(&Checked::trust(code));
            assert_eq!(given, Err(past.into()), "{len} {what}");
        }
    }
}

/// Both loops run the programs of the repository the same.
#[test]
fn every_program_prints_the_same_in_both_loops() {
    every_quiet_program(&mut |program, what| {
        let checked = crate::checked(program).expect("its counts balance");
        let code = crate::code::load(checked, Audit::Never).expect("it loads");
        assert_eq!(code.ins.len(), SHORT, "{what}");
        let first = prints(&code);
        let code = code.unfilled();
        assert!(code.ins.len() < SHORT, "{what}");
        assert_eq!(first, prints(&code), "{what}");
    });
}

/// A run that has no room for its frames stops at the same place in both loops.
#[test]
fn a_run_stops_at_the_same_place_in_both_loops() {
    let stops = |code: &Checked| {
        let mut host = OsHost::new(Vec::new(), Vec::new(), Vec::new());
        let mut m = Machine::new(code, &mut host);
        m.stack_limit = DEEP_STACK;
        let stopped = m.run().err().expect("it has no room");
        (stopped, m.stack.len())
    };
    for (_, body, _) in DEEP {
        let code = filled(&deep_source(body, 100_000), Audit::Never);
        let (stopped, len) = stops(&code);
        assert_eq!(stopped.stop, Stop::StackFull, "{body}");
        assert!(!stopped.trace.names.is_empty(), "{body}");
        assert_eq!(stops(&code.unfilled()), (stopped, len), "{body}");
    }
}
