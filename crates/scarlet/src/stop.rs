//! What we tell someone when a run stops before its program finishes. `scarlet run` and the
//! REPL share this wording.

use scarlet_vm::{Stop, Stopped};

/// Says why `stopped` ended the run and which functions it was in, or `None` when there is nothing
/// to say. Closed output, like a pipe into `head`, means the reader has left, and that isn't a
/// failure. A program that exits has said what it wants to itself.
pub fn message(stopped: &Stopped) -> Option<String> {
    let why = why(&stopped.stop)?;
    Some(format!("{why}{}", stopped.trace))
}

fn why(stop: &Stop) -> Option<String> {
    match stop {
        Stop::OutputClosed | Stop::Exit(_) => None,
        Stop::NotBuiltYet(what) => Some(format!("cannot run: the new VM does not run {what} yet")),
        Stop::HeapFull => Some("the program ran out of heap".into()),
        Stop::StackFull => Some("the program ran out of stack".into()),
        Stop::NoRoomToAudit => Some("there is no memory to audit the heap with".into()),
        Stop::ProgramTooLong => Some("the program is longer than the VM can number".into()),
        Stop::TooManyConstructors => {
            Some("the program has more constructors with fields than the VM can number".into())
        }
        Stop::BadProgram(what) => Some(format!(
            "internal error: {what}. This is a bug in Scarlet, not in the program"
        )),
    }
}
