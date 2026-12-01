//! The Scarlet VM: runs a compiled `Program`.
//!
//! It reads nothing but `scarlet_ir`, the contract with the compiler. The plan
//! it follows, and why, is `docs/vm-design.md`. It is being built one feature
//! at a time, so a program that needs something not built yet stops with
//! [`Stop::NotBuiltYet`], saying what.

#![cfg_attr(
    not(test),
    deny(
        clippy::unwrap_used,
        clippy::expect_used,
        clippy::panic,
        clippy::unreachable,
        clippy::todo,
        clippy::unimplemented,
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        clippy::string_slice,
        clippy::cast_possible_truncation,
        clippy::cast_possible_wrap,
        clippy::cast_sign_loss,
    )
)]
#![forbid(unsafe_code)]

// Heap words are 64 bits, and lengths and indices read from them are used as
// `usize` (see `word::to_usize`).
#[cfg(not(target_pointer_width = "64"))]
compile_error!("the Scarlet VM needs a 64-bit target");

// A string's bytes are in its words first byte lowest, and are read there as
// bytes (`text::Text::bytes`).
#[cfg(not(target_endian = "little"))]
compile_error!("the Scarlet VM needs a little-endian target");

mod array;
mod bigint;
mod binary;
#[macro_use]
mod code;
mod concat;
mod counts;
mod digits;
mod eq;
mod exec;
mod float;
mod frame;
mod frozen;
mod hash;
mod heap;
mod host;
mod http;
mod int;
mod join;
mod json;
mod listing;
mod map;
mod ops;
mod os_host;
mod replace;
mod show;
mod stop;
mod text;
mod value;
mod word;

use scarlet_ir::core_ir::{Program, Verified, verify};

pub use counts::Counts;
pub use host::{
    Deadline, Handle, Host, IoError, IpAddr, NetError, NoRandomness, OutputClosed, Received,
    SocketAddr, TlsError,
};
pub use listing::{Listing, listing};
pub use os_host::OsHost;
pub use stop::{Stop, Stopped, Trace};

/// When a run checks its heap, and its values. Whatever a check finds is a bug in the VM or
/// the compiler, and stops the run with [`Stop::BadProgram`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Audit {
    /// Never. The heap goes with the run, as it does when a process ends.
    Never,
    /// Once the program has ended: check the heap, give up everything the run
    /// still holds, and see that no cell is left.
    AtEnd,
    /// Before every instruction, and then as [`Audit::AtEnd`] does. Each
    /// check walks the whole heap, so this is for short runs. Each value is
    /// also checked against its type once it is written, and each parameter
    /// where its function starts.
    EachInstruction,
}

/// `program`, when its counts balance. The compiler makes no other.
fn checked(program: &Program) -> Result<Verified<'_>, Stop> {
    verify(program).map_err(|why| Stop::broken(stop::Broken::Unverified(Box::new(why))))
}

/// Run `program` in `host`'s world.
pub fn run(program: &Program, host: &mut dyn Host, audit: Audit) -> Result<(), Stopped> {
    let code = code::load(checked(program)?, audit)?;
    let machine = exec::Machine::new(&code, host);
    let mut machine = match audit {
        Audit::Never => machine,
        Audit::AtEnd | Audit::EachInstruction => machine.checking(),
    };
    let ended = machine.run()?;
    Ok(machine.finish(ended, audit)?)
}

/// Run `program` as [`run`] does, and say what the run counted: how often
/// each kind of instruction ran, how many heap cells were made, and how large
/// the heap grew. A run that stops early has no counts, because the counting is
/// by whole blocks of instructions and a stop leaves some of them half run.
pub fn run_counted(
    program: &Program,
    host: &mut dyn Host,
    audit: Audit,
) -> Result<Counts, Stopped> {
    let counted = code::load_counted(checked(program)?, audit)?;
    let mut machine = exec::Machine::counting(&counted, host);
    let ended = machine.run()?;
    // Counted before the audit, which frees what the program still held.
    let counts = machine.counts(&counted, &ended)?;
    machine.finish(ended, audit)?;
    Ok(counts)
}

/// Run `program` as [`run`] does, and return its last value as `println`
/// shows it, or `None` when that value is `Nil`. The REPL runs each entry this
/// way, because an entry's last expression is the program's last value.
pub fn run_showing(program: &Program, host: &mut dyn Host) -> Result<Option<String>, Stopped> {
    let code = code::load(checked(program)?, Audit::Never)?;
    let mut machine = exec::Machine::new(&code, host);
    let ended = machine.run()?;
    Ok(machine.shown(ended)?)
}
