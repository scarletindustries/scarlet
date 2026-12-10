//! Lowering: checked modules in, one [`Program`] out.
//!
//! `program` hands out the ids the VM uses and drives the rest. `translate`
//! turns each module's typed tree into typed IR, `lower` turns typed IR into
//! Core IR, with what `matching` makes of each `match`, `immediates` turns `Bool`
//! and `Nil` constructors into plain values, `simplify` takes out what need not be done,
//! `split` takes a recursion's tests apart from the rest of it, `handed` hands a loop the fields of its record,
//! `tail_args` puts the arguments of tail calls in order, `unbox` has a function that builds a tuple
//! give back its parts by themselves, and `rc` states every count.
//!
//! Core IR is the typed ANF between typed IR and a backend. ANF (A-normal
//! form) gives every intermediate value a name, so each operation only takes
//! names as operands. It is the contract between the compiler and the VM, so
//! it lives in `scarlet_ir`, and this crate re-exports it.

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
        clippy::string_slice,
        clippy::cast_possible_truncation,
        clippy::cast_possible_wrap,
        clippy::cast_sign_loss,
        clippy::arithmetic_side_effects,
    )
)]

mod append;
mod borrow;
mod callgraph;
mod handed;
pub mod immediates;
mod inline;
pub(crate) mod lower;
mod matching;
mod nodes;
pub mod program;
mod quiet;
pub(crate) mod rc;
mod reach;
mod simplify;
mod sink;
mod specialise;
mod spine;
mod split;
mod tail_args;
mod told;
mod translate;
pub mod typed_ir;
mod unbox;
mod unroll;
mod update;

pub use scarlet_ir::core_ir::*;

/// Fixture builders shared by the `core_ir` test modules.
#[cfg(test)]
pub(crate) mod testkit;
