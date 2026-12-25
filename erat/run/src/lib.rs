//! The interpreter of code in hand.
//!
//! A [`Program`] is code in hand (`erat_code::Resolved`) with the units that its functions come
//! from. [`Program::run`] gives what Lean's meaning of the code gives
//! (`Demonstrandum.Semantics.Spec.Eval`): the result, or the [`End`] of a run that has none. An
//! operation that no package of the code answers is answered by a [`World`].
//!
//! The interpreter is for code that Lean's check accepts. It asks nothing of that check: it does
//! not panic on any other code, but it may give such code a result where Lean's meaning is a
//! fault. What a run refuses is a [`Refused`], which is no verdict of the program.
//!
//! The crate uses no standard library, only an allocator.

#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]
// What could panic is refused: whatever the code and its arguments are, a run ends with an `End`.
#![deny(
    clippy::arithmetic_side_effects,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::string_slice,
    clippy::todo,
    clippy::unimplemented,
    clippy::unreachable,
    clippy::unwrap_used
)]

extern crate alloc;

mod core_functions;
mod end;
mod format;
mod ground;
mod machine;
mod natural;
mod operation;
mod program;
mod unit;
mod value;

pub use end::{End, Refused, Run};
pub use format::{read_value, write_value};
pub use ground::{Family, Ground, Scope};
pub use machine::DEPTH;
pub use operation::{Operation, World};
pub use program::Program;
pub use unit::{
    Call, Function, LIBRARY, TRANSPORT, TREE, Unit, Units, Use, byte_string, unit_named,
};
pub use value::{Label, Text, Value};
