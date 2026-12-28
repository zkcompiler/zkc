//! The interpreter of code in hand.
//!
//! A [`Program`] is code in hand (`erat_code::Resolved`) with the units that its functions come
//! from. [`Program::run`] gives what Lean's meaning of the code gives
//! (`Demonstrandum.Semantics.Spec.Eval`): the result, or the [`End`] of a run that has none. An
//! operation that no package of the code answers is answered by a [`World`].
//!
//! The interpreter is for code that Lean's check accepts, and asks nothing of that check. Whatever
//! its naturals, its arguments and the answers of the world are, a run of such code ends with a
//! result or an [`End`] where the memory of the machine is enough, and [`DEPTH`] says what stack
//! holds it. A run of other code may end otherwise than Lean's meaning of it, or nest a value so
//! deep that no stack holds it. What a run refuses is a [`Refused`], which is no verdict of the
//! program.
//!
//! No natural, no string and no sequence that a run makes is above its [`Limit`]. It is for what an
//! argument may say, which is how long naturals and strings are. It bounds neither the memory nor
//! the time of a run, which are the program's and its units': the code and its naturals say how
//! many values it makes, of what types, and in how many rounds, and the arguments of a unit how
//! long its functions and the test of a value take. A run that needs more memory than there is ends
//! as the allocator has it, without a result.
//!
//! The crate uses no standard library, only an allocator.

#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]
// What could panic is refused, so that a run ends with an `End`.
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
mod primitive;
mod program;
mod unit;
mod value;

pub use end::{End, Refused, Run};
pub use format::{Piece, read_value, write_value};
pub use ground::{Family, Ground, Items, Scope};
pub use machine::{DEPTH, TYPE_DEPTH};
pub use natural::{Limit, Natural};
pub use operation::{Operation, World};
pub use primitive::{Basis, Primitive, Values};
pub use program::Program;
pub use unit::{
    ARITHMETIC, ARITHMETIC_2, Call, Declared, FLAT, Function, LIBRARY, PRIME_GROUP, Part,
    TRANSPORT, TREE, Unit, Units, Use,
};
pub use value::{Label, Row, Text, Value};
