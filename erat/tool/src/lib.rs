//! Programs in hand, run with the hashes that a deployment names.
//!
//! A [`Deployment`] says which units a program takes its functions and its hashes from, and which
//! hash function computes the operations of each. It makes the bytes that a hash is asked at from
//! an operation by one rule (`rule`). What a use answers to an operation of its unit is in Lean
//! `Demonstrandum.HashRule.answer`. No theorem says that the two agree: the cases that Lean writes
//! compare them.

#![forbid(unsafe_code)]
#![deny(missing_docs)]
// What could panic is refused: a wrong program, proof or file is a value of an error.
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

mod command;
mod deployment;
mod digest;
mod file;
mod hash;
mod instance;
mod outcome;
mod refusal;
mod release;
mod rule;
mod sample;
mod show;

pub use command::run;
pub use deployment::{Deployment, Use, World};
pub use digest::digest_of;
pub use hash::{HASHES, Hash, Hashing, hash_named};
pub use instance::Instance;
pub use outcome::Outcome;
pub use refusal::Refusal;
pub use release::{Goal, ITEMS, Release, THEOREMS, Theorem, theorems};
pub use rule::Input;
pub use sample::{ProverWorld, Random, System};
