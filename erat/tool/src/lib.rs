//! Programs in hand, run with the hashes that a deployment names.
//!
//! A [`Deployment`] says which units a program takes its functions and its hashes from, and which
//! hash function computes the operations of each. It makes the bytes that a hash is asked at from
//! an operation by one rule (`rule`), which is the one of the cases that Lean writes
//! (`QuodSchemesTests.Support.RunCases`).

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

mod deployment;
mod digest;
mod hash;
mod rule;
mod sample;

pub use deployment::{Deployment, Use, World};
pub use digest::digest_of;
pub use hash::{HASHES, Hash, hash_named};
pub use sample::{ProverWorld, Random, System};
