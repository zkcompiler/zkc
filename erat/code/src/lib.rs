//! Code in hand as data, read from its canonical bytes and written back.
//!
//! Code in hand is a program with everything that fills its slots and packages: a tree with no
//! name to look up. Lean defines it (`Quod.Datum.Resolved`) and its bytes (`Quod.Codec`), and
//! this crate reads the same bytes as the same tree. [`decode`] gives a [`Resolved`] or the
//! reason why some bytes are not the canonical bytes of one, and [`encode`] writes it back.
//!
//! The reader is for bytes of any origin. It allocates only for what it has read, so a count or
//! a length that the bytes claim allocates nothing; and it does not panic. It gives Lean's answer
//! with one exception: it refuses code whose records and cases are nested deeper than [`DEPTH`]
//! levels ([`ReadError::TooDeep`]), which bounds the stack of all that recurses over a tree. Such
//! code is refused and never read as other code; Lean reads it.
//!
//! The crate uses no standard library, only an allocator. Its feature `words` gives the names of
//! what a tree holds, for the tests that compare them with Lean's.

#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]
// What could panic is refused: a wrong input is a value of `ReadError`.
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

mod bytes;
mod code;
mod node;
mod record;
mod table;
#[cfg(feature = "words")]
mod words;

pub use bytes::{
    Bytes, Canonical, DEPTH, Hex, ItemKind, ReadError, Reader, Result, decode, decode_item, encode,
    encode_item, natural_prefix,
};
pub use code::*;
pub use node::{Digest, Node};
pub use record::*;
#[cfg(feature = "words")]
pub use words::Words;
