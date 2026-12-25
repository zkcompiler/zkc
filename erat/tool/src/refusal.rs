//! Why a release or an instance is not served.

use erat_code::{Digest, Key, ReadError};
use erat_run::{End, Refused};
use num_bigint::BigUint;
use std::fmt;

/// Why nothing is run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refusal {
    /// A line of a file of a release that is not as such a line is written.
    Line {
        /// The file.
        file: &'static str,
        /// The number of the line, from one.
        number: usize,
    },
    /// A file of a release of too many lines.
    Lines(&'static str),
    /// No item of the release has a digest.
    NoItem(Digest),
    /// The item with a digest is not the canonical bytes of what the digest is named as.
    Item(Digest, ReadError),
    /// The program with a digest is too large when it is written whole.
    Large(Digest),
    /// An item that no theorem of the release leads to.
    Unused(Digest),
    /// A release that names no theorem.
    NoTheorem,
    /// Another language than the one that is run here.
    Language(BigUint),
    /// A format of values that is not known.
    Format(BigUint),
    /// A proof that is not carried by a line.
    Carrier,
    /// Uses of units that are not in the order of their keys, or two under one key.
    Order(Key),
    /// A use that does not answer what its unit leaves open, or of a unit for something else.
    Use(Key),
    /// A kind of messages without a commitment, or a commitment to no kind.
    Kind(Key),
    /// Another number of pins than there are uses.
    Pins,
    /// The unit of a use declares something else here than the pin says.
    Declarations(Key),
    /// The unit of a use means something else here than the pin says.
    Meaning(Key),
    /// A program that does not take a tag, a claim and a proof or a witness, or gives something
    /// else than a verifier or a prover does.
    Shape(Digest),
    /// What the units or the interpreter refuse, or why the types of a program are not known.
    Run(End),
}

impl From<End> for Refusal {
    fn from(why: End) -> Self {
        Self::Run(why)
    }
}

impl From<Refused> for Refusal {
    fn from(why: Refused) -> Self {
        Self::Run(why.into())
    }
}

/// The key of a use as text where its bytes are printable.
struct Name<'a>(&'a Key);

impl fmt::Display for Name<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "`{}`", self.0.0.0.escape_ascii())
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Line { file, number } => write!(f, "the line {number} of {file} is no such line"),
            Self::Lines(file) => write!(f, "{file} has too many lines"),
            Self::NoItem(digest) => write!(f, "the release has nothing with the digest {digest}"),
            Self::Item(digest, why) => write!(f, "the item {digest}: {why}"),
            Self::Large(digest) => write!(f, "the program at {digest} is too large"),
            Self::Unused(digest) => write!(f, "no theorem of the release leads to {digest}"),
            Self::NoTheorem => f.write_str("the release names no theorem"),
            Self::Language(_) => f.write_str("another language than the one that is run here"),
            Self::Format(_) => f.write_str("another format of values than the one that is known"),
            Self::Carrier => f.write_str("the proofs of the instance are not carried by a line"),
            Self::Order(key) => write!(f, "the use {} is not in its order", Name(key)),
            Self::Use(key) => write!(f, "the use {} does not fit its unit", Name(key)),
            Self::Kind(key) => {
                let name = Name(key);
                write!(
                    f,
                    "{name} is a kind with no commitment, or a commitment to no kind"
                )
            }
            Self::Pins => f.write_str("the deployment has another number of pins than uses"),
            Self::Declarations(key) => {
                let name = Name(key);
                write!(
                    f,
                    "the unit of {name} declares something else than its pin says"
                )
            }
            Self::Meaning(key) => {
                let name = Name(key);
                write!(
                    f,
                    "the unit of {name} means something else than its pin says"
                )
            }
            Self::Shape(digest) => {
                write!(
                    f,
                    "the program at {digest} is no verifier or prover of the instance"
                )
            }
            Self::Run(End::Refused(why)) => why.fmt(f),
            Self::Run(End::NotRun(why)) => f.write_str(why),
            Self::Run(end) => end.fmt(f),
        }
    }
}

impl std::error::Error for Refusal {}
