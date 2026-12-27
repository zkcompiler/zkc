//! How a run ends without a result.

use core::fmt;
use erat_code::{Key, OperationKey};
use num_bigint::BigUint;

/// A result, or how the run ended without one.
pub type Run<T> = Result<T, End>;

/// The end of a run that has no result. The first three are ends of Lean's meaning; the others are
/// of this side alone and say nothing of what the meaning is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum End {
    /// The program rejected.
    Reject,
    /// The program stopped: a domain condition of a primitive failed.
    Stop,
    /// The program is no checked code: something in it is out of scope or of another type.
    Fault(&'static str),
    /// The run was asked for something that is not served here.
    Refused(Refused),
    /// The run needs what this machine does not give it: a count above those that it has, or memory
    /// for the bytes of an element.
    NotRun(&'static str),
    /// A sample has no value: the source of random bytes fails, or gives none that is one.
    NoSample(&'static str),
}

/// What a run is refused for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused {
    /// A unit that is not known at the version, at the arguments, or with what it is to declare.
    Unit {
        /// The name of the unit.
        name: Key,
        /// The version that is asked for.
        version: BigUint,
    },
    /// Something that the code declares and no unit in use declares alike, or a primitive type that
    /// an instance names and no unit in use declares.
    Declaration(Key),
    /// An operation that nothing answers.
    Operation(OperationKey),
    /// Something that two uses of a deployment declare.
    Twice(Key),
    /// Something that a use of a deployment declares under a name of the core.
    Core(Key),
    /// Something that a unit in use is written over and that none declares alike.
    Over(Key),
    /// A kind of messages that the code declares or that a unit in use is written over, and that no
    /// commitment in use serves in the same words.
    Kind(Key),
    /// A hash asked at a type that may hold a handle, or for a reply that is not bytes.
    NotBytes(OperationKey),
    /// A hash function that is not known.
    Hash(Key),
    /// Another number of naturals than the code takes.
    Naturals,
    /// Another number of arguments than the code takes.
    Arguments,
    /// The argument at a position is not the format of a value of its type.
    Argument(usize),
    /// A natural or a string of more bytes than the limit of the run, or a sequence of more items;
    /// an argument of a unit in use, or the greatest natural below the size of a primitive type,
    /// whether or not it is a value, that has more bytes; or more items in all the sequences of a
    /// value that is read, of the reply of a hash or of a sample.
    Limit,
    /// Bodies are run in each other deeper than [`crate::DEPTH`], or an operation is asked at a
    /// type that is deeper than [`crate::TYPE_DEPTH`].
    Depth,
}

struct OperationName<'a>(&'a OperationKey);

impl fmt::Display for OperationName<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            OperationKey::Declared { key } => key.fmt(f),
            OperationKey::OfKind { kind, operation } => {
                write!(f, "{operation:?} of the kind {kind}")
            }
        }
    }
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unit { name, version } if version.bits() <= 64 => {
                write!(
                    f,
                    "no unit {name} is known at this version, {version}, with these arguments \
                     and declarations"
                )
            }
            Self::Unit { name, .. } => write!(f, "no unit {name} is known at this version"),
            Self::Declaration(key) => {
                write!(f, "no unit in use declares {key} as the program does")
            }
            Self::Operation(key) => write!(f, "nothing answers {}", OperationName(key)),
            Self::Twice(key) => write!(f, "two uses declare {key}"),
            Self::Core(key) => write!(f, "a use declares {key}, which is a name of the core"),
            Self::Over(key) => {
                write!(
                    f,
                    "no unit in use declares {key} as another is written over it"
                )
            }
            Self::Kind(key) => {
                write!(
                    f,
                    "no commitment in use serves the kind {key} that the program or a unit is \
                     written over"
                )
            }
            Self::NotBytes(key) => {
                write!(
                    f,
                    "{} takes or replies what is not bytes",
                    OperationName(key)
                )
            }
            Self::Hash(name) => write!(f, "no hash is known by the name {name}"),
            Self::Naturals => f.write_str("another number of naturals than the program takes"),
            Self::Arguments => f.write_str("another number of arguments than the program takes"),
            Self::Argument(position) => {
                write!(f, "the argument {position} is no value of its type")
            }
            Self::Limit => f.write_str("a value above the limit of the run"),
            Self::Depth => f.write_str("bodies or types are nested too deep in each other"),
        }
    }
}

impl fmt::Display for End {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Reject => f.write_str("rejected"),
            Self::Stop => f.write_str("stopped"),
            Self::Fault(what) => write!(f, "faulted: {what}"),
            Self::Refused(what) => write!(f, "refused: {what}"),
            Self::NotRun(what) => write!(f, "not run: {what}"),
            Self::NoSample(what) => write!(f, "no sample: {what}"),
        }
    }
}

impl core::error::Error for End {}
impl core::error::Error for Refused {}

impl From<Refused> for End {
    fn from(what: Refused) -> Self {
        Self::Refused(what)
    }
}
