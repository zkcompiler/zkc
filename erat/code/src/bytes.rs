//! The frame of canonical bytes: naturals, bytes, lists, Booleans and the version, as
//! `Quod.Bytes.Natural` and `Quod.Bytes.Frame` define them.

use alloc::{boxed::Box, vec, vec::Vec};
use core::fmt;
use num_bigint::BigUint;

/// The version of the form, which is the first natural of stored bytes.
const VERSION: u8 = 0;

/// How deep records and cases may be nested in each other. Each value that is a record or a case
/// counts as one level while its parts are read, and a natural, a list or bytes count as none. So
/// a branch in an arm of a branch is two levels, the statement and the body that holds it, and 61
/// branches in each other are read; a filler of a filler is one level, and 124 are read. The
/// programs of the schemes are at most 22 levels deep.
///
/// Deeper code is refused, with [`ReadError::TooDeep`], and never read as other code. A tree that
/// was read is no deeper than this, so all that recurses over it has a bounded stack: a thread's
/// usual 2 MiB hold it in a build without optimisation too.
pub const DEPTH: usize = 128;

/// Why bytes were not read, which is printed in a line whatever the bytes are. All but
/// [`ReadError::TooDeep`] are Lean's `ReadError` of the same name, and are given for the same
/// bytes. Lean's `notText` has no case here: code in hand holds no text.
#[derive(Clone, PartialEq, Eq)]
pub enum ReadError {
    /// The bytes end inside a value.
    Truncated,
    /// A natural has a longer form than its shortest.
    LongNatural,
    /// A tag names no case of the kind of value that is read.
    UnknownTag {
        /// The kind of value, as Lean names it.
        kind: &'static str,
        /// The tag that was read.
        tag: BigUint,
    },
    /// The bytes were written in another version of the form.
    Version(BigUint),
    /// A value was read and this many bytes are left.
    Trailing(usize),
    /// Records and cases are nested deeper than [`DEPTH`]. Lean's reader has no such limit: the
    /// bytes may be canonical, and this reader does not read them.
    TooDeep,
}

/// A natural as a refusal prints it: its digits, or for a long one how long it is. A natural
/// that bytes hold may have as many digits as there are bytes, and to print them takes time that
/// grows with the square of their number.
struct Short<'a>(&'a BigUint);

impl fmt::Display for Short<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0.bits() {
            0..=128 => write!(f, "{}", self.0),
            bits => write!(f, "(a natural of {bits} bits)"),
        }
    }
}

impl fmt::Display for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Truncated => f.write_str("the bytes end inside a value"),
            Self::LongNatural => f.write_str("a natural is not in its shortest form"),
            Self::UnknownTag { kind, tag } => write!(f, "no {kind} has the tag {}", Short(tag)),
            Self::Version(found) => {
                write!(f, "the bytes are of the version {}", Short(found))
            }
            Self::Trailing(left) => write!(f, "{left} bytes are left after the value"),
            Self::TooDeep => write!(f, "not read: nested deeper than {DEPTH}"),
        }
    }
}

impl fmt::Debug for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ReadError({self})")
    }
}

impl core::error::Error for ReadError {}

/// What was read, or why nothing was.
pub type Result<T> = core::result::Result<T, ReadError>;

/// Bytes as they are printed: two hexadecimal digits in lower case for each.
#[derive(Debug, Clone, Copy)]
pub struct Hex<'a>(pub &'a [u8]);

impl fmt::Display for Hex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

/// Bytes that are read from the front. After a refusal it stands at no particular place.
#[derive(Debug)]
pub struct Reader<'a> {
    left: &'a [u8],
    depth: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self {
            left: bytes,
            depth: 0,
        }
    }

    /// Enter a record or a case, whose parts are read before [`Self::leave`].
    pub(crate) fn enter(&mut self) -> Result<()> {
        if self.depth >= DEPTH {
            return Err(ReadError::TooDeep);
        }
        self.depth = self.depth.saturating_add(1);
        Ok(())
    }

    pub(crate) fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    /// The digits of a natural, base 128, the low digit first, each but the last with its high
    /// bit set. A last digit of zero after others is a longer form of a smaller natural.
    fn digits(&mut self) -> Result<&'a [u8]> {
        let end = self.left.iter().position(|byte| *byte < 128);
        let (digits, rest) = end
            .and_then(|end| self.left.split_at_checked(end.saturating_add(1)))
            .ok_or(ReadError::Truncated)?;
        if digits.len() > 1 && digits.last() == Some(&0) {
            return Err(ReadError::LongNatural);
        }
        self.left = rest;
        Ok(digits)
    }

    fn natural(&mut self) -> Result<BigUint> {
        self.digits().map(big)
    }

    /// The tag of a case, of which there are fewer than 256: the tag, or why no case has it.
    pub(crate) fn tag(&mut self) -> Result<core::result::Result<u8, BigUint>> {
        let digits = self.digits()?;
        Ok(small(digits)
            .and_then(|tag| u8::try_from(tag).ok())
            .ok_or_else(|| big(digits)))
    }

    /// A count of items or a length: one above the bytes that are left is refused, since each
    /// item has a byte.
    fn count(&mut self) -> Result<usize> {
        let count = small(self.digits()?);
        count
            .filter(|count| *count <= self.left.len())
            .ok_or(ReadError::Truncated)
    }

    /// Some bytes, of a number that the kind of value says.
    pub(crate) fn fixed<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (here, rest) = self.left.split_first_chunk().ok_or(ReadError::Truncated)?;
        self.left = rest;
        Ok(*here)
    }

    fn bytes(&mut self) -> Result<&'a [u8]> {
        let count = self.count()?;
        let (here, rest) = self
            .left
            .split_at_checked(count)
            .ok_or(ReadError::Truncated)?;
        self.left = rest;
        Ok(here)
    }
}

/// The value of digits, if a `usize` holds it.
fn small(digits: &[u8]) -> Option<usize> {
    digits.iter().rev().try_fold(0_usize, |high, digit| {
        high.checked_mul(128)?.checked_add(usize::from(digit & 127))
    })
}

/// The value of digits.
fn big(digits: &[u8]) -> BigUint {
    if let Some(value) = small(digits) {
        return value.into();
    }
    let digits: Vec<u8> = digits.iter().map(|digit| digit & 127).collect();
    BigUint::from_radix_le(&digits, 128).unwrap_or_default()
}

/// Write the digits of a natural that a `usize` holds.
fn write_count(count: usize, out: &mut Vec<u8>) {
    let [low, ..] = count.to_le_bytes();
    let rest = count >> 7;
    if rest == 0 {
        out.push(low);
    } else {
        out.push(low | 128);
        write_count(rest, out);
    }
}

/// The natural at the front of some bytes, and the bytes after it; none where no natural in its
/// shortest form stands there. It is the one reader of naturals, for the formats of values.
pub fn natural_prefix(bytes: &[u8]) -> Option<(BigUint, &[u8])> {
    let mut from = Reader::new(bytes);
    let value = from.natural().ok()?;
    Some((value, from.left))
}

/// A value with canonical bytes.
pub trait Canonical: Sized {
    /// The value that stands at the front of the bytes.
    fn read(from: &mut Reader<'_>) -> Result<Self>;

    /// The canonical bytes of the value, after what is in `out`.
    fn write(&self, out: &mut Vec<u8>);
}

impl<'a> Reader<'a> {
    /// The bytes after the version.
    fn stored(bytes: &'a [u8]) -> Result<Self> {
        let mut from = Self::new(bytes);
        let version = from.natural()?;
        if version == BigUint::from(VERSION) {
            Ok(from)
        } else {
            Err(ReadError::Version(version))
        }
    }

    /// The value that all the bytes are.
    fn whole<T: Canonical>(mut self) -> Result<T> {
        let value = T::read(&mut self)?;
        if self.left.is_empty() {
            Ok(value)
        } else {
            Err(ReadError::Trailing(self.left.len()))
        }
    }
}

/// The value whose stored bytes these are: the version, the value, and no byte left.
pub fn decode<T: Canonical>(bytes: &[u8]) -> Result<T> {
    Reader::stored(bytes)?.whole()
}

/// What it is whose bytes are hashed. Its number is the byte that stands before them, so no two of
/// two kinds have the same bytes hashed (`Quod.Datum.partInput`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum ItemKind {
    /// A definition.
    Definition = 0,
    /// A package.
    Package = 1,
    /// A definition in use, as a [`Node`](crate::Node).
    DefinitionNode = 2,
    /// A package in use, as a [`Node`](crate::Node).
    PackageNode = 3,
    /// The record of an instance.
    Instance = 4,
    /// What a unit declares at a use, and what it is written over.
    Declarations = 5,
    /// The digest of an instance, which is hashed for the tag of a run.
    Run = 6,
}

/// The value whose bytes were hashed as these: the version, the byte that says what follows, the
/// value, and no byte left.
pub fn decode_item<T: Canonical>(kind: ItemKind, bytes: &[u8]) -> Result<T> {
    let mut from = Reader::stored(bytes)?;
    let [found] = from.fixed()?;
    if found == kind as u8 {
        from.whole()
    } else {
        Err(ReadError::UnknownTag {
            kind: "item of the kind that is asked for",
            tag: found.into(),
        })
    }
}

/// The stored bytes of a value: the version, then its canonical bytes.
pub fn encode<T: Canonical>(value: &T) -> Vec<u8> {
    let mut out = vec![];
    BigUint::from(VERSION).write(&mut out);
    value.write(&mut out);
    out
}

/// The bytes that are hashed for a value: the version, the byte that says what follows, then the
/// canonical bytes of the value.
pub fn encode_item<T: Canonical>(kind: ItemKind, value: &T) -> Vec<u8> {
    let mut out = vec![];
    BigUint::from(VERSION).write(&mut out);
    out.push(kind as u8);
    value.write(&mut out);
    out
}

impl Canonical for BigUint {
    fn read(from: &mut Reader<'_>) -> Result<Self> {
        from.natural()
    }
    fn write(&self, out: &mut Vec<u8>) {
        if let Ok(small) = usize::try_from(self) {
            return write_count(small, out);
        }
        let mut digits = self.to_radix_le(128);
        let last = digits.pop();
        out.extend(digits.into_iter().map(|digit| digit | 128));
        out.extend(last);
    }
}

impl Canonical for bool {
    fn read(from: &mut Reader<'_>) -> Result<Self> {
        match from.tag()? {
            Ok(0) => Ok(false),
            Ok(1) => Ok(true),
            Ok(tag) => Err(ReadError::UnknownTag {
                kind: "Boolean",
                tag: tag.into(),
            }),
            Err(tag) => Err(ReadError::UnknownTag {
                kind: "Boolean",
                tag,
            }),
        }
    }
    fn write(&self, out: &mut Vec<u8>) {
        out.push(u8::from(*self));
    }
}

/// A list: its count, then its items. It grows as items are read, not by the count.
impl<T: Canonical> Canonical for Vec<T> {
    fn read(from: &mut Reader<'_>) -> Result<Self> {
        let mut items = vec![];
        for _ in 0..from.count()? {
            items.push(T::read(from)?);
        }
        Ok(items)
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_count(self.len(), out);
        self.iter().for_each(|item| item.write(out));
    }
}

impl<A: Canonical, B: Canonical> Canonical for (A, B) {
    fn read(from: &mut Reader<'_>) -> Result<Self> {
        Ok((A::read(from)?, B::read(from)?))
    }
    fn write(&self, out: &mut Vec<u8>) {
        self.0.write(out);
        self.1.write(out);
    }
}

impl<T: Canonical> Canonical for Box<T> {
    fn read(from: &mut Reader<'_>) -> Result<Self> {
        T::read(from).map(Self::new)
    }
    fn write(&self, out: &mut Vec<u8>) {
        (**self).write(out);
    }
}

/// A sequence of bytes that code holds as a value.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Bytes(pub Vec<u8>);

impl Canonical for Bytes {
    fn read(from: &mut Reader<'_>) -> Result<Self> {
        Ok(Self(from.bytes()?.to_vec()))
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_count(self.0.len(), out);
        out.extend(&self.0);
    }
}
