//! The rule by which an operation becomes the input of a hash, which stands here alone. In Lean it
//! is `Demonstrandum.HashRule.input`. That the two make the same bytes is not proved: the cases
//! compare them at each operation that a run asks of a hash.
//!
//! The input is the frame of a tag, which says whose operation it is; each argument in pieces; the
//! static naturals and types of the operation; and the number of bytes of its reply. Each part ends
//! where its own bytes say, so no input begins another: that is a theorem of Lean's rule
//! (`Demonstrandum.HashRule.eq_of_prefix`).
//!
//! The pieces of an argument say where it ends without its length in front. So where a line goes
//! on, the next input begins with the bytes that this one has up to the last full piece of the line
//! (`Demonstrandum.HashRule.write_of_front`).
//!
//! Whether an operation has an input is decided at the types that it is asked at: its arguments
//! are to be data and its reply bytes. An operation that is declared at any type may have an input
//! at one type and none at another.

use crate::deployment::Use;
use erat_code::{Canonical, OperationKey};
use erat_run::{Ground, Operation, Refused, Run, Value};
use num_bigint::BigUint;
use std::borrow::Cow;
use std::iter::once;

/// How many bytes a full piece has.
const FULL: usize = 127;

/// What stands before a full piece: the number of its bytes.
const BEFORE_FULL: &[u8] = &[127];

/// An argument in pieces: 127 bytes after their number as long as there are so many, and then what
/// is left, fewer or none, after the number of these.
#[derive(Debug)]
struct Pieces<'a> {
    /// The bytes of the argument.
    bytes: Cow<'a, [u8]>,
    /// The last piece, with the number before it.
    last: Vec<u8>,
}

impl<'a> Pieces<'a> {
    fn new(bytes: Cow<'a, [u8]>) -> Self {
        let (_, left) = bytes.as_chunks::<FULL>();
        let mut last = vec![];
        BigUint::from(left.len()).write(&mut last);
        last.extend(left);
        Self { bytes, last }
    }

    fn strings(&self) -> impl Iterator<Item = &[u8]> {
        let (full, _) = self.bytes.as_chunks::<FULL>();
        full.iter()
            .flat_map(|piece| [BEFORE_FULL, piece])
            .chain(once(&*self.last))
    }
}

/// What a hash is asked at. The bytes of an argument stand where the run holds them.
#[derive(Debug)]
pub struct Input<'a> {
    /// The frame of the tag.
    tag: Vec<u8>,
    arguments: Vec<Pieces<'a>>,
    /// The static values, and the number of bytes of the reply.
    rest: Vec<u8>,
}

impl<'a> Input<'a> {
    /// The input of an operation of a use, whose reply has some number of bytes.
    pub(crate) fn new(of: &Use, operation: &'a Operation<'_>, count: usize) -> Run<Self> {
        let own = tag(of, operation.key);
        let mut framed = vec![];
        BigUint::from(own.len()).write(&mut framed);
        framed.extend(own);
        let strings = operation.argument_strings()?;
        let arguments = strings.into_iter().map(Pieces::new).collect();
        let mut rest = operation.static_bytes()?;
        BigUint::from(count).write(&mut rest);
        Ok(Self {
            tag: framed,
            arguments,
            rest,
        })
    }

    /// Its bytes, in strings that stand one after the other.
    pub fn strings(&self) -> impl Iterator<Item = &[u8]> {
        let arguments = self.arguments.iter().flat_map(Pieces::strings);
        once(&*self.tag).chain(arguments).chain(once(&*self.rest))
    }
}

/// The tag of an operation: the key of the use, the unit with its version, the arguments of the
/// use, and the key of the operation.
fn tag(of: &Use, key: &OperationKey) -> Vec<u8> {
    let used = &of.unit;
    let mut out = vec![];
    used.key.write(&mut out);
    used.unit.write(&mut out);
    used.arguments.write(&mut out);
    key.write(&mut out);
    out
}

/// The number of bytes that fill the type of a reply: sequences of naturals below 256, however
/// deep. The items of all the sequences are taken from how many are `left`, and a reply of more is
/// refused.
pub(crate) fn byte_count(ty: &Ground, key: &OperationKey, left: &mut usize) -> Run<usize> {
    match ty {
        ty if ty.is_byte() => Ok(1),
        Ground::Sequence(..) => {
            let items = ty.items_within(left)?;
            if items.are_bytes() {
                return Ok(items.len());
            }
            let mut total = 0_usize;
            for item in items {
                total = total.saturating_add(byte_count(&item?, key, left)?);
            }
            Ok(total)
        }
        _ => Err(Refused::NotBytes(key.clone()).into()),
    }
}

/// The reply to an operation, of a type that bytes fill, from the bytes in their order.
pub(crate) fn filled(
    ty: &Ground,
    bytes: &mut impl Iterator<Item = u8>,
    operation: &Operation<'_>,
) -> Run<Value> {
    if let Ground::Sequence(..) = ty {
        let types = ty.items()?;
        if types.are_bytes() {
            let taken: Vec<_> = bytes.by_ref().take(types.len()).collect();
            if taken.len() < types.len() {
                return Err(Refused::NotBytes(operation.key.clone()).into());
            }
            return Value::byte_sequence(taken, operation.limit());
        }
        let items = types.map(|item| filled(&item?, bytes, operation));
        return Value::sequence(items.collect::<Run<_>>()?, operation.limit());
    }
    let byte = bytes.next();
    let byte = byte.ok_or_else(|| Refused::NotBytes(operation.key.clone()))?;
    Value::natural(byte, operation.limit())
}
