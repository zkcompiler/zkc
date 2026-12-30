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
//! (`Demonstrandum.HashRule.write_of_front`), and a hash goes on from there ([`Front`]).
//!
//! Whether an operation has an input is decided at the types that it is asked at: its arguments
//! are to be data and its reply bytes. An operation that is declared at any type may have an input
//! at one type and none at another.

use crate::deployment::Use;
use crate::hash::{Hash, Hashing};
use erat_code::{Canonical, OperationKey};
use erat_run::{Ground, Operation, Refused, Run, Text, Value};
use num_bigint::BigUint;

/// How many bytes a full piece has.
const FULL: usize = 127;

/// What stands before a full piece: the number of its bytes.
const BEFORE_FULL: &[u8] = &[127];

/// What takes the bytes of an input, string by string.
type Take<'t> = &'t mut dyn FnMut(&[u8]);

/// Give the full pieces of an argument without some first ones: 127 bytes after their number as
/// long as there are so many.
fn full_pieces(argument: &[u8], without: usize, take: Take<'_>) {
    let (full, _) = argument.as_chunks::<FULL>();
    for piece in full.iter().skip(without) {
        take(BEFORE_FULL);
        take(piece);
    }
}

/// Give the last piece of an argument: what is left after the full ones, fewer bytes or none, after
/// the number of these.
fn last_piece(argument: &[u8], take: Take<'_>) {
    let (_, left) = argument.as_chunks::<FULL>();
    let mut last = vec![];
    BigUint::from(left.len()).write(&mut last);
    last.extend(left);
    take(&last);
}

/// What a hash is asked at.
#[derive(Debug)]
pub struct Input {
    /// The frame of the tag.
    pub(crate) tag: Vec<u8>,
    /// The bytes of each argument, where the run holds them.
    arguments: Vec<Text>,
    /// The static values, and the number of bytes of the reply.
    rest: Vec<u8>,
}

impl Input {
    /// The input of an operation of a use, whose reply has some number of bytes.
    pub(crate) fn new(of: &Use, operation: &Operation<'_>, count: usize) -> Run<Self> {
        let own = tag(of, operation.key);
        let mut framed = vec![];
        BigUint::from(own.len()).write(&mut framed);
        framed.extend(own);
        let arguments = operation.argument_strings()?;
        let mut rest = operation.static_bytes()?;
        BigUint::from(count).write(&mut rest);
        Ok(Self {
            tag: framed,
            arguments,
            rest,
        })
    }

    /// Give its bytes, in strings that stand one after the other.
    pub fn strings(&self, take: Take<'_>) {
        take(&self.tag);
        full_pieces(&self.first().bytes(), 0, take);
        self.behind_front(take);
    }

    /// The first argument; no bytes where there is none.
    fn first(&self) -> Text {
        self.arguments.first().cloned().unwrap_or_default()
    }

    /// Give what stands behind the full pieces of the first argument.
    fn behind_front(&self, take: Take<'_>) {
        for (place, argument) in self.arguments.iter().enumerate() {
            let argument = argument.bytes();
            if place > 0 {
                full_pieces(&argument, 0, take);
            }
            last_piece(&argument, take);
        }
        take(&self.rest);
    }
}

/// What a hash keeps of the last input of an operation: its state behind the frame of the tag and
/// the full pieces of the first argument. A line has a whole claim in it and is asked at each block
/// of coins, and as it goes on these stay at the front.
#[derive(Debug)]
pub(crate) struct Front {
    /// The state behind the frame of the tag alone.
    tagged: Box<dyn Hashing>,
    /// The first argument.
    first: Text,
    /// The state behind the full pieces of that argument.
    state: Box<dyn Hashing>,
}

impl Front {
    /// What a hash keeps before any argument of the operation that an input is of.
    pub(crate) fn new(hash: &Hash, input: &Input) -> Self {
        let mut tagged = (hash.start)();
        tagged.take(&input.tag);
        Self {
            first: Text::default(),
            state: tagged.copied(),
            tagged,
        }
    }

    /// How many full pieces of an argument the state is behind, where the argument begins with all
    /// that it is behind.
    fn pieces_of(&self, argument: &[u8]) -> Option<usize> {
        let first = self.first.bytes();
        let (full, _) = first.as_chunks::<FULL>();
        let (count, full) = (full.len(), full.as_flattened());
        let front = argument.get(..full.len())?;
        // A line that goes on stands where it stood, and is not read again to be compared.
        let begins = std::ptr::eq(front, full) || front == full;
        begins.then_some(count)
    }

    /// As many bytes as asked of the hash at an input of the same operation. What the state went
    /// through is not hashed again where the input begins with it.
    pub(crate) fn output(&mut self, input: &Input, count: usize) -> Vec<u8> {
        let first = input.first();
        let done = self.pieces_of(&first.bytes()).unwrap_or_else(|| {
            self.state = self.tagged.copied();
            0
        });
        full_pieces(&first.bytes(), done, &mut |string| self.state.take(string));
        self.first = first;
        let mut state = self.state.copied();
        input.behind_front(&mut |string| state.take(string));
        state.give(count)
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
