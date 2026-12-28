//! The rule by which an operation becomes the input of a hash, which stands here alone. In Lean it
//! is `Demonstrandum.HashRule.input`. That the two make the same bytes is not proved: the cases
//! compare them at each operation that a run asks of a hash.
//!
//! The input is the frame of a tag, which says whose operation it is; the static naturals and
//! types of the operation; the number of bytes of its reply; and the frame of the format of each
//! argument. Each part ends where its own bytes say, so no input begins another: that is a theorem
//! of Lean's rule (`Demonstrandum.HashRule.eq_of_prefix`).
//!
//! Whether an operation has an input is decided at the types that it is asked at: its arguments
//! are to be data and its reply bytes. An operation that is declared at any type may have an input
//! at one type and none at another.

use crate::deployment::Use;
use erat_code::{Canonical, OperationKey};
use erat_run::{Ground, Operation, Piece, Refused, Run, Value};
use num_bigint::BigUint;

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

/// The input of an operation of a use, whose reply has some number of bytes, in pieces.
pub(crate) fn input<'a>(
    of: &Use,
    operation: &'a Operation<'_>,
    count: usize,
) -> Run<Vec<Piece<'a>>> {
    let tag = tag(of, operation.key);
    let mut out = vec![];
    BigUint::from(tag.len()).write(&mut out);
    out.extend(tag);
    out.extend(operation.static_bytes()?);
    BigUint::from(count).write(&mut out);
    let mut pieces = vec![out.into()];
    pieces.extend(operation.argument_pieces()?);
    Ok(pieces)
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
