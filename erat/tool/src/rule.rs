//! The rule by which an operation becomes the input of a hash, which stands here alone.
//!
//! The input is the frame of a tag, which says whose operation it is; the static naturals and
//! types of the operation; the number of bytes of its reply; and the frame of the format of each
//! argument. Each part ends where its own bytes say. So the input has all that the operation is.

use crate::deployment::Use;
use erat_code::{Canonical, OperationDecl, OperationKey, Size, Ty, TypeClass};
use erat_run::{Ground, Operation, Refused, Run, Value};
use num_bigint::BigUint;

/// The tag of an operation: the key of the use, the unit with its version, the arguments of the use,
/// and the key of the operation.
fn tag(of: &Use, key: &OperationKey) -> Vec<u8> {
    let erat_run::Use {
        key: name,
        unit,
        arguments,
        ..
    } = &of.unit;
    let mut out = vec![];
    name.write(&mut out);
    BigUint::from(unit.name.len()).write(&mut out);
    out.extend_from_slice(unit.name.as_bytes());
    BigUint::from(unit.version).write(&mut out);
    arguments.write(&mut out);
    key.write(&mut out);
    out
}

/// The input of an operation of a use, whose reply has some number of bytes.
pub(crate) fn input(of: &Use, operation: &Operation<'_>, count: usize) -> Run<Vec<u8>> {
    let tag = tag(of, operation.key);
    let mut out = vec![];
    BigUint::from(tag.len()).write(&mut out);
    out.extend(tag);
    operation.write_statics(&mut out)?;
    BigUint::from(count).write(&mut out);
    operation.write_arguments(&mut out)?;
    Ok(out)
}

/// Whether an operation, as it is declared, takes data alone and replies bytes: the operations
/// that have an input.
pub(crate) fn has_input(declared: &OperationDecl) -> bool {
    let classes = &declared.statics.types;
    declared.parameters.iter().all(|ty| is_data(ty, classes)) && is_bytes(&declared.reply)
}

fn is_data(ty: &Ty, classes: &[TypeClass]) -> bool {
    match ty {
        Ty::Handle { .. } => false,
        Ty::Parameter { position, .. } => usize::try_from(position)
            .ok()
            .and_then(|position| classes.get(position))
            .is_some_and(|class| *class != TypeClass::Any),
        Ty::Sequence { item, .. } => is_data(item, classes),
        Ty::Tuple { items: types } | Ty::Variant { cases: types } => {
            types.iter().all(|ty| is_data(ty, classes))
        }
        _ => true,
    }
}

/// Whether a type is sequences of naturals below 256, however deep: a string of bytes fills it.
fn is_bytes(ty: &Ty) -> bool {
    match ty {
        Ty::Bounded { bound } => is_256(bound),
        Ty::Sequence { item, .. } => is_bytes(item),
        _ => false,
    }
}

fn is_256(size: &Size) -> bool {
    matches!(size.terms.as_slice(), [one] if one.coefficient == 256_u16.into()
        && one.atoms.is_empty() && one.exponent.terms.is_empty())
}

/// The number of bytes that fill the type of a reply. A type may say that it has more items than a
/// machine holds, and items of no bytes are items too: so those of every sequence are taken from
/// how many are `left`, and a reply of more is refused.
pub(crate) fn byte_count(ty: &Ground, key: &OperationKey, left: &mut usize) -> Run<usize> {
    match ty {
        Ground::Bounded(bound) if *bound == 256_u16.into() => Ok(1),
        Ground::Sequence(length, ..) => {
            *left = left.checked_sub(*length).ok_or(Refused::Limit)?;
            let mut total = 0_usize;
            for place in 0..*length {
                total = total.saturating_add(byte_count(&ty.item(place)?, key, left)?);
            }
            Ok(total)
        }
        _ => Err(Refused::NotBytes(key.clone()).into()),
    }
}

/// The value of a type that bytes fill, in their order.
pub(crate) fn filled(
    ty: &Ground,
    bytes: &mut impl Iterator<Item = u8>,
    key: &OperationKey,
) -> Run<Value> {
    if let Ground::Sequence(length, ..) = ty {
        let item = |place| filled(&ty.item(place)?, bytes, key);
        return Ok(Value::sequence((0..*length).map(item).collect::<Run<_>>()?));
    }
    let byte = bytes.next().ok_or_else(|| Refused::NotBytes(key.clone()))?;
    Ok(Value::Nat(byte.into()))
}
