//! The formats of values: `Demonstrandum.Semantics.Spec.Format` in Lean.

use crate::end::{End, Run};
use crate::ground::Ground;
use crate::natural::{divided, is_zero};
use crate::value::{Text, Value};
use alloc::{rc::Rc, vec, vec::Vec};
use core::borrow::Borrow;
use erat_code::{Canonical, natural_prefix};
use num_bigint::BigUint;

const PRIMITIVE: End = End::NotRun("a value of a primitive type");

/// Add the format of a value at a type to what is in `out`. A value of another type is a fault.
pub fn write_value(ty: &Ground, value: &Value, out: &mut Vec<u8>) -> Run<()> {
    match (ty, value) {
        (Ground::Bool, Value::Bool(value)) => out.push(u8::from(*value)),
        (Ground::Nat, Value::Nat(value)) => value.write(out),
        (Ground::Bounded(bound), Value::Nat(value)) if value < bound => value.write(out),
        (Ground::Bytes, Value::Bytes(text)) => {
            let bytes = text.as_slice();
            BigUint::from(bytes.len()).write(out);
            out.extend_from_slice(bytes);
        }
        (Ground::Sequence(length, ..), Value::Sequence(items)) if items.len() == *length => {
            let types = (0..*length).map(|place| ty.item(place));
            return write_items(types, items, out);
        }
        (Ground::Tuple(types), Value::Tuple(items)) if items.len() == types.len() => {
            return write_items(types.iter().map(Ok), items, out);
        }
        (Ground::Variant(cases), Value::Inject(position, payload)) => {
            BigUint::from(*position).write(out);
            let ty = cases.get(*position).ok_or(End::Fault("no such case"));
            return write_value(ty?, payload, out);
        }
        (Ground::Handle(label), Value::Handle(other, _)) if label == other => {}
        (Ground::Primitive(_), _) => return Err(PRIMITIVE),
        _ => return Err(End::Fault("a value of another type")),
    }
    Ok(())
}

/// The formats of some values, one after the other.
fn write_items<T: Borrow<Ground>>(
    types: impl Iterator<Item = Run<T>>,
    items: &[Value],
    out: &mut Vec<u8>,
) -> Run<()> {
    for (ty, item) in types.zip(items) {
        write_value(ty?.borrow(), item, out)?;
    }
    Ok(())
}

/// The value of a type at the front of some bytes, and the bytes after it; nothing where no
/// value stands there.
pub fn read_value<'a>(ty: &Ground, bytes: &'a [u8]) -> Run<Option<(Value, &'a [u8])>> {
    match ty {
        Ground::Bool | Ground::Nat | Ground::Bounded(_) | Ground::Bytes => Ok(plain(ty, bytes)),
        Ground::Sequence(length, ..) => {
            let types = (0..*length).map(|place| ty.item(place));
            read_items(types, Value::sequence, bytes)
        }
        Ground::Tuple(types) => read_items(types.iter().map(Ok), Value::tuple, bytes),
        Ground::Variant(cases) => read_case(cases, bytes),
        Ground::Handle(_) => Ok(None),
        Ground::Primitive(_) => Err(PRIMITIVE),
    }
}

/// The value of a type that holds no other.
fn plain<'a>(ty: &Ground, bytes: &'a [u8]) -> Option<(Value, &'a [u8])> {
    if matches!(ty, Ground::Bool) {
        return match bytes.split_first()? {
            (0, rest) => Some((Value::Bool(false), rest)),
            (1, rest) => Some((Value::Bool(true), rest)),
            _ => None,
        };
    }
    let (value, rest) = natural_prefix(bytes)?;
    match ty {
        Ground::Bounded(bound) if value >= *bound => None,
        // The natural is the length of the string.
        Ground::Bytes => {
            let (text, rest) = rest.split_at_checked(usize::try_from(value).ok()?)?;
            Some((Value::Bytes(Text::new(text.to_vec())), rest))
        }
        _ => Some((Value::Nat(value), rest)),
    }
}

/// The values of some types, one after the other, as one value.
fn read_items<T: Borrow<Ground>>(
    types: impl Iterator<Item = Run<T>>,
    whole: fn(Vec<Value>) -> Value,
    mut bytes: &[u8],
) -> Run<Option<(Value, &[u8])>> {
    let mut items = vec![];
    for ty in types {
        let Some((item, rest)) = read_value(ty?.borrow(), bytes)? else {
            return Ok(None);
        };
        items.push(item);
        bytes = rest;
    }
    Ok(Some((whole(items), bytes)))
}

/// The case of a variant: its position and then its payload.
fn read_case<'a>(cases: &[Ground], bytes: &'a [u8]) -> Run<Option<(Value, &'a [u8])>> {
    let position = natural_prefix(bytes);
    let position = position.and_then(|(place, rest)| Some((usize::try_from(place).ok()?, rest)));
    let found = position.and_then(|(place, rest)| Some((place, cases.get(place)?, rest)));
    let Some((place, ty, rest)) = found else {
        return Ok(None);
    };
    let payload = read_value(ty, rest)?;
    Ok(payload.map(|(payload, rest)| (Value::Inject(place, Rc::new(payload)), rest)))
}

/// The value at the front of a string with the rest of the string, as the variant that
/// `format.read` gives. The rest shares the bytes of the string.
pub(crate) fn read_text(ty: &Ground, text: &Text) -> Run<Value> {
    let bytes = text.as_slice();
    Ok(match read_value(ty, bytes)? {
        None => Value::none(),
        Some((value, rest)) => {
            let rest = text.after(bytes.len().saturating_sub(rest.len()));
            Value::some(Value::tuple(vec![value, Value::Bytes(rest)]))
        }
    })
}

/// A coin of a type from bytes: they are one natural, the low byte first, reduced by the size of
/// the type. Only where that is uniform enough: the size divides the number of strings of this
/// length, or its square is at most that number.
pub(crate) fn reduced_coin(ty: &Ground, bytes: &[u8]) -> Run<Option<Value>> {
    Ok(match ty {
        Ground::Bool => reduced(bytes, &2_u8.into()).map(|drawn| Value::Bool(!is_zero(&drawn))),
        Ground::Bounded(bound) => reduced(bytes, bound).map(Value::Nat),
        Ground::Primitive(_) => return Err(PRIMITIVE),
        _ => None,
    })
}

/// The natural of some bytes reduced by a size, where they reduce to it.
fn reduced(bytes: &[u8], size: &BigUint) -> Option<BigUint> {
    let root = BigUint::from(16_u8).pow(u32::try_from(bytes.len()).ok()?);
    let (_, rest) = divided(&root.pow(2), size)?;
    if !is_zero(&rest) && *size > root {
        return None;
    }
    let (_, drawn) = divided(&BigUint::from_bytes_le(bytes), size)?;
    Some(drawn)
}
