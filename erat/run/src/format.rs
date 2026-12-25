//! The formats of values: `Demonstrandum.Semantics.Spec.Format` in Lean.

use crate::end::{End, Run};
use crate::ground::Ground;
use crate::natural::{divided, is_zero};
use crate::value::{Text, Value};
use alloc::{rc::Rc, vec, vec::Vec};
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
            for (place, item) in items.iter().enumerate() {
                write_value(&ty.item(place)?, item, out)?;
            }
        }
        (Ground::Tuple(types), Value::Tuple(items)) if items.len() == types.len() => {
            for (ty, item) in types.iter().zip(items.iter()) {
                write_value(ty, item, out)?;
            }
        }
        (Ground::Variant(cases), Value::Inject(position, payload)) => {
            let ty = cases.get(*position).ok_or(End::Fault("no such case"))?;
            BigUint::from(*position).write(out);
            write_value(ty, payload, out)?;
        }
        (Ground::Handle(label), Value::Handle(other, _)) if label == other => {}
        (Ground::Primitive(_), _) => return Err(PRIMITIVE),
        _ => return Err(End::Fault("a value of another type")),
    }
    Ok(())
}

/// The value of a type at the front of some bytes, and the bytes after it; nothing where no
/// value stands there.
pub fn read_value<'a>(ty: &Ground, bytes: &'a [u8]) -> Run<Option<(Value, &'a [u8])>> {
    /// What was read, or the answer that nothing was.
    macro_rules! read {
        ($read:expr) => {
            match $read {
                Some(read) => read,
                None => return Ok(None),
            }
        };
    }
    Ok(Some(match ty {
        Ground::Bool => match bytes.split_first() {
            Some((0, rest)) => (Value::Bool(false), rest),
            Some((1, rest)) => (Value::Bool(true), rest),
            _ => return Ok(None),
        },
        Ground::Nat => {
            let (value, rest) = read!(natural_prefix(bytes));
            (Value::Nat(value), rest)
        }
        Ground::Bounded(bound) => {
            let (value, rest) = read!(natural_prefix(bytes).filter(|(value, _)| value < bound));
            (Value::Nat(value), rest)
        }
        Ground::Bytes => {
            let (length, rest) = read!(natural_prefix(bytes));
            let length = read!(usize::try_from(length).ok());
            let (text, rest) = read!(rest.split_at_checked(length));
            (Value::Bytes(Text::new(text.to_vec())), rest)
        }
        Ground::Sequence(length, ..) => {
            let (mut items, mut left) = (vec![], bytes);
            for place in 0..*length {
                let (item, rest) = read!(read_value(&ty.item(place)?, left)?);
                items.push(item);
                left = rest;
            }
            (Value::sequence(items), left)
        }
        Ground::Tuple(types) => {
            let (mut items, mut left) = (vec![], bytes);
            for ty in types {
                let (item, rest) = read!(read_value(ty, left)?);
                items.push(item);
                left = rest;
            }
            (Value::tuple(items), left)
        }
        Ground::Variant(cases) => {
            let (position, rest) = read!(natural_prefix(bytes));
            let position = read!(usize::try_from(position).ok());
            let (payload, rest) = read!(read_value(read!(cases.get(position)), rest)?);
            (Value::Inject(position, Rc::new(payload)), rest)
        }
        Ground::Handle(_) => return Ok(None),
        Ground::Primitive(_) => return Err(PRIMITIVE),
    }))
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
pub(crate) fn reduced_coin(ty: &Ground, bytes: &[u8]) -> Option<Value> {
    let size = match ty {
        Ground::Bool => 2_u8.into(),
        Ground::Bounded(bound) => bound.clone(),
        _ => return None,
    };
    let sixteen = BigUint::from(16_u8).pow(u32::try_from(bytes.len()).ok()?);
    let strings = sixteen.pow(2);
    let (_, rest) = divided(&strings, &size)?;
    if !is_zero(&rest) && size > sixteen {
        return None;
    }
    let (_, drawn) = divided(&BigUint::from_bytes_le(bytes), &size)?;
    Some(match ty {
        Ground::Bool => Value::Bool(!is_zero(&drawn)),
        _ => Value::Nat(drawn),
    })
}
