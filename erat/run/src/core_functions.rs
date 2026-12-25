//! The functions of the core: `Demonstrandum.Semantics.Spec.Interpretation` in Lean.

use crate::end::{End, Refused, Run};
use crate::format::{read_text, reduced_coin, write_value};
use crate::ground::Ground;
use crate::natural::{at_place, count, divided, product, sum};
use crate::unit::Call;
use crate::value::{Text, Value};
use alloc::{rc::Rc, vec, vec::Vec};
use num_bigint::BigUint;
use num_traits::CheckedSub;

/// Only a product and a join make a value that grows with the values and not with the program,
/// so only they look at the limit.
fn within(limit: usize, bytes: u64) -> Run<()> {
    if u64::try_from(limit).is_ok_and(|limit| bytes > limit) {
        return Err(Refused::Limit.into());
    }
    Ok(())
}

const STATICS: End = End::Fault("the static values of a function");
const ARGUMENTS: End = End::Fault("the arguments of a function");

/// The result of a function of the core; nothing where the core has none of the name.
pub(crate) fn apply(name: &[u8], call: Call<'_>) -> Option<Run<Value>> {
    let arguments = call.arguments;
    let statics = Statics {
        naturals: call.naturals,
        family: || call.families.first().ok_or(STATICS)?.at(&[]),
    };
    let limit = call.limit;
    Some(match name {
        b"nat.lt" => two(arguments, |left, right| Ok(Value::Bool(left < right))),
        b"nat.add" | b"bounded.add" => {
            two(arguments, |left, right| Ok(Value::Nat(sum(left, right))))
        }
        b"nat.mul" => two(arguments, |left, right| {
            within(limit, left.bits().saturating_add(right.bits()) / 8)?;
            Ok(Value::Nat(product(left, right)))
        }),
        b"bounded.is" => two(arguments, |left, right| Ok(Value::Bool(left == right))),
        b"bounded.pair" => two(arguments, |row, place| {
            let start = product(row, statics.natural(1)?.clone());
            Ok(Value::Nat(sum(start, place)))
        }),
        b"bool.or" | b"bool.and" | b"bool.not" => booleans(name, &arguments),
        b"data.eq" => match arguments.as_slice() {
            [left, right] => Ok(Value::Bool(left == right)),
            _ => Err(ARGUMENTS),
        },
        b"bytes.concat" => join(arguments, limit),
        b"bounded.of" | b"bounded.natural" | b"bounded.left" | b"bounded.split"
        | b"bounded.reverse" | b"bounded.bits" => bounded(name, arguments, statics.naturals),
        b"sequence.get" | b"sequence.item" | b"sequence.update" | b"sequence.append"
        | b"sequence.chunks" => sequence(name, arguments, statics.naturals),
        b"format.write" => match arguments.as_slice() {
            [value] => (statics.family)().and_then(|ty| {
                let mut out = vec![];
                write_value(&ty, value, &mut out)?;
                Ok(Value::Bytes(Text::new(out)))
            }),
            _ => Err(ARGUMENTS),
        },
        b"format.read" => match arguments.as_slice() {
            [Value::Bytes(text)] => (statics.family)().and_then(|ty| read_text(&ty, text)),
            _ => Err(ARGUMENTS),
        },
        b"coin.decode" => match arguments.as_slice() {
            [Value::Bytes(text)] => (statics.family)()
                .map(|ty| reduced_coin(&ty, text.as_slice()).map_or_else(Value::none, Value::some)),
            _ => Err(ARGUMENTS),
        },
        _ => return None,
    })
}

struct Statics<'a, F: Fn() -> Run<Ground>> {
    naturals: &'a [BigUint],
    family: F,
}

impl<F: Fn() -> Run<Ground>> Statics<'_, F> {
    fn natural(&self, position: usize) -> Run<&BigUint> {
        self.naturals.get(position).ok_or(STATICS)
    }
}

fn two(arguments: Vec<Value>, give: impl FnOnce(BigUint, BigUint) -> Run<Value>) -> Run<Value> {
    match <[Value; 2]>::try_from(arguments) {
        Ok([Value::Nat(left), Value::Nat(right)]) => give(left, right),
        _ => Err(ARGUMENTS),
    }
}

fn booleans(name: &[u8], arguments: &[Value]) -> Run<Value> {
    Ok(Value::Bool(match (name, arguments) {
        (b"bool.or", [Value::Bool(left), Value::Bool(right)]) => *left || *right,
        (b"bool.and", [Value::Bool(left), Value::Bool(right)]) => *left && *right,
        (b"bool.not", [Value::Bool(value)]) => !*value,
        _ => return Err(ARGUMENTS),
    }))
}

fn join(arguments: Vec<Value>, limit: usize) -> Run<Value> {
    let Ok([Value::Bytes(left), Value::Bytes(right)]) = <[Value; 2]>::try_from(arguments) else {
        return Err(ARGUMENTS);
    };
    let length = left.as_slice().len().saturating_add(right.as_slice().len());
    within(limit, u64::try_from(length).unwrap_or(u64::MAX))?;
    Ok(Value::Bytes(left.then(&right)))
}

/// The functions of one natural below a bound, the bounds being the static naturals.
fn bounded(name: &[u8], arguments: Vec<Value>, naturals: &[BigUint]) -> Run<Value> {
    let Ok([Value::Nat(value)]) = <[Value; 1]>::try_from(arguments) else {
        return Err(ARGUMENTS);
    };
    let first = || naturals.first().ok_or(STATICS);
    Ok(match name {
        b"bounded.of" if value < *first()? => Value::some(Value::Nat(value)),
        b"bounded.of" => Value::none(),
        b"bounded.split" => {
            let by = naturals.get(1).ok_or(STATICS)?;
            let (row, place) = divided(&value, by).ok_or(ARGUMENTS)?;
            Value::tuple(vec![Value::Nat(row), Value::Nat(place)])
        }
        b"bounded.reverse" => {
            let after = sum(value, 1_u8.into());
            Value::Nat(first()?.checked_sub(&after).ok_or(ARGUMENTS)?)
        }
        b"bounded.bits" => {
            let bits = u64::try_from(first()?).map_err(|_| End::NotRun("too many bits"))?;
            Value::sequence(
                (0..bits)
                    .map(|place| Value::Bool(value.bit(place)))
                    .collect(),
            )
        }
        // `bounded.natural` and `bounded.left`: the same natural, of another type.
        _ => Value::Nat(value),
    })
}

fn sequence(name: &[u8], arguments: Vec<Value>, naturals: &[BigUint]) -> Run<Value> {
    let mut arguments = arguments.into_iter();
    let Some(Value::Sequence(mut items)) = arguments.next() else {
        return Err(ARGUMENTS);
    };
    match (name, arguments.next(), arguments.next()) {
        (b"sequence.get", None, None) => {
            let position = naturals.first().ok_or(STATICS)?;
            at_place(&items, position).cloned().ok_or(ARGUMENTS)
        }
        (b"sequence.item", Some(Value::Nat(position)), None) => {
            at_place(&items, &position).cloned().ok_or(ARGUMENTS)
        }
        (b"sequence.update", Some(Value::Nat(position)), Some(fresh)) => {
            let place = count(&position)?;
            *Rc::make_mut(&mut items).get_mut(place).ok_or(ARGUMENTS)? = fresh;
            Ok(Value::Sequence(items))
        }
        (b"sequence.append", Some(Value::Sequence(more)), None) => {
            Rc::make_mut(&mut items).extend_from_slice(&more);
            Ok(Value::Sequence(items))
        }
        (b"sequence.chunks", None, None) => {
            let [rows, length] = naturals else {
                return Err(STATICS);
            };
            let (rows, length) = (count(rows)?, count(length)?);
            if rows.checked_mul(length) != Some(items.len()) {
                return Err(ARGUMENTS);
            }
            let mut left = items.iter().cloned();
            // A row of no items is a row still, so the rows are counted.
            let row = |_| Value::sequence(left.by_ref().take(length).collect());
            Ok(Value::sequence((0..rows).map(row).collect()))
        }
        _ => Err(ARGUMENTS),
    }
}
