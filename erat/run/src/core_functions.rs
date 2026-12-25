//! The functions of the core: `Demonstrandum.Semantics.Spec.Interpretation` in Lean.

use crate::end::{End, Run};
use crate::format::{read_text, reduced_coin, write_value};
use crate::ground::Ground;
use crate::natural::{Limit, Natural, at_place};
use crate::unit::{Call, Function};
use crate::value::Value;
use alloc::{vec, vec::Vec};

/// The function of the core with a name; nothing where the core has none.
pub(crate) fn function(name: &[u8]) -> Option<Function> {
    let found: Function = match name {
        b"nat.lt" => |call| two(call, |left, right, _| Ok(Value::Bool(left < right))),
        b"nat.add" | b"bounded.add" => |call| {
            two(call, |left, right, limit| {
                left.plus(&right, limit).map(Value::Nat)
            })
        },
        b"nat.mul" => |call| {
            two(call, |left, right, limit| {
                left.times(&right, limit).map(Value::Nat)
            })
        },
        b"bool.or" => |call| booleans(&call, |left, right| left || right),
        b"bool.and" => |call| booleans(&call, |left, right| left && right),
        b"bool.not" => |call| match call.arguments.as_slice() {
            [Value::Bool(value)] => Ok(Value::Bool(!*value)),
            _ => Err(ARGUMENTS),
        },
        b"data.eq" => |call| match call.arguments.as_slice() {
            [left, right] => left.same(right).map(Value::Bool),
            _ => Err(ARGUMENTS),
        },
        b"bytes.concat" => |call| match call.arguments.as_slice() {
            [Value::Bytes(left), Value::Bytes(right)] => {
                left.then(right, call.limit).map(Value::Bytes)
            }
            _ => Err(ARGUMENTS),
        },
        b"bounded.is" => |call| two(call, |left, right, _| Ok(Value::Bool(left == right))),
        b"bounded.of" => |call| {
            one(call, |value, naturals, _| {
                let within = value < *first(naturals)?;
                Ok(if within {
                    Value::some(Value::Nat(value))
                } else {
                    Value::none()
                })
            })
        },
        // The same natural, of another type.
        b"bounded.natural" | b"bounded.left" => {
            |call| one(call, |value, _, _| Ok(Value::Nat(value)))
        }
        b"bounded.reverse" => |call| {
            one(call, |value, naturals, limit| {
                let left = first(naturals)?.minus(&value.next(limit)?);
                left.map(Value::Nat).ok_or(ARGUMENTS)
            })
        },
        b"bounded.pair" => |call| {
            let by = second(call.naturals)?.clone();
            two(call, |row, place, limit| {
                let before = row.times(&by, limit)?;
                before.plus(&place, limit).map(Value::Nat)
            })
        },
        b"bounded.split" => |call| {
            one(call, |value, naturals, _| {
                let (row, place) = value.divided(second(naturals)?).ok_or(ARGUMENTS)?;
                Ok(Value::tuple(vec![Value::Nat(row), Value::Nat(place)]))
            })
        },
        b"bounded.bits" => |call| {
            one(call, |value, naturals, limit| {
                let bits = u64::try_from(limit.count(first(naturals)?)?).map_err(|_| STATICS)?;
                let bit = |place| Value::Bool(value.bit(place));
                Value::sequence((0..bits).map(bit).collect(), limit)
            })
        },
        b"sequence.get" => |call| match call.arguments.as_slice() {
            [Value::Sequence(items)] => {
                let item = at_place(items, first(call.naturals)?);
                item.cloned().ok_or(ARGUMENTS)
            }
            _ => Err(ARGUMENTS),
        },
        b"sequence.item" => |call| match call.arguments.as_slice() {
            [Value::Sequence(items), Value::Nat(position)] => {
                at_place(items, position).cloned().ok_or(ARGUMENTS)
            }
            _ => Err(ARGUMENTS),
        },
        b"sequence.update" => |call| match <[Value; 3]>::try_from(call.arguments) {
            Ok([Value::Sequence(items), Value::Nat(position), fresh]) => {
                let place = usize::try_from(&*position).map_err(|_| ARGUMENTS)?;
                let updated = items.updated(place, fresh);
                updated.map(Value::Sequence).ok_or(ARGUMENTS)
            }
            _ => Err(ARGUMENTS),
        },
        b"sequence.append" => |call| {
            let limit = call.limit;
            match <[Value; 2]>::try_from(call.arguments) {
                Ok([Value::Sequence(items), Value::Sequence(more)]) => {
                    items.then(&more, limit).map(Value::Sequence)
                }
                _ => Err(ARGUMENTS),
            }
        },
        b"sequence.chunks" => |call| chunks(&call),
        b"format.write" => |call| match call.arguments.as_slice() {
            [value] => {
                let format = write_value(&family(&call)?, value, call.limit)?;
                Value::bytes(format, call.limit)
            }
            _ => Err(ARGUMENTS),
        },
        b"format.read" => |call| match call.arguments.as_slice() {
            [Value::Bytes(text)] => read_text(&family(&call)?, text, call.limit),
            _ => Err(ARGUMENTS),
        },
        b"coin.decode" => |call| match call.arguments.as_slice() {
            [Value::Bytes(text)] => {
                let coin = reduced_coin(&family(&call)?, text.as_slice(), call.limit)?;
                Ok(coin.map_or_else(Value::none, Value::some))
            }
            _ => Err(ARGUMENTS),
        },
        _ => return None,
    };
    Some(found)
}

const STATICS: End = End::Fault("the static values of a function");
const ARGUMENTS: End = End::Fault("the arguments of a function");

/// The first static natural of a function.
fn first(naturals: &[Natural]) -> Run<&Natural> {
    naturals.first().ok_or(STATICS)
}

/// The second one.
fn second(naturals: &[Natural]) -> Run<&Natural> {
    naturals.get(1).ok_or(STATICS)
}

/// The one type of a function.
fn family(call: &Call<'_>) -> Run<Ground> {
    call.families.first().ok_or(STATICS)?.at(&[])
}

/// A function of one natural, which has the static naturals and the limit beside it.
fn one(call: Call<'_>, give: impl FnOnce(Natural, &[Natural], Limit) -> Run<Value>) -> Run<Value> {
    match <[Value; 1]>::try_from(call.arguments) {
        Ok([Value::Nat(value)]) => give(value, call.naturals, call.limit),
        _ => Err(ARGUMENTS),
    }
}

/// A function of two naturals, which has the limit beside them.
fn two(call: Call<'_>, give: impl FnOnce(Natural, Natural, Limit) -> Run<Value>) -> Run<Value> {
    match <[Value; 2]>::try_from(call.arguments) {
        Ok([Value::Nat(left), Value::Nat(right)]) => give(left, right, call.limit),
        _ => Err(ARGUMENTS),
    }
}

/// A function of two Booleans.
fn booleans(call: &Call<'_>, give: fn(bool, bool) -> bool) -> Run<Value> {
    match call.arguments.as_slice() {
        [Value::Bool(left), Value::Bool(right)] => Ok(Value::Bool(give(*left, *right))),
        _ => Err(ARGUMENTS),
    }
}

/// Rows of one length, end to end in a sequence.
fn chunks(call: &Call<'_>) -> Run<Value> {
    let limit = call.limit;
    let [rows, length] = call.naturals else {
        return Err(STATICS);
    };
    let [Value::Sequence(items)] = call.arguments.as_slice() else {
        return Err(ARGUMENTS);
    };
    let (rows, length) = (limit.count(rows)?, limit.count(length)?);
    if rows.checked_mul(length) != Some(items.len()) {
        return Err(ARGUMENTS);
    }
    let mut left = items.iter().cloned();
    // A row of no items is a row still, so the rows are counted.
    let row = |_| Value::sequence(left.by_ref().take(length).collect(), limit);
    let rows: Vec<_> = (0..rows).map(row).collect::<Run<_>>()?;
    Value::sequence(rows, limit)
}
