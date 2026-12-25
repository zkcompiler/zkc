//! The functions of the core: `Demonstrandum.Semantics.Spec.Interpretation` in Lean.

use crate::end::{End, Refused, Run};
use crate::format::{read_text, reduced_coin, write_value};
use crate::ground::Ground;
use crate::natural::{at_place, count, divided, product, sum};
use crate::unit::{Call, Function};
use crate::value::{Text, Value};
use alloc::{rc::Rc, vec, vec::Vec};
use num_bigint::BigUint;
use num_traits::CheckedSub;

/// The function of the core with a name; nothing where the core has none.
pub(crate) fn function(name: &[u8]) -> Option<Function> {
    let found: Function = match name {
        b"nat.lt" => |call| two(call, |left, right| Ok(Value::Bool(left < right))),
        b"nat.add" | b"bounded.add" => {
            |call| two(call, |left, right| Ok(Value::Nat(sum(&left, &right))))
        }
        b"nat.mul" => multiplied,
        b"bool.or" => |call| booleans(&call, |left, right| left || right),
        b"bool.and" => |call| booleans(&call, |left, right| left && right),
        b"bool.not" => |call| match call.arguments.as_slice() {
            [Value::Bool(value)] => Ok(Value::Bool(!*value)),
            _ => Err(ARGUMENTS),
        },
        b"data.eq" => |call| match call.arguments.as_slice() {
            [left, right] => Ok(Value::Bool(left == right)),
            _ => Err(ARGUMENTS),
        },
        b"bytes.concat" => |call| joined(&call),
        b"bounded.is" => |call| two(call, |left, right| Ok(Value::Bool(left == right))),
        b"bounded.of" => |call| {
            one(call, |value, naturals| {
                let within = value < *first(naturals)?;
                Ok(if within {
                    Value::some(Value::Nat(value))
                } else {
                    Value::none()
                })
            })
        },
        // The same natural, of another type.
        b"bounded.natural" | b"bounded.left" => |call| one(call, |value, _| Ok(Value::Nat(value))),
        b"bounded.reverse" => |call| {
            one(call, |value, naturals| {
                let after = sum(&value, &1_u8.into());
                let left = first(naturals)?.checked_sub(&after);
                left.map(Value::Nat).ok_or(ARGUMENTS)
            })
        },
        b"bounded.pair" => |call| {
            let by = second(call.naturals)?.clone();
            two(call, |row, place| {
                Ok(Value::Nat(sum(&product(&row, &by), &place)))
            })
        },
        b"bounded.split" => |call| {
            one(call, |value, naturals| {
                let (row, place) = divided(&value, second(naturals)?).ok_or(ARGUMENTS)?;
                Ok(Value::tuple(vec![Value::Nat(row), Value::Nat(place)]))
            })
        },
        b"bounded.bits" => |call| {
            one(call, |value, naturals| {
                let bits = u64::try_from(count(first(naturals)?)?).map_err(|_| STATICS)?;
                let bit = |place| Value::Bool(value.bit(place));
                Ok(Value::sequence((0..bits).map(bit).collect()))
            })
        },
        b"sequence.get" => |call| {
            let (items, []) = items(call.arguments)?;
            let item = at_place(&items, first(call.naturals)?);
            item.cloned().ok_or(ARGUMENTS)
        },
        b"sequence.item" => |call| {
            let (items, [Value::Nat(position)]) = items(call.arguments)? else {
                return Err(ARGUMENTS);
            };
            at_place(&items, &position).cloned().ok_or(ARGUMENTS)
        },
        b"sequence.update" => |call| {
            let (mut items, [Value::Nat(position), fresh]) = items(call.arguments)? else {
                return Err(ARGUMENTS);
            };
            let place = count(&position)?;
            *Rc::make_mut(&mut items).get_mut(place).ok_or(ARGUMENTS)? = fresh;
            Ok(Value::Sequence(items))
        },
        b"sequence.append" => |call| {
            let (mut items, [Value::Sequence(more)]) = items(call.arguments)? else {
                return Err(ARGUMENTS);
            };
            Rc::make_mut(&mut items).extend_from_slice(&more);
            Ok(Value::Sequence(items))
        },
        b"sequence.chunks" => chunks,
        b"format.write" => |call| match call.arguments.as_slice() {
            [value] => {
                let mut out = vec![];
                write_value(&family(&call)?, value, &mut out)?;
                Ok(Value::Bytes(Text::new(out)))
            }
            _ => Err(ARGUMENTS),
        },
        b"format.read" => |call| match call.arguments.as_slice() {
            [Value::Bytes(text)] => read_text(&family(&call)?, text),
            _ => Err(ARGUMENTS),
        },
        b"coin.decode" => |call| match call.arguments.as_slice() {
            [Value::Bytes(text)] => {
                let coin = reduced_coin(&family(&call)?, text.as_slice())?;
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
fn first(naturals: &[BigUint]) -> Run<&BigUint> {
    naturals.first().ok_or(STATICS)
}

/// The second one.
fn second(naturals: &[BigUint]) -> Run<&BigUint> {
    naturals.get(1).ok_or(STATICS)
}

/// The one type of a function.
fn family(call: &Call<'_>) -> Run<Ground> {
    call.families.first().ok_or(STATICS)?.at(&[])
}

/// A function of one natural, which has the static naturals beside it.
fn one(call: Call<'_>, give: impl FnOnce(BigUint, &[BigUint]) -> Run<Value>) -> Run<Value> {
    match <[Value; 1]>::try_from(call.arguments) {
        Ok([Value::Nat(value)]) => give(value, call.naturals),
        _ => Err(ARGUMENTS),
    }
}

/// A function of two naturals.
fn two(call: Call<'_>, give: impl FnOnce(BigUint, BigUint) -> Run<Value>) -> Run<Value> {
    match <[Value; 2]>::try_from(call.arguments) {
        Ok([Value::Nat(left), Value::Nat(right)]) => give(left, right),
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

/// Only a product and a join make a value that grows with the values and not with the program,
/// so only they look at the limit.
fn within(limit: usize, bytes: u64) -> Run<()> {
    if u64::try_from(limit).is_ok_and(|limit| bytes > limit) {
        return Err(Refused::Limit.into());
    }
    Ok(())
}

fn multiplied(call: Call<'_>) -> Run<Value> {
    let limit = call.limit;
    two(call, |left, right| {
        within(limit, left.bits().saturating_add(right.bits()) / 8)?;
        Ok(Value::Nat(product(&left, &right)))
    })
}

fn joined(call: &Call<'_>) -> Run<Value> {
    let [Value::Bytes(left), Value::Bytes(right)] = call.arguments.as_slice() else {
        return Err(ARGUMENTS);
    };
    let length = left.as_slice().len().saturating_add(right.as_slice().len());
    within(call.limit, u64::try_from(length).unwrap_or(u64::MAX))?;
    Ok(Value::Bytes(left.then(right)))
}

/// The items of the sequence that is the first argument, and the other arguments.
fn items<const N: usize>(arguments: Vec<Value>) -> Run<(Rc<Vec<Value>>, [Value; N])> {
    let mut arguments = arguments.into_iter();
    let Some(Value::Sequence(items)) = arguments.next() else {
        return Err(ARGUMENTS);
    };
    let others = <[Value; N]>::try_from(arguments.collect::<Vec<_>>());
    Ok((items, others.map_err(|_| ARGUMENTS)?))
}

/// Rows of one length, end to end in a sequence.
fn chunks(call: Call<'_>) -> Run<Value> {
    let [rows, length] = call.naturals else {
        return Err(STATICS);
    };
    let (items, []) = items(call.arguments)?;
    let (rows, length) = (count(rows)?, count(length)?);
    if rows.checked_mul(length) != Some(items.len()) {
        return Err(ARGUMENTS);
    }
    let mut left = items.iter().cloned();
    // A row of no items is a row still, so the rows are counted.
    let row = |_| Value::sequence(left.by_ref().take(length).collect());
    Ok(Value::sequence((0..rows).map(row).collect()))
}
