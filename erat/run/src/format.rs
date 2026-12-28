//! The formats of values: `Demonstrandum.Semantics.Spec.Format` in Lean.

use crate::end::{End, Run};
use crate::ground::Ground;
use crate::natural::{Limit, Natural};
use crate::primitive::Primitive;
use crate::value::{Text, Value};
use alloc::{borrow::Cow, rc::Rc, vec, vec::Vec};
use core::borrow::Borrow;
use erat_code::{Canonical, natural_prefix};
use num_bigint::BigUint;
use num_traits::CheckedSub;

/// A string that is written part by part, and refused where it becomes longer than the limit. A
/// value may hold another one many times over, so its format may be far longer than what a run
/// has made.
pub(crate) struct Written {
    out: Vec<u8>,
    limit: Limit,
}

impl Written {
    pub(crate) fn new(limit: Limit) -> Self {
        Self { out: vec![], limit }
    }

    /// The string.
    pub(crate) fn finish(self) -> Vec<u8> {
        self.out
    }

    fn add(&mut self, bytes: &[u8]) -> Run<()> {
        self.limit
            .admit(self.out.len().saturating_add(bytes.len()))?;
        self.out.extend_from_slice(bytes);
        Ok(())
    }

    pub(crate) fn byte(&mut self, byte: u8) -> Run<()> {
        self.add(&[byte])
    }

    pub(crate) fn natural(&mut self, value: &BigUint) -> Run<()> {
        value.write(&mut self.out);
        self.limit.admit(self.out.len())
    }

    pub(crate) fn count(&mut self, count: usize) -> Run<()> {
        self.natural(&count.into())
    }

    /// Some naturals after their number.
    pub(crate) fn naturals(&mut self, values: &[Natural]) -> Run<()> {
        self.count(values.len())?;
        values.iter().try_for_each(|value| self.natural(value))
    }

    /// Some bytes after their number.
    pub(crate) fn string(&mut self, bytes: &[u8]) -> Run<()> {
        self.count(bytes.len())?;
        self.add(bytes)
    }

    /// A natural in some number of bytes, the low byte first, which hold it. The number is that of
    /// the deployment, so there may be no memory for so many.
    fn padded(&mut self, value: &BigUint, width: usize) -> Run<()> {
        let end = self.out.len().saturating_add(width);
        self.limit.admit(end)?;
        let room = self.out.try_reserve(width);
        room.map_err(|_| End::NotRun("no memory for the bytes of an element"))?;
        self.out.extend(value.to_bytes_le());
        self.out.resize(end, 0);
        Ok(())
    }

    /// The format of a value at a type.
    fn value(&mut self, ty: &Ground, value: &Value) -> Run<()> {
        match (ty, value) {
            (Ground::Bool, Value::Bool(value)) => self.byte(u8::from(*value)),
            (Ground::Nat, Value::Nat(value)) => self.natural(value),
            (Ground::Bounded(bound), Value::Nat(value)) if value < bound => self.natural(value),
            (Ground::Bytes, Value::Bytes(text)) => self.string(text.as_slice()),
            (Ground::Sequence(length, ..), Value::Sequence(items))
                if **length == items.len().into() =>
            {
                let types = ty.items()?;
                if types.are_bytes()
                    && let Some(text) = items.text()
                {
                    return self.bytes(text.as_slice());
                }
                self.items(types, items.iter())
            }
            (Ground::Tuple(types), Value::Tuple(items)) if items.len() == types.len() => {
                self.items(types.iter().map(Ok), items.iter())
            }
            (Ground::Variant(cases), Value::Inject(position, payload)) => {
                self.count(*position)?;
                let ty = cases.get(*position).ok_or(End::Fault("no such case"));
                self.value(ty?, payload)
            }
            (Ground::Handle(label), Value::Handle(other, _)) if label.same(other)? => Ok(()),
            (Ground::Primitive(ty), Value::Primitive(other, natural)) if ty == other => {
                self.padded(natural, ty.width)
            }
            _ => Err(End::Fault("a value of another type")),
        }
    }

    /// The formats of some values, one after the other.
    fn items<T: Borrow<Ground>, V: Borrow<Value>>(
        &mut self,
        types: impl Iterator<Item = Run<T>>,
        items: impl Iterator<Item = V>,
    ) -> Run<()> {
        for (ty, item) in types.zip(items) {
            self.value(ty?.borrow(), item.borrow())?;
        }
        Ok(())
    }

    /// The formats of the naturals that some bytes are, one after the other. One below 128 is its
    /// own digit, and one from there on has another digit after it, which is one.
    fn bytes(&mut self, bytes: &[u8]) -> Run<()> {
        for byte in bytes {
            self.byte(*byte)?;
            if *byte > 127 {
                self.byte(1)?;
            }
        }
        Ok(())
    }
}

/// The format of a value at a type. A value of another type is a fault, and a format that is
/// longer than the limit is refused.
pub fn write_value(ty: &Ground, value: &Value, limit: Limit) -> Run<Vec<u8>> {
    let mut out = Written::new(limit);
    out.value(ty, value)?;
    Ok(out.finish())
}

/// One of the pieces that some bytes are in, which stand one after the other. A piece may be held
/// elsewhere, so that a long string need not be copied.
pub type Piece<'a> = Cow<'a, [u8]>;

/// The format of a value at a type, in pieces. That of a string is its length and the string, which
/// is a piece and is not copied.
pub(crate) fn value_pieces<'a>(ty: &Ground, value: &'a Value, limit: Limit) -> Run<Vec<Piece<'a>>> {
    let (Ground::Bytes, Value::Bytes(text)) = (ty, value) else {
        return Ok(vec![write_value(ty, value, limit)?.into()]);
    };
    let text = text.as_slice();
    Ok(vec![counted(text.len(), limit)?.into(), text.into()])
}

/// The bytes of a number of bytes.
pub(crate) fn counted(count: usize, limit: Limit) -> Run<Vec<u8>> {
    let mut out = Written::new(limit);
    out.count(count)?;
    Ok(out.finish())
}

/// What is left of some bytes that a value is read from.
struct Reading<'a> {
    bytes: &'a [u8],
    /// How many items the sequences of the value may have yet.
    items: usize,
    limit: Limit,
}

/// The value of a type at the front of some bytes, and the bytes after it; nothing where no
/// value stands there. A value whose sequences have more items in all than the limit is refused.
pub fn read_value<'a>(
    ty: &Ground,
    bytes: &'a [u8],
    limit: Limit,
) -> Run<Option<(Value, &'a [u8])>> {
    let mut from = Reading {
        bytes,
        items: limit.0,
        limit,
    };
    Ok(from.value(ty)?.map(|value| (value, from.bytes)))
}

impl Reading<'_> {
    /// The value of a type. After nothing was read it stands at no particular place.
    fn value(&mut self, ty: &Ground) -> Run<Option<Value>> {
        match ty {
            Ground::Bool | Ground::Nat | Ground::Bounded(_) | Ground::Bytes => self.plain(ty),
            Ground::Sequence(..) => {
                let types = ty.items_within(&mut self.items)?;
                let items = self.values(types)?;
                let sequence = items.map(|items| Value::sequence(items, self.limit));
                sequence.transpose()
            }
            Ground::Tuple(types) => Ok(self.values(types.iter().map(Ok))?.map(Value::tuple)),
            Ground::Variant(cases) => self.case(cases),
            Ground::Handle(_) => Ok(None),
            Ground::Primitive(ty) => self.primitive(ty),
        }
    }

    /// The natural at the front.
    fn natural(&mut self) -> Option<BigUint> {
        let (value, rest) = natural_prefix(self.bytes)?;
        self.bytes = rest;
        Some(value)
    }

    /// The value of a type that holds no other.
    fn plain(&mut self, ty: &Ground) -> Run<Option<Value>> {
        if matches!(ty, Ground::Bool) {
            return Ok(match self.bytes.split_first() {
                Some((byte @ (0 | 1), rest)) => {
                    self.bytes = rest;
                    Some(Value::Bool(*byte == 1))
                }
                _ => None,
            });
        }
        let Some(value) = self.natural() else {
            return Ok(None);
        };
        match ty {
            Ground::Bounded(bound) if value >= **bound => Ok(None),
            // The natural is the length of the string.
            Ground::Bytes => {
                let length = usize::try_from(value).ok();
                let found = length.and_then(|length| self.bytes.split_at_checked(length));
                let Some((text, rest)) = found else {
                    return Ok(None);
                };
                self.bytes = rest;
                Value::bytes(text.to_vec(), self.limit).map(Some)
            }
            _ => Value::natural(value, self.limit).map(Some),
        }
    }

    /// The value of a primitive type: the one whose natural the first bytes are, the low byte
    /// first. Bytes of a natural that no value has are no value.
    fn primitive(&mut self, ty: &Rc<Primitive>) -> Run<Option<Value>> {
        let Some((bytes, rest)) = self.bytes.split_at_checked(ty.width) else {
            return Ok(None);
        };
        let natural = BigUint::from_bytes_le(bytes);
        if !ty.has(&natural) {
            return Ok(None);
        }
        self.bytes = rest;
        let natural = Natural::new(natural, self.limit)?;
        Ok(Some(Value::Primitive(ty.clone(), natural)))
    }

    /// The values of some types, one after the other.
    fn values<T: Borrow<Ground>>(
        &mut self,
        types: impl Iterator<Item = Run<T>>,
    ) -> Run<Option<Vec<Value>>> {
        let mut items = vec![];
        for ty in types {
            let Some(item) = self.value(ty?.borrow())? else {
                return Ok(None);
            };
            items.push(item);
        }
        Ok(Some(items))
    }

    /// The case of a variant: its position and then its payload.
    fn case(&mut self, cases: &[Ground]) -> Run<Option<Value>> {
        let position = self.natural();
        let position = position.and_then(|position| usize::try_from(position).ok());
        let found = position.and_then(|position| Some((position, cases.get(position)?)));
        let Some((position, ty)) = found else {
            return Ok(None);
        };
        let payload = self.value(ty)?;
        Ok(payload.map(|payload| Value::Inject(position, Rc::new(payload))))
    }
}

/// The value at the front of a string with the rest of the string, as the variant that
/// `format.read` gives. The rest shares the bytes of the string.
pub(crate) fn read_text(ty: &Ground, text: &Text, limit: Limit) -> Run<Value> {
    let bytes = text.as_slice();
    Ok(match read_value(ty, bytes, limit)? {
        None => Value::none(),
        Some((value, rest)) => {
            let rest = text.after(bytes.len().saturating_sub(rest.len()));
            Value::some(Value::tuple(vec![value, Value::Bytes(rest)]))
        }
    })
}

/// A coin of a type from bytes: they are one natural, the low byte first, reduced by the size of
/// the type. Only where that is uniform enough: the size divides the number of strings of this
/// length, or its square is at most that number. A primitive type without ranks has no coins.
pub(crate) fn reduced_coin(ty: &Ground, bytes: &[u8], limit: Limit) -> Run<Option<Value>> {
    match ty {
        Ground::Bool => {
            let drawn = reduced(bytes, &2_u8.into(), limit)?;
            Ok(drawn.map(|drawn| Value::Bool(!drawn.is_zero())))
        }
        Ground::Bounded(bound) => Ok(reduced(bytes, bound, limit)?.map(Value::Nat)),
        Ground::Primitive(ty) => {
            let Some(ranks) = ty.ranks() else {
                return Ok(None);
            };
            let drawn = reduced(bytes, ranks, limit)?;
            Ok(drawn.map(|rank| Value::Primitive(ty.clone(), rank)))
        }
        _ => Ok(None),
    }
}

/// The natural of some bytes reduced by a size, where they reduce to it.
fn reduced(bytes: &[u8], size: &BigUint, limit: Limit) -> Run<Option<Natural>> {
    let Some(below) = size.checked_sub(&1_u8.into()) else {
        return Ok(None);
    };
    // There are two to the power of `drawn` strings, and the size is at most two to that of
    // `bits`. It divides the number of the strings only where it is a power of two itself.
    let drawn = u64::try_from(bytes.len()).map_or(u64::MAX, |length| length.saturating_mul(8));
    let bits = below.bits();
    let divides = size.trailing_zeros() == Some(bits) && bits <= drawn;
    if !divides && bits.saturating_mul(2) > drawn {
        return Ok(None);
    }
    let whole = Natural::new(BigUint::from_bytes_le(bytes), limit)?;
    Ok(whole.divided(size).map(|(_, rest)| rest))
}
