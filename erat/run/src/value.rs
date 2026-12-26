//! The values of a run.

use crate::end::{End, Run};
use crate::ground::Ground;
use crate::natural::{Limit, Natural};
use crate::primitive::Primitive;
use alloc::{rc::Rc, vec, vec::Vec};
use core::ops::Deref;
use erat_code::Key;
use num_bigint::BigUint;

/// A string of bytes of a run, or the end of one that others hold too.
#[derive(Debug, Clone)]
pub struct Text {
    data: Rc<Vec<u8>>,
    start: usize,
}

impl Text {
    fn new(data: Vec<u8>, limit: Limit) -> Run<Self> {
        limit.admit(data.len())?;
        Ok(Self {
            data: Rc::new(data),
            start: 0,
        })
    }

    /// The bytes.
    pub fn as_slice(&self) -> &[u8] {
        self.data.get(self.start..).unwrap_or_default()
    }

    /// What is left of the string after its first bytes.
    pub(crate) fn after(&self, count: usize) -> Self {
        Self {
            data: self.data.clone(),
            start: self.start.saturating_add(count),
        }
    }

    /// This string and then another.
    pub(crate) fn then(&self, other: &Self, limit: Limit) -> Run<Self> {
        Self::new([self.as_slice(), other.as_slice()].concat(), limit)
    }
}

/// The items of a sequence of a run.
#[derive(Debug, Clone)]
pub struct Row(Rc<Vec<Value>>);

impl Deref for Row {
    type Target = [Value];
    fn deref(&self) -> &[Value] {
        &self.0
    }
}

impl Row {
    fn new(items: Vec<Value>, limit: Limit) -> Run<Self> {
        limit.admit(items.len())?;
        Ok(Self(Rc::new(items)))
    }

    /// The items with another one at a place; none where no item is there.
    pub(crate) fn updated(mut self, place: usize, item: Value) -> Option<Self> {
        *Rc::make_mut(&mut self.0).get_mut(place)? = item;
        Some(self)
    }

    /// These items and then others.
    pub(crate) fn then(mut self, others: &Self, limit: Limit) -> Run<Self> {
        limit.admit(self.len().saturating_add(others.len()))?;
        Rc::make_mut(&mut self.0).extend_from_slice(others);
        Ok(self)
    }
}

/// A value of a run: Lean's universal value (`Val`), of which a type has a part.
#[derive(Debug, Clone)]
pub enum Value {
    /// A Boolean.
    Bool(bool),
    /// A natural, or a natural below a bound.
    Nat(Natural),
    /// A string of bytes.
    Bytes(Text),
    /// A sequence.
    Sequence(Row),
    /// A tuple.
    Tuple(Rc<Vec<Self>>),
    /// The case of a variant at a position, with its payload.
    Inject(usize, Rc<Self>),
    /// The value of a primitive type that has a natural.
    Primitive(Rc<Primitive>, Natural),
    /// The handle that a natural names.
    Handle(Rc<Label>, Natural),
}

/// Whether things are the same, one by one.
pub(crate) fn all_same<T>(left: &[T], right: &[T], same: fn(&T, &T) -> Run<bool>) -> Run<bool> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.iter().zip(right) {
        if !same(left, right)? {
            return Ok(false);
        }
    }
    Ok(true)
}

impl Value {
    /// A natural, which is refused above the limit.
    pub fn natural(value: impl Into<BigUint>, limit: Limit) -> Run<Self> {
        Natural::new(value, limit).map(Self::Nat)
    }

    /// The string of some bytes, which is refused above the limit.
    pub fn bytes(data: Vec<u8>, limit: Limit) -> Run<Self> {
        Text::new(data, limit).map(Self::Bytes)
    }

    /// The sequence of some values, which is refused above the limit.
    pub fn sequence(items: Vec<Self>, limit: Limit) -> Run<Self> {
        Row::new(items, limit).map(Self::Sequence)
    }

    /// The value of a primitive type that has a natural, which is refused above the limit.
    pub fn primitive(ty: &Rc<Primitive>, natural: impl Into<BigUint>, limit: Limit) -> Run<Self> {
        let natural = Natural::new(natural, limit)?;
        if !ty.has(&natural) {
            return Err(End::Fault("a natural that no value has"));
        }
        Ok(Self::Primitive(ty.clone(), natural))
    }

    /// The tuple of some values.
    pub fn tuple(items: Vec<Self>) -> Self {
        Self::Tuple(Rc::new(items))
    }

    /// The first case of a variant, with the empty tuple.
    pub fn none() -> Self {
        Self::Inject(0, Rc::new(Self::tuple(vec![])))
    }

    /// The second case of a variant.
    pub fn some(value: Self) -> Self {
        Self::Inject(1, Rc::new(value))
    }

    /// Whether two values are one, which is not known where [`Label::same`] does not say.
    pub(crate) fn same(&self, other: &Self) -> Run<bool> {
        match (self, other) {
            (Self::Bool(left), Self::Bool(right)) => Ok(left == right),
            (Self::Nat(left), Self::Nat(right)) => Ok(left == right),
            (Self::Bytes(left), Self::Bytes(right)) => Ok(left.as_slice() == right.as_slice()),
            (Self::Sequence(left), Self::Sequence(right)) => all_same(left, right, Self::same),
            (Self::Tuple(left), Self::Tuple(right)) => all_same(left, right, Self::same),
            (Self::Inject(at, left), Self::Inject(place, right)) => {
                Ok(at == place && left.same(right)?)
            }
            (Self::Primitive(ty, left), Self::Primitive(other, right)) => {
                Ok(left == right && ty == other)
            }
            (Self::Handle(at, left), Self::Handle(label, right)) => {
                Ok(left == right && at.same(label)?)
            }
            _ => Ok(false),
        }
    }
}

/// A kind of oracle message at static values.
#[derive(Debug, Clone)]
pub struct Label {
    /// The name of the kind.
    pub kind: Key,
    /// Its naturals.
    pub naturals: Vec<Natural>,
    /// Its types.
    pub types: Vec<Ground>,
}

impl Label {
    /// Whether two labels are one, which is not known where a size in a type cannot be computed:
    /// see [`Ground::same`].
    pub(crate) fn same(&self, other: &Self) -> Run<bool> {
        Ok(self.kind == other.kind
            && self.naturals == other.naturals
            && all_same(&self.types, &other.types, Ground::same)?)
    }
}
