//! The values of a run.

use crate::end::{End, Run};
use crate::ground::Ground;
use crate::natural::{Limit, Natural};
use crate::primitive::Primitive;
use alloc::{rc::Rc, vec, vec::Vec};
use core::cell::{Ref, RefCell};
use erat_code::Key;
use num_bigint::BigUint;

/// A string of bytes of a run: a part of a buffer that others may hold parts of. What stands in a
/// buffer stays as it is, and bytes are put after it alone, so a string says the same as long as it
/// is held.
#[derive(Debug, Clone, Default)]
pub struct Text {
    buffer: Rc<RefCell<Vec<u8>>>,
    start: usize,
    end: usize,
}

impl Text {
    pub(crate) fn new(data: Vec<u8>, limit: Limit) -> Run<Self> {
        limit.admit(data.len())?;
        Ok(Self {
            start: 0,
            end: data.len(),
            buffer: Rc::new(RefCell::new(data)),
        })
    }

    /// The bytes.
    pub fn bytes(&self) -> Ref<'_, [u8]> {
        let part = self.start..self.end;
        Ref::map(self.buffer.borrow(), |all| {
            all.get(part).unwrap_or_default()
        })
    }

    /// What is left of the string after its first bytes.
    pub(crate) fn after(&self, count: usize) -> Self {
        Self {
            start: self.start.saturating_add(count),
            ..self.clone()
        }
    }

    /// This string and then another. Where this one is all of its buffer, the other is put behind
    /// it there, so a line that goes on is not copied at each message. No buffer is longer than
    /// the limit by that.
    pub(crate) fn then(&self, other: &Self, limit: Limit) -> Run<Self> {
        let more = other.bytes();
        let length = self.bytes().len();
        let end = length.saturating_add(more.len());
        limit.admit(end)?;
        // A string is not put behind one of its own buffer, which is lent here.
        if let Ok(mut buffer) = self.buffer.try_borrow_mut()
            && buffer.len() == length
        {
            buffer.extend_from_slice(&more);
            let buffer = self.buffer.clone();
            return Ok(Self {
                buffer,
                start: 0,
                end,
            });
        }
        Self::new([&*self.bytes(), &*more].concat(), limit)
    }
}

/// The items of a sequence of a run. A row that is made of naturals below 256 is held as bytes: a
/// digest is such a sequence, a run may hold millions of them, and a value has the size of some
/// forty bytes. What a row gives does not say how it is held.
#[derive(Debug, Clone)]
pub struct Row(Held);

#[derive(Debug, Clone)]
enum Held {
    Bytes(Rc<Vec<u8>>),
    /// Any values. All of them may be naturals below 256 after one that is not was replaced.
    Values(Rc<Vec<Value>>),
}

impl Held {
    /// The bytes that the items are, where each is a natural below 256.
    fn bytes(&self) -> Option<Rc<Vec<u8>>> {
        match self {
            Self::Bytes(bytes) => Some(bytes.clone()),
            Self::Values(items) => {
                let bytes = items.iter().map(Value::byte).collect::<Option<_>>();
                bytes.map(Rc::new)
            }
        }
    }

    /// The items as values. No item is copied where they are held so and nothing else holds them.
    fn into_values(self) -> Rc<Vec<Value>> {
        match self {
            Self::Bytes(bytes) => Rc::new(bytes.iter().copied().map(Value::of_byte).collect()),
            Self::Values(items) => items,
        }
    }
}

impl Row {
    fn new(items: Vec<Value>, limit: Limit) -> Run<Self> {
        limit.admit(items.len())?;
        let held = Held::Values(Rc::new(items));
        Ok(Self(held.bytes().map_or(held, Held::Bytes)))
    }

    /// How many items there are.
    pub(crate) fn len(&self) -> usize {
        match &self.0 {
            Held::Bytes(bytes) => bytes.len(),
            Held::Values(items) => items.len(),
        }
    }

    /// The item at a place; none where no item is there.
    pub(crate) fn get(&self, place: usize) -> Option<Value> {
        match &self.0 {
            Held::Bytes(bytes) => bytes.get(place).copied().map(Value::of_byte),
            Held::Values(items) => items.get(place).cloned(),
        }
    }

    /// The item at a position of code, which has no bound; none past the last item.
    pub(crate) fn at(&self, position: &BigUint) -> Option<Value> {
        self.get(usize::try_from(position).ok()?)
    }

    /// The items in their order.
    pub fn iter(&self) -> impl Iterator<Item = Value> {
        (0..self.len()).filter_map(|place| self.get(place))
    }

    /// The bytes that the items are, where each is a natural below 256. Nothing is copied where
    /// they are held as bytes.
    pub(crate) fn bytes(&self) -> Option<Rc<Vec<u8>>> {
        self.0.bytes()
    }

    /// The items with another one at a place; none where no item is there.
    pub(crate) fn updated(self, place: usize, item: Value) -> Option<Self> {
        Some(Self(match (self.0, item.byte()) {
            (Held::Bytes(mut bytes), Some(byte)) => {
                *Rc::make_mut(&mut bytes).get_mut(place)? = byte;
                Held::Bytes(bytes)
            }
            (held, _) => {
                let mut items = held.into_values();
                *Rc::make_mut(&mut items).get_mut(place)? = item;
                Held::Values(items)
            }
        }))
    }

    /// These items and then others.
    pub(crate) fn then(self, others: Self, limit: Limit) -> Run<Self> {
        limit.admit(self.len().saturating_add(others.len()))?;
        Ok(Self(match (self.0, others.0) {
            (Held::Bytes(mut bytes), Held::Bytes(more)) => {
                Rc::make_mut(&mut bytes).extend_from_slice(&more);
                Held::Bytes(bytes)
            }
            (held, more) => {
                let mut items = held.into_values();
                Rc::make_mut(&mut items).extend_from_slice(&more.into_values());
                Held::Values(items)
            }
        }))
    }

    /// Whether the items are the same, one by one.
    fn same(&self, other: &Self) -> Run<bool> {
        if let (Held::Bytes(left), Held::Bytes(right)) = (&self.0, &other.0) {
            return Ok(left == right);
        }
        let [left, right] = [self, other].map(|row| row.0.clone().into_values());
        all_same(&left, &right, Value::same)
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
    /// The natural that a byte is, as an item of a sequence.
    fn of_byte(byte: u8) -> Self {
        Self::Nat(Natural::of_byte(byte))
    }

    /// The byte that the value is, where it is a natural below 256.
    fn byte(&self) -> Option<u8> {
        match self {
            Self::Nat(natural) => u8::try_from(&**natural).ok(),
            _ => None,
        }
    }

    /// A natural, which is refused above the limit.
    pub fn natural(value: impl Into<BigUint>, limit: Limit) -> Run<Self> {
        Natural::new(value, limit).map(Self::Nat)
    }

    /// The string of some bytes, which is refused above the limit.
    pub fn bytes(data: Vec<u8>, limit: Limit) -> Run<Self> {
        Text::new(data, limit).map(Self::Bytes)
    }

    /// The sequence of the naturals that some bytes are, which is refused above the limit.
    pub fn byte_sequence(bytes: Vec<u8>, limit: Limit) -> Run<Self> {
        limit.admit(bytes.len())?;
        Ok(Self::Sequence(Row(Held::Bytes(Rc::new(bytes)))))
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

    /// Whether two values of one type of data are one. No data has a handle, so two handles are not
    /// compared.
    pub(crate) fn same(&self, other: &Self) -> Run<bool> {
        match (self, other) {
            (Self::Bool(left), Self::Bool(right)) => Ok(left == right),
            (Self::Nat(left), Self::Nat(right)) => Ok(left == right),
            (Self::Bytes(left), Self::Bytes(right)) => Ok(*left.bytes() == *right.bytes()),
            (Self::Sequence(left), Self::Sequence(right)) => left.same(right),
            (Self::Tuple(left), Self::Tuple(right)) => all_same(left, right, Self::same),
            (Self::Inject(at, left), Self::Inject(place, right)) => {
                Ok(at == place && left.same(right)?)
            }
            (Self::Primitive(ty, left), Self::Primitive(other, right)) => {
                Ok(left == right && ty == other)
            }
            _ => Err(End::Fault("a comparison of values of no one type")),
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
