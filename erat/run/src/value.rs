//! The values of a run.

use crate::ground::Ground;
use alloc::{rc::Rc, vec, vec::Vec};
use erat_code::Key;
use num_bigint::BigUint;

/// A string of bytes, or the end of one that others hold too.
#[derive(Debug, Clone)]
pub struct Text {
    data: Rc<Vec<u8>>,
    start: usize,
}

impl Text {
    /// The string of some bytes.
    pub fn new(data: Vec<u8>) -> Self {
        Self {
            data: Rc::new(data),
            start: 0,
        }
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

    /// This string and then another. Where nothing else holds this one, it grows in place.
    pub(crate) fn then(mut self, other: &Self) -> Self {
        if self.start == 0
            && let Some(data) = Rc::get_mut(&mut self.data)
        {
            data.extend_from_slice(other.as_slice());
            return self;
        }
        Self::new([self.as_slice(), other.as_slice()].concat())
    }
}

impl PartialEq for Text {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

/// A value of a run: Lean's universal value (`Val`), of which a type has a part.
#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    /// A Boolean.
    Bool(bool),
    /// A natural, or a natural below a bound.
    Nat(BigUint),
    /// A string of bytes.
    Bytes(Text),
    /// A sequence.
    Sequence(Rc<Vec<Self>>),
    /// A tuple.
    Tuple(Rc<Vec<Self>>),
    /// The case of a variant at a position, with its payload.
    Inject(usize, Rc<Self>),
    /// The handle that a natural names.
    Handle(Rc<Label>, BigUint),
}

impl Value {
    /// The tuple of some values.
    pub fn tuple(items: Vec<Self>) -> Self {
        Self::Tuple(Rc::new(items))
    }

    /// The sequence of some values.
    pub fn sequence(items: Vec<Self>) -> Self {
        Self::Sequence(Rc::new(items))
    }

    /// The first case of a variant, with the empty tuple.
    pub fn none() -> Self {
        Self::Inject(0, Rc::new(Self::tuple(vec![])))
    }

    /// The second case of a variant.
    pub fn some(value: Self) -> Self {
        Self::Inject(1, Rc::new(value))
    }
}

/// A kind of oracle message at static values.
#[derive(Debug, Clone, PartialEq)]
pub struct Label {
    /// The name of the kind.
    pub kind: Key,
    /// Its naturals.
    pub naturals: Vec<BigUint>,
    /// Its types.
    pub types: Vec<Ground>,
}
