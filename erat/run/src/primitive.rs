//! The primitive types of a run: those that the units of a deployment declare.

use crate::end::{End, Run};
use crate::natural::{Limit, Natural};
use alloc::{rc::Rc, vec::Vec};
use erat_code::Key;
use num_bigint::BigUint;
use num_traits::CheckedSub;

/// A primitive type at a use of the unit that declares it. A value is known by its rank, a natural
/// below the number of values, as a type is presented in Lean (`QuodLibrary.Arithmetic.Presented`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Primitive {
    /// The name of the type.
    pub key: Key,
    /// How many values it has.
    pub size: BigUint,
    /// In how many bytes a value is written: those of its rank, the low byte first. They hold every
    /// rank.
    pub width: usize,
}

/// What the types and the values of a run are made with.
#[derive(Debug, Clone)]
pub struct Basis {
    /// The limit of the run.
    pub limit: Limit,
    primitives: Rc<Vec<Rc<Primitive>>>,
}

impl Basis {
    pub(crate) fn new(limit: Limit, primitives: Rc<Vec<Rc<Primitive>>>) -> Self {
        Self { limit, primitives }
    }

    /// The primitive type of a name. The limit is asked of its greatest rank, before any value of
    /// it is made, so a run is never refused for which value one is.
    pub(crate) fn primitive(&self, key: &Key) -> Run<Rc<Primitive>> {
        let found = self.primitives.iter().find(|ty| ty.key == *key);
        let ty = found.ok_or(End::Fault("a primitive type that no unit declares"))?;
        let greatest = ty.greatest().unwrap_or_default();
        Natural::new(greatest, self.limit)?;
        Ok(ty.clone())
    }
}

impl Primitive {
    /// The rank that no value is above; none where the type has no value.
    fn greatest(&self) -> Option<BigUint> {
        self.size.checked_sub(&1_u8.into())
    }

    /// Whether the type has a value, and the bytes of a value hold every rank.
    pub(crate) fn fits(&self) -> bool {
        let bytes = self.greatest().map(|greatest| greatest.bits().div_ceil(8));
        bytes.is_some_and(|bytes| usize::try_from(bytes).is_ok_and(|bytes| bytes <= self.width))
    }
}
