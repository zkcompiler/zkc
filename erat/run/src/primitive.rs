//! The primitive types of a run: those that the units of a deployment declare.

use crate::end::{End, Run};
use crate::natural::{Limit, Natural};
use alloc::{rc::Rc, vec::Vec};
use erat_code::Key;
use num_bigint::BigUint;
use num_traits::CheckedSub;

/// A primitive type at a use of the unit that declares it. A value is known by the natural that its
/// bytes are, the low byte first: it has one string of bytes, and no other value has that one
/// (`Demonstrandum.SuppliedType` in Lean).
#[derive(Debug, Clone)]
pub struct Primitive {
    /// The name of the type.
    pub key: Key,
    /// A number that the natural of each value is below.
    pub size: BigUint,
    /// In how many bytes a value is written. They hold each natural below the size.
    pub width: usize,
    /// Which naturals below the size are values.
    pub values: Values,
}

/// Which naturals below the size of a primitive type are its values.
#[derive(Debug, Clone)]
pub enum Values {
    /// Each is one, and is the rank of its value (`QuodLibrary.Arithmetic.Presented` in Lean). A
    /// coin of the type is drawn by its rank.
    Ranked,
    /// Those that pass a test at some numbers. The type has no coins.
    Tested(fn(&BigUint, &[BigUint]) -> bool, Vec<BigUint>),
}

/// A type is known by its name, since no two units of a run declare one.
impl PartialEq for Primitive {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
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

    /// The primitive type of a name. The limit is asked of the greatest natural that a value may
    /// have, before any value of it is made, so a run is never refused for which value one is.
    pub(crate) fn primitive(&self, key: &Key) -> Run<Rc<Primitive>> {
        let found = self.primitives.iter().find(|ty| ty.key == *key);
        let ty = found.ok_or(End::Fault("a primitive type that no unit declares"))?;
        let greatest = ty.greatest().unwrap_or_default();
        Natural::new(greatest, self.limit)?;
        Ok(ty.clone())
    }
}

impl Primitive {
    /// Whether there are coins of it.
    pub fn is_ranked(&self) -> bool {
        matches!(self.values, Values::Ranked)
    }

    /// Whether some value has a natural. The test is asked of one below the size alone.
    pub(crate) fn has(&self, natural: &BigUint) -> bool {
        *natural < self.size
            && match &self.values {
                Values::Ranked => true,
                Values::Tested(test, numbers) => test(natural, numbers),
            }
    }

    /// The greatest natural that a value may have; none where the type has no value.
    fn greatest(&self) -> Option<BigUint> {
        self.size.checked_sub(&1_u8.into())
    }

    /// Whether there is a natural below the size, and the bytes of a value hold each.
    pub(crate) fn fits(&self) -> bool {
        let bytes = self.greatest().map(|greatest| greatest.bits().div_ceil(8));
        bytes.is_some_and(|bytes| usize::try_from(bytes).is_ok_and(|bytes| bytes <= self.width))
    }
}
