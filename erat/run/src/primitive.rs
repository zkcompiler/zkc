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
    /// In how many bytes a value is written.
    pub width: usize,
    /// Which naturals are values. The bytes hold each.
    pub values: Values,
}

/// Which naturals are the values of a primitive type.
#[derive(Debug, Clone)]
pub enum Values {
    /// Each below a size, and it is the rank of its value (`QuodLibrary.Arithmetic.Presented` in
    /// Lean). A coin of the type is drawn by its rank.
    Ranked(BigUint),
    /// Those below a size that pass a test at some numbers. The type has no coins.
    Tested(BigUint, fn(&BigUint, &[BigUint]) -> bool, Vec<BigUint>),
    /// Each that the bytes hold: a value is a string of so many bytes. The type has no coins.
    Strings,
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
    /// What they are made with in a run with a limit where units declare some primitive types.
    pub fn new(limit: Limit, primitives: Rc<Vec<Rc<Primitive>>>) -> Self {
        Self { limit, primitives }
    }

    /// The primitive type of a name. The limit is asked of the greatest natural that a value may
    /// have, before any value of it is made, so a run is never refused for which value one is.
    pub(crate) fn primitive(&self, key: &Key) -> Run<Rc<Primitive>> {
        let found = self.primitives.iter().find(|ty| ty.key == *key);
        let ty = found.ok_or(End::Fault("a primitive type that no unit declares"))?;
        match ty.size() {
            Some(size) => {
                let greatest = greatest(size).unwrap_or_default();
                Natural::new(greatest, self.limit)?;
            }
            None => self.limit.admit(ty.width)?,
        }
        Ok(ty.clone())
    }
}

impl Primitive {
    /// How many values it has, where there are coins of it: a natural below is the rank of one.
    pub fn ranks(&self) -> Option<&BigUint> {
        match &self.values {
            Values::Ranked(size) => Some(size),
            Values::Tested(..) | Values::Strings => None,
        }
    }

    /// The number that the natural of each value is below, where the bytes do not say it.
    pub(crate) fn size(&self) -> Option<&BigUint> {
        match &self.values {
            Values::Ranked(size) | Values::Tested(size, ..) => Some(size),
            Values::Strings => None,
        }
    }

    /// Whether some value has a natural. The test is asked of one below the size alone.
    pub(crate) fn has(&self, natural: &BigUint) -> bool {
        match &self.values {
            Values::Ranked(size) => natural < size,
            Values::Tested(size, test, numbers) => natural < size && test(natural, numbers),
            Values::Strings => self.holds(natural),
        }
    }

    /// Whether the bytes of a value hold the natural of each: there is a natural below the size,
    /// and they hold the greatest. Strings have no size, and each is its bytes.
    pub(crate) fn fits(&self) -> bool {
        let holds = |size| greatest(size).is_some_and(|greatest| self.holds(&greatest));
        self.size().is_none_or(holds)
    }

    /// Whether the bytes of a value hold a natural.
    fn holds(&self, natural: &BigUint) -> bool {
        usize::try_from(natural.bits().div_ceil(8)).is_ok_and(|bytes| bytes <= self.width)
    }
}

/// The greatest natural below a size, if there is one.
fn greatest(size: &BigUint) -> Option<BigUint> {
    size.checked_sub(&1_u8.into())
}
