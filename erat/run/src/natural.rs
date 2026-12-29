//! The limit of a run, its naturals, and the static expressions and sizes of code.

use crate::end::{End, Refused, Run};
use alloc::{vec, vec::Vec};
use core::ops::{Deref, Shl};
use erat_code::{Atom, NatExpr, Size};
use num_bigint::BigUint;
use num_traits::{CheckedEuclid, CheckedSub, Pow};

/// The limit of a run: the most bytes of a natural and of a string, and the most items of a
/// sequence. A [`Natural`], a [`Text`](crate::Text) and a [`Row`](crate::Row) are made with a
/// limit or are a part of one that was; a natural may also be that of a value of a primitive type,
/// whose greatest one the limit was asked of. There is no other way. A run makes each with its own
/// limit; what a world replies the world makes, with the limit that the operation names.
#[derive(Debug, Clone, Copy)]
pub struct Limit(pub usize);

impl Limit {
    /// Refuse more bytes or items than the limit.
    pub(crate) fn admit(self, count: usize) -> Run<()> {
        if count > self.0 {
            return Err(Refused::Limit.into());
        }
        Ok(())
    }

    /// How many items a natural says, where they are within the limit.
    pub(crate) fn count(self, value: &Natural) -> Run<usize> {
        let count = usize::try_from(&value.0).map_err(|_| Refused::Limit)?;
        self.admit(count)?;
        Ok(count)
    }

    /// Refuse a natural of more bits than the limit has.
    pub(crate) fn admit_bits(self, bits: u64) -> Run<()> {
        let bytes = usize::try_from(bits.div_ceil(8)).map_err(|_| Refused::Limit)?;
        self.admit(bytes)
    }
}

/// The natural of an argument is that of no value of its type.
const ABOVE: End = End::Fault("a natural above the size");

/// A natural of a run. The operations that make a longer one take the limit. A sum or a product of
/// two naturals within it is computed and then looked at; a power is first bounded from below,
/// since it may be longer than any memory.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Natural(BigUint);

impl Deref for Natural {
    type Target = BigUint;
    fn deref(&self) -> &BigUint {
        &self.0
    }
}

impl Natural {
    /// A natural, which is refused above the limit.
    pub(crate) fn new(value: impl Into<BigUint>, limit: Limit) -> Run<Self> {
        let value = value.into();
        limit.admit_bits(value.bits())?;
        Ok(Self(value))
    }

    /// The natural that an item of a sequence is, where it is held as a byte. The limit was asked
    /// of the number of the items, so it is one at least, and no limit is asked here.
    pub(crate) fn of_byte(byte: u8) -> Self {
        Self(byte.into())
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.bits() == 0
    }

    pub(crate) fn plus(&self, other: &Self, limit: Limit) -> Run<Self> {
        Self::new([&self.0, &other.0].into_iter().sum::<BigUint>(), limit)
    }

    pub(crate) fn next(&self, limit: Limit) -> Run<Self> {
        self.plus(&Self(1_u8.into()), limit)
    }

    pub(crate) fn times(&self, other: &Self, limit: Limit) -> Run<Self> {
        Self::new([&self.0, &other.0].into_iter().product::<BigUint>(), limit)
    }

    /// The sum of the naturals of two values of a primitive type, modulo the size of the type,
    /// which is above both, by one subtraction. The limit was asked of the greatest below that
    /// size, so it is not asked here.
    pub(crate) fn sum_modulo(&self, other: &Self, size: &BigUint) -> Run<Self> {
        let sum: BigUint = [&self.0, &other.0].into_iter().sum();
        Self(sum.checked_sub(size).unwrap_or(sum)).below(size)
    }

    /// The first less the second, modulo the size, which is above both.
    pub(crate) fn difference_modulo(&self, other: &Self, size: &BigUint) -> Run<Self> {
        if let Some(rest) = self.minus(other) {
            return rest.below(size);
        }
        let over = Self([&self.0, size].into_iter().sum());
        over.minus(other).ok_or(ABOVE)
    }

    /// The natural, where it is below the size. Nobody asks a world whether the natural of a value
    /// that it replies is, so the sum and the difference of two may be above: that is a fault.
    fn below(self, size: &BigUint) -> Run<Self> {
        if self.0 < *size { Ok(self) } else { Err(ABOVE) }
    }

    /// Their product modulo the size.
    pub(crate) fn product_modulo(&self, other: &Self, size: &BigUint) -> Run<Self> {
        Self([&self.0, &other.0].into_iter().product()).modulo(size)
    }

    /// The power of the natural of such a value modulo the size. The time that it takes goes by the
    /// bits of the exponent.
    pub(crate) fn power_modulo(&self, exponent: &Self, size: &BigUint) -> Run<Self> {
        // Modulo zero the dependency's function panics.
        if size.bits() == 0 {
            return Err(End::Fault("a remainder by zero"));
        }
        Ok(Self(self.0.modpow(&exponent.0, size)))
    }

    /// The inverse of the natural modulo the size, by the extended algorithm of Euclid. It is zero
    /// where the natural has none.
    pub(crate) fn inverse_modulo(&self, size: &BigUint) -> Run<Self> {
        // Modulo zero the dependency's function panics.
        if size.bits() == 0 {
            return Err(End::Fault("a remainder by zero"));
        }
        Ok(Self(self.0.modinv(size).unwrap_or_default()))
    }

    /// The remainder by the size.
    pub(crate) fn modulo(&self, size: &BigUint) -> Run<Self> {
        let (_, rest) = self
            .divided(size)
            .ok_or(End::Fault("a remainder by zero"))?;
        Ok(rest)
    }

    /// The natural to a power, where zero to the zero is one.
    pub(crate) fn power(&self, exponent: &Self, limit: Limit) -> Run<Self> {
        if exponent.is_zero() {
            return Self::new(1_u8, limit);
        }
        // Zero and one are their own powers. Any other natural is at least a power of two with one
        // bit less than it has, so its own power has more bits than that exponent and this one.
        let least = self.bits().saturating_sub(1);
        if least == 0 {
            return Ok(self.clone());
        }
        let exponent = u64::try_from(&exponent.0).map_err(|_| Refused::Limit)?;
        limit.admit_bits(least.saturating_mul(exponent).saturating_add(1))?;
        Self::new(Pow::pow(&self.0, exponent), limit)
    }

    /// The natural times a power of two. Zero is zero, however large the power.
    fn shifted(&self, exponent: &Self, limit: Limit) -> Run<Self> {
        if self.is_zero() {
            return Ok(Self::default());
        }
        let exponent = u64::try_from(&exponent.0).map_err(|_| Refused::Limit)?;
        limit.admit_bits(self.bits().saturating_add(exponent))?;
        Self::new((&self.0).shl(exponent), limit)
    }

    /// The difference; none below zero.
    pub(crate) fn minus(&self, other: &Self) -> Option<Self> {
        self.0.checked_sub(&other.0).map(Self)
    }

    /// The quotient and the remainder; none by zero, at which the dependency's function for the
    /// two panics.
    pub(crate) fn divided(&self, by: &BigUint) -> Option<(Self, Self)> {
        if by.bits() == 0 {
            return None;
        }
        let (quotient, rest) = self.0.checked_div_rem_euclid(by)?;
        Some((Self(quotient), Self(rest)))
    }
}

/// A number of rounds that this machine counts.
pub(crate) fn rounds(value: &Natural) -> Run<usize> {
    usize::try_from(&value.0).map_err(|_| End::NotRun("more rounds than this machine counts"))
}

/// What stands at a position. A position in code has no bound: one above the machine's stands
/// at nothing.
pub(crate) fn at_place<'a, T>(items: &'a [T], position: &BigUint) -> Option<&'a T> {
    items.get(usize::try_from(position).ok()?)
}

/// What the naturals in code are read at.
#[derive(Clone, Copy)]
pub(crate) struct Numbers<'a> {
    /// The naturals of the instance.
    pub(crate) naturals: &'a [Natural],
    /// The public naturals, the innermost first.
    pub(crate) indices: &'a [Natural],
    /// The limit of the run.
    pub(crate) limit: Limit,
}

fn in_scope(values: &[Natural], position: &BigUint) -> Run<Natural> {
    let found = at_place(values, position);
    found.cloned().ok_or(End::Fault("a natural out of scope"))
}

impl Numbers<'_> {
    /// The value of a static expression. A difference below zero and a quotient by zero are a
    /// stop.
    pub(crate) fn natural(self, value: &NatExpr) -> Run<Natural> {
        type Operator = fn(&Natural, &Natural, Limit) -> Run<Natural>;
        let limit = self.limit;
        let (left, right, operator): (_, _, Operator) = match value {
            NatExpr::Literal { value } => return Natural::new(value.clone(), limit),
            NatExpr::Parameter { position } => return in_scope(self.naturals, position),
            NatExpr::Index { depth } => return in_scope(self.indices, depth),
            NatExpr::BitLength { value } => {
                return Natural::new(self.natural(value)?.bits(), limit);
            }
            NatExpr::Add { left, right } => (left, right, Natural::plus),
            NatExpr::Mul { left, right } => (left, right, Natural::times),
            NatExpr::Sub { left, right } => (left, right, |left, right, _| {
                left.minus(right).ok_or(End::Stop)
            }),
            NatExpr::Div { left, right } => (left, right, |left, right, _| {
                let (quotient, _) = left.divided(right).ok_or(End::Stop)?;
                Ok(quotient)
            }),
            NatExpr::Pow { base, exponent } => (base, exponent, Natural::power),
        };
        operator(&self.natural(left)?, &self.natural(right)?, limit)
    }

    /// The value of a size.
    pub(crate) fn size(self, value: &Size) -> Run<Natural> {
        let limit = self.limit;
        let mut total = Natural::default();
        for term in &value.terms {
            let mut factor = Natural::new(term.coefficient.clone(), limit)?;
            for atom in &term.atoms {
                factor = factor.times(&self.atom(atom)?, limit)?;
            }
            let exponent = self.size(&term.exponent)?;
            total = total.plus(&factor.shifted(&exponent, limit)?, limit)?;
        }
        Ok(total)
    }

    pub(crate) fn sizes(self, all: &[Size]) -> Run<Vec<Natural>> {
        all.iter().map(|one| self.size(one)).collect()
    }

    fn atom(self, atom: &Atom) -> Run<Natural> {
        match atom {
            Atom::Parameter { position } => in_scope(self.naturals, position),
            Atom::Index { depth } => in_scope(self.indices, depth),
            // A position past the table gives zero.
            Atom::Select { values, position } => {
                let found = at_place(values, &*self.size(position)?).cloned();
                Natural::new(found.unwrap_or_default(), self.limit)
            }
            Atom::Sum { body, count } => self.summed(body, rounds(&self.size(count)?)?),
        }
    }

    /// The sum of a size at each place below a count, which is the nearest index in it.
    fn summed(self, body: &Size, count: usize) -> Run<Natural> {
        let mut total = Natural::default();
        for place in 0..count {
            let mut indices = vec![Natural::new(place, self.limit)?];
            indices.extend_from_slice(self.indices);
            let inner = Numbers {
                indices: &indices,
                ..self
            };
            total = total.plus(&inner.size(body)?, self.limit)?;
        }
        Ok(total)
    }
}
