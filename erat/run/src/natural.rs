//! Naturals: the static expressions and sizes of code at the naturals in scope.

use crate::end::{End, Refused, Run};
use alloc::{vec, vec::Vec};
use erat_code::{Atom, NatExpr, Size};
use num_bigint::BigUint;
use num_traits::{CheckedDiv, CheckedSub};

/// The most bits of a natural that a power in code makes. A power is the one static form whose
/// value is not of the size of the code and its naturals.
const POWER_BITS: u64 = 1 << 27;

pub(crate) fn sum(left: BigUint, right: BigUint) -> BigUint {
    [left, right].into_iter().sum()
}

pub(crate) fn product(left: BigUint, right: BigUint) -> BigUint {
    [left, right].into_iter().product()
}

/// The quotient and the remainder; none by zero.
pub(crate) fn divided(value: &BigUint, by: &BigUint) -> Option<(BigUint, BigUint)> {
    let quotient = value.checked_div(by)?;
    let rest = value.checked_sub(&product(quotient.clone(), by.clone()))?;
    Some((quotient, rest))
}

pub(crate) fn zero() -> BigUint {
    BigUint::default()
}

pub(crate) fn is_zero(value: &BigUint) -> bool {
    value.bits() == 0
}

/// A count that this machine has.
pub(crate) fn count(value: &BigUint) -> Run<usize> {
    usize::try_from(value).map_err(|_| End::NotRun("a count above the machine's"))
}

/// What stands at a position. A position in code has no bound: one above the machine's stands
/// at nothing.
pub(crate) fn at_place<'a, T>(items: &'a [T], position: &BigUint) -> Option<&'a T> {
    items.get(usize::try_from(position).ok()?)
}

fn in_scope(values: &[BigUint], position: &BigUint) -> Run<BigUint> {
    at_place(values, position)
        .cloned()
        .ok_or(End::Fault("a natural out of scope"))
}

fn power(base: &BigUint, exponent: &BigUint) -> Run<BigUint> {
    if base.bits() <= 1 {
        // Zero to the zero is one.
        return Ok(if is_zero(exponent) {
            1_u8.into()
        } else {
            base.clone()
        });
    }
    let exponent = u32::try_from(exponent).map_err(|_| Refused::Limit)?;
    if base.bits().saturating_mul(exponent.into()) > POWER_BITS {
        return Err(Refused::Limit.into());
    }
    Ok(base.pow(exponent))
}

/// The value of a static expression. A difference below zero and a quotient by zero are a stop.
pub(crate) fn natural(value: &NatExpr, naturals: &[BigUint], indices: &[BigUint]) -> Run<BigUint> {
    let of = |value: &NatExpr| natural(value, naturals, indices);
    Ok(match value {
        NatExpr::Literal { value } => value.clone(),
        NatExpr::Parameter { position } => in_scope(naturals, position)?,
        NatExpr::Index { depth } => in_scope(indices, depth)?,
        NatExpr::Add { left, right } => sum(of(left)?, of(right)?),
        NatExpr::Mul { left, right } => product(of(left)?, of(right)?),
        NatExpr::Sub { left, right } => of(left)?.checked_sub(&of(right)?).ok_or(End::Stop)?,
        NatExpr::Div { left, right } => of(left)?.checked_div(&of(right)?).ok_or(End::Stop)?,
        NatExpr::Pow { base, exponent } => power(&of(base)?, &of(exponent)?)?,
        NatExpr::BitLength { value } => of(value)?.bits().into(),
    })
}

/// The value of a size.
pub(crate) fn size(value: &Size, naturals: &[BigUint], indices: &[BigUint]) -> Run<BigUint> {
    let mut total = zero();
    for term in &value.terms {
        let mut factor = term.coefficient.clone();
        for atom in &term.atoms {
            factor = product(factor, atom_value(atom, naturals, indices)?);
        }
        let exponent = size(&term.exponent, naturals, indices)?;
        // Zero times a power is zero, however large the power.
        if !is_zero(&factor) {
            total = sum(total, product(factor, power(&2_u8.into(), &exponent)?));
        }
    }
    Ok(total)
}

fn atom_value(atom: &Atom, naturals: &[BigUint], indices: &[BigUint]) -> Run<BigUint> {
    match atom {
        Atom::Parameter { position } => in_scope(naturals, position),
        Atom::Index { depth } => in_scope(indices, depth),
        // A position past the table gives zero.
        Atom::Select { values, position } => {
            let position = size(position, naturals, indices)?;
            Ok(at_place(values, &position).cloned().unwrap_or_default())
        }
        Atom::Sum { body, count: bound } => {
            let mut total = zero();
            for place in 0..count(&size(bound, naturals, indices)?)? {
                let mut inner = vec![BigUint::from(place)];
                inner.extend_from_slice(indices);
                total = sum(total, size(body, naturals, &inner)?);
            }
            Ok(total)
        }
    }
}

pub(crate) fn sizes(all: &[Size], naturals: &[BigUint], indices: &[BigUint]) -> Run<Vec<BigUint>> {
    all.iter().map(|one| size(one, naturals, indices)).collect()
}
