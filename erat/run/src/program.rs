//! Code in hand with the units that it is run with.

use crate::end::{End, Refused, Run};
use crate::format::{read_value, write_value};
use crate::ground::{Family, Ground, Scope};
use crate::machine::Machine;
use crate::natural::{Limit, Natural};
use crate::operation::World;
use crate::primitive::Basis;
use crate::unit::Units;
use alloc::{rc::Rc, vec, vec::Vec};
use erat_code::{Header, Resolved, ResolvedPackage, Size, Ty};
use num_bigint::BigUint;

/// Code in hand, each of whose declarations is one of a unit.
#[derive(Debug)]
pub struct Program<'a> {
    code: &'a Resolved,
    units: &'a Units,
}

/// The definition or the package of an instance, and the types that the instance binds in it.
type Bound<'c> = (&'c Header, &'c [Ty]);

/// An instance and all that it links.
fn instances<'c>(
    own: Bound<'c>,
    slots: &'c [(Resolved, Vec<Size>)],
    packages: &'c [(ResolvedPackage, Vec<Size>)],
    out: &mut Vec<Bound<'c>>,
) {
    out.push(own);
    for (one, _) in slots {
        let own = (&one.code.header, one.families.as_slice());
        instances(own, &one.slots, &one.packages, out);
    }
    for (one, _) in packages {
        let own = (&one.code.header, one.families.as_slice());
        instances(own, &one.slots, &one.packages, out);
    }
}

/// The naturals that a program is run at, each within the limit.
fn naturals_within(naturals: &[BigUint], limit: Limit) -> Run<Vec<Natural>> {
    let naturals = naturals.iter().cloned();
    naturals.map(|value| Natural::new(value, limit)).collect()
}

impl<'a> Program<'a> {
    /// The program of some code with units. Each primitive type, function and operation that the
    /// code declares is to be declared by a unit, and declared alike, and so is each primitive type
    /// that an instance binds, which the code of the instance need not declare. Each kind of oracle
    /// message that it declares is to be one that a commitment here serves, in the same words. No
    /// unit computes a kind: a package provides it.
    pub fn new(code: &'a Resolved, units: &'a Units) -> Result<Self, Refused> {
        let mut found = vec![];
        let own = (&code.code.header, code.families.as_slice());
        instances(own, &code.slots, &code.packages, &mut found);
        for (header, families) in found {
            units.declare(&header.vocabulary, Refused::Declaration)?;
            families.iter().try_for_each(|ty| units.provide(ty))?;
        }
        Ok(Self { code, units })
    }

    /// The types of the parameters and of the result at naturals.
    pub fn signature(&self, naturals: &[BigUint], limit: Limit) -> Run<(Vec<Ground>, Ground)> {
        let naturals = naturals_within(naturals, limit)?;
        let scope = self.scope(&naturals, &self.units.basis(limit)?)?;
        let signature = &self.code.code.signature;
        let parameters = Ground::all(&signature.parameters, &scope)?;
        Ok((parameters, Ground::of(&signature.result, &scope)?))
    }

    /// The scope of the signature at naturals: those of the instance stand first in them.
    fn scope(&self, naturals: &[Natural], basis: &Basis) -> Run<Scope> {
        let own = usize::try_from(&self.code.naturals).ok();
        let (own, rest) = own
            .and_then(|own| naturals.split_at_checked(own))
            .ok_or(Refused::Naturals)?;
        if self.code.code.signature.naturals != rest.len().into() {
            return Err(Refused::Naturals.into());
        }
        Ok(Scope {
            naturals: Rc::new(rest.to_vec()),
            families: Family::bound(&self.code.families, own, basis),
            indices: vec![],
            basis: basis.clone(),
        })
    }

    /// Run the program at naturals on arguments, each the format of a value of its type: the
    /// format of the result. A run that would make a natural or a string of more bytes than the
    /// limit, or a sequence of more items, is refused. So is one that is given a longer natural or
    /// an argument with one, or an argument whose sequences have more items in all, and one whose
    /// result has a longer format.
    pub fn run(
        &self,
        world: &mut dyn World,
        naturals: &[BigUint],
        arguments: &[&[u8]],
        limit: Limit,
    ) -> Run<Vec<u8>> {
        let signature = &self.code.code.signature;
        let naturals = naturals_within(naturals, limit)?;
        let basis = self.units.basis(limit)?;
        let scope = self.scope(&naturals, &basis)?;
        if signature.parameters.len() != arguments.len() {
            return Err(Refused::Arguments.into());
        }
        let mut values = vec![];
        for (place, (ty, bytes)) in signature.parameters.iter().zip(arguments).enumerate() {
            match read_value(&Ground::of(ty, &scope)?, bytes, limit)? {
                Some((value, [])) => values.push(value),
                _ => return Err(Refused::Argument(place).into()),
            }
        }
        let mut machine = Machine::new(world, self.units, basis);
        let result = machine.definition(self.code, &naturals, values, None)?;
        write_value(&Ground::of(&signature.result, &scope)?, &result, limit)
    }
}

impl Family {
    /// The families that an instance binds, read at the naturals of the instance.
    pub(crate) fn bound(
        families: &[erat_code::Ty],
        own: &[Natural],
        basis: &Basis,
    ) -> Rc<Vec<Self>> {
        let scope = Scope {
            naturals: Rc::new(own.to_vec()),
            families: Rc::new(vec![]),
            indices: vec![],
            basis: basis.clone(),
        };
        let written = |ty: &erat_code::Ty| Self::Written(Rc::new(ty.clone()), scope.clone());
        Rc::new(families.iter().map(written).collect())
    }
}

impl End {
    pub(crate) const SCOPE: Self = Self::Fault("a value out of scope");
}
