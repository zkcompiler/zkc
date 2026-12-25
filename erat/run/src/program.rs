//! Code in hand with the units that it is run with.

use crate::end::{End, Refused, Run};
use crate::format::{read_value, write_value};
use crate::ground::{Family, Ground, Scope};
use crate::machine::Machine;
use crate::natural::{Limit, Natural};
use crate::operation::World;
use crate::unit::Units;
use alloc::{rc::Rc, vec, vec::Vec};
use erat_code::{Header, Resolved, ResolvedPackage, Size, Vocabulary};
use num_bigint::BigUint;

/// Code in hand, each of whose declarations is one of a unit.
#[derive(Debug)]
pub struct Program<'a> {
    code: &'a Resolved,
    units: &'a Units,
}

/// The parts of code that hold a vocabulary.
fn headers<'c>(
    own: &'c Header,
    slots: &'c [(Resolved, Vec<Size>)],
    packages: &'c [(ResolvedPackage, Vec<Size>)],
    out: &mut Vec<&'c Header>,
) {
    out.push(own);
    for (code, _) in slots {
        headers(&code.code.header, &code.slots, &code.packages, out);
    }
    for (code, _) in packages {
        headers(&code.code.header, &code.slots, &code.packages, out);
    }
}

/// The vocabularies of code in hand: its own and those of all that it links.
fn vocabularies(code: &Resolved) -> impl Iterator<Item = &Vocabulary> {
    let mut found = vec![];
    headers(&code.code.header, &code.slots, &code.packages, &mut found);
    found.into_iter().map(|header| &header.vocabulary)
}

impl<'a> Program<'a> {
    /// The program of some code with units. Each primitive type, function and operation that the
    /// code declares is to be declared by a unit, and declared alike. A kind of oracle message
    /// needs no unit, since nothing computes it: a package provides it.
    pub fn new(code: &'a Resolved, units: &'a Units) -> Result<Self, Refused> {
        vocabularies(code).try_for_each(|own| units.declare(own))?;
        Ok(Self { code, units })
    }

    /// The scope of the signature at naturals: those of the instance stand first in them.
    fn scope(&self, naturals: &[Natural], limit: Limit) -> Run<Scope> {
        let own = usize::try_from(&self.code.naturals).ok();
        let (own, rest) = own
            .and_then(|own| naturals.split_at_checked(own))
            .ok_or(Refused::Naturals)?;
        if self.code.code.signature.naturals != rest.len().into() {
            return Err(Refused::Naturals.into());
        }
        Ok(Scope {
            naturals: Rc::new(rest.to_vec()),
            families: Family::bound(&self.code.families, own, limit),
            indices: vec![],
            limit,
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
        let naturals = naturals.iter().cloned();
        let naturals = naturals.map(|value| Natural::new(value, limit));
        let naturals = naturals.collect::<Run<Vec<_>>>()?;
        let scope = self.scope(&naturals, limit)?;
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
        let mut machine = Machine::new(world, self.units, limit);
        let result = machine.definition(self.code, &naturals, values, None)?;
        write_value(&Ground::of(&signature.result, &scope)?, &result, limit)
    }
}

impl Family {
    /// The families that an instance binds, read at the naturals of the instance.
    pub(crate) fn bound(
        families: &[erat_code::Ty],
        own: &[Natural],
        limit: Limit,
    ) -> Rc<Vec<Self>> {
        let scope = Scope {
            naturals: Rc::new(own.to_vec()),
            families: Rc::new(vec![]),
            indices: vec![],
            limit,
        };
        let written = |ty: &erat_code::Ty| Self::Written(Rc::new(ty.clone()), scope.clone());
        Rc::new(families.iter().map(written).collect())
    }
}

impl End {
    pub(crate) const SCOPE: Self = Self::Fault("a value out of scope");
}
