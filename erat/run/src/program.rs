//! Code in hand with the units that it is run with.

use crate::end::{End, Refused, Run};
use crate::format::{read_value, write_value};
use crate::ground::{Family, Ground, Scope};
use crate::machine::Machine;
use crate::natural::count;
use crate::operation::World;
use crate::unit::Use;
use alloc::{rc::Rc, vec, vec::Vec};
use erat_code::{Header, OperationKey, Resolved, ResolvedPackage, Size, Vocabulary};
use num_bigint::BigUint;

/// Code in hand, each of whose declarations is one of a unit in use.
#[derive(Debug)]
pub struct Program<'a> {
    code: &'a Resolved,
    uses: Vec<Use>,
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
    /// code declares is to be declared by a unit in use, and declared alike. A kind of oracle
    /// message needs no unit, since nothing computes it: a package provides it.
    pub fn new(code: &'a Resolved, uses: Vec<Use>) -> Result<Self, Refused> {
        let declared =
            |has: &dyn Fn(&Vocabulary) -> bool| uses.iter().any(|one| has(&one.declared));
        for own in vocabularies(code) {
            for ty in &own.types {
                if !declared(&|unit| unit.types.contains(ty)) {
                    return Err(Refused::Declaration(ty.key.clone()));
                }
            }
            for function in &own.functions {
                if !declared(&|unit| unit.functions.contains(function)) {
                    return Err(Refused::Declaration(function.key.clone()));
                }
            }
            for operation in &own.operations {
                if !declared(&|unit| unit.operations.contains(operation)) {
                    let (OperationKey::Declared { key } | OperationKey::OfKind { kind: key, .. }) =
                        &operation.key;
                    return Err(Refused::Declaration(key.clone()));
                }
            }
        }
        Ok(Self { code, uses })
    }

    /// The scope of the signature at naturals: those of the instance stand first in them.
    fn scope(&self, naturals: &[BigUint]) -> Run<Scope> {
        let own = count(&self.code.naturals)?;
        let (own, rest) = naturals.split_at_checked(own).ok_or(Refused::Naturals)?;
        if self.code.code.signature.naturals != rest.len().into() {
            return Err(Refused::Naturals.into());
        }
        Ok(Scope {
            naturals: Rc::new(rest.to_vec()),
            families: Family::bound(&self.code.families, own),
            indices: vec![],
        })
    }

    /// Run the program at naturals on arguments, each the format of a value of its type: the
    /// format of the result. No natural and no string of bytes that the run computes is longer
    /// than the limit, in bytes.
    pub fn run(
        &self,
        world: &mut dyn World,
        naturals: &[BigUint],
        arguments: &[&[u8]],
        limit: usize,
    ) -> Run<Vec<u8>> {
        let signature = &self.code.code.signature;
        let scope = self.scope(naturals)?;
        if signature.parameters.len() != arguments.len() {
            return Err(Refused::Arguments.into());
        }
        let mut values = vec![];
        for (place, (ty, bytes)) in signature.parameters.iter().zip(arguments).enumerate() {
            match read_value(&Ground::of(ty, &scope)?, bytes)? {
                Some((value, [])) => values.push(value),
                _ => return Err(Refused::Argument(place).into()),
            }
        }
        let mut machine = Machine::new(world, &self.uses, limit);
        let result = machine.definition(self.code, naturals, values, None)?;
        let mut out = vec![];
        write_value(&Ground::of(&signature.result, &scope)?, &result, &mut out)?;
        Ok(out)
    }
}

impl Family {
    /// The families that an instance binds, read at the naturals of the instance.
    pub(crate) fn bound(families: &[erat_code::Ty], own: &[BigUint]) -> Rc<Vec<Self>> {
        let scope = Scope {
            naturals: Rc::new(own.to_vec()),
            families: Rc::new(vec![]),
            indices: vec![],
        };
        let written = |ty: &erat_code::Ty| Self::Written(Rc::new(ty.clone()), scope.clone());
        Rc::new(families.iter().map(written).collect())
    }
}

impl End {
    pub(crate) const SCOPE: Self = Self::Fault("a value out of scope");
}
