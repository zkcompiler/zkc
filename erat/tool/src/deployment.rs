//! A deployment: the units of a program and the hash functions that compute their operations.

use crate::hash::Hash;
use crate::rule;
use erat_code::{Key, OperationKey, Resolved};
use erat_run::{Operation, Program, Refused, Run, Units, Value};

/// A unit in a deployment.
#[derive(Debug, Clone)]
pub struct Use {
    /// The name of the use, which the inputs of its hash hold.
    pub key: Key,
    /// The unit at its arguments.
    pub unit: erat_run::Use,
    /// The hash function that computes the operations of the unit, if one does.
    pub hash: Option<&'static Hash>,
}

/// The units that programs are run with.
#[derive(Debug)]
pub struct Deployment {
    units: Units,
    uses: Vec<Use>,
}

impl Use {
    /// This use with its hash, where the hash computes an operation.
    fn serves(&self, key: &OperationKey) -> Option<(&Self, &'static Hash)> {
        let mut declared = self.unit.declared.operations.iter();
        let hash = self.hash?;
        declared.any(|own| own.key == *key).then_some((self, hash))
    }
}

impl Deployment {
    /// The deployment of some uses. Two that declare one name are refused, since a program does
    /// not say which it means; and so is a hash of what is not bytes.
    pub fn new(uses: Vec<Use>) -> Result<Self, Refused> {
        for one in uses.iter().filter(|one| one.hash.is_some()) {
            let mut operations = one.unit.declared.operations.iter();
            if let Some(declared) = operations.find(|declared| !rule::has_input(declared)) {
                return Err(Refused::NotBytes(declared.key.clone()));
            }
        }
        let units = Units::new(uses.iter().map(|one| one.unit.clone()).collect())?;
        Ok(Self { units, uses })
    }

    /// The program of some code, each of whose declarations is to be one of a unit here.
    pub fn program<'a>(&'a self, code: &'a Resolved) -> Result<Program<'a>, Refused> {
        Program::new(code, &self.units)
    }

    /// The hash function that computes an operation, with the bytes that it is asked at and the
    /// number of bytes that it gives.
    pub fn asked(&self, operation: &Operation<'_>) -> Run<(&'static Hash, Vec<u8>, usize)> {
        let serving = self.uses.iter().find_map(|one| one.serves(operation.key));
        let (of, hash) = serving.ok_or_else(|| Refused::Operation(operation.key.clone()))?;
        let mut left = operation.limit;
        let count = rule::byte_count(&operation.reply()?, operation.key, &mut left)?;
        Ok((hash, rule::input(of, operation, count)?, count))
    }
}

/// The world of a deployed program: the hashes of the deployment, and nothing else.
#[derive(Debug)]
pub struct World<'a>(pub &'a Deployment);

impl erat_run::World for World<'_> {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        let (hash, input, count) = self.0.asked(operation)?;
        let output = (hash.expand)(&input, count);
        rule::filled(&operation.reply()?, &mut output.into_iter(), operation.key)
    }
}
