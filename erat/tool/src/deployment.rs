//! A deployment: the units of a program and the hash functions that compute their operations.

use crate::digest::{DECLARATIONS, hashed};
use crate::hash::{Hash, hash_named};
use crate::refusal::Refusal;
use crate::rule;
use erat_code::{Carrier, ClosedDeployment, Implementation, OperationKey, Pin, Resolved, UnitUse};
use erat_run::{Operation, Part, Program, Refused, Run, Unit, Units, Value, unit_named};
use num_bigint::BigUint;
use std::collections::BTreeSet;
use std::slice;

/// The number of the format of values that is known.
const FORMAT: u8 = 0;

/// A use of a unit in a deployment, with what computes the operations of the unit.
#[derive(Debug, Clone)]
pub struct Use {
    /// The use.
    pub unit: erat_run::Use,
    /// The hash function that computes the operations, if one does.
    pub hash: Option<&'static Hash>,
}

/// The units that programs are run with.
#[derive(Debug)]
pub struct Deployment {
    units: Units,
    uses: Vec<Use>,
}

/// The parts of a deployment in their order, each with its uses.
type Parts<'a> = [(Part, &'a [UnitUse]); 3];

/// Whether the keys of each part are in increasing order, a shorter one before a longer one, no
/// two uses have one key, and none has the empty key.
fn ordered(parts: &Parts<'_>) -> Result<(), Refusal> {
    let mut seen = BTreeSet::new();
    for (_, uses) in parts {
        let mut before = None;
        for UnitUse { key, .. } in *uses {
            let here = Some((key.0.0.len(), key));
            if key.0.0.is_empty() || here < before || !seen.insert(key) {
                return Err(Refusal::Order(key.clone()));
            }
            before = here;
        }
    }
    Ok(())
}

/// Whether each kind of messages that a use declares is declared once and has a commitment under
/// its key, and each commitment such a kind.
fn served(commitments: &[UnitUse], uses: &[Use]) -> Result<(), Refusal> {
    let mut kinds = BTreeSet::new();
    let declared = uses
        .iter()
        .flat_map(|one| &one.unit.declared.vocabulary.kinds);
    for kind in declared {
        if !kinds.insert(&kind.key) {
            return Err(Refusal::Kind(kind.key.clone()));
        }
    }
    let served = commitments.iter().map(|one| &one.key).collect();
    match kinds.symmetric_difference(&served).next() {
        Some(key) => Err(Refusal::Kind((*key).clone())),
        None => Ok(()),
    }
}

impl Use {
    /// The use that a record of a deployment has at a part and a capacity: the unit as it is here,
    /// if it has the part, takes the use and is what the pin says, and if the hash of the use
    /// answers all that the unit declares.
    fn pinned(
        units: &[&'static Unit],
        part: Part,
        record: &UnitUse,
        pin: &Pin,
        capacity: &BigUint,
    ) -> Result<Self, Refusal> {
        let key = || record.key.clone();
        let unit = unit_named(units, &record.unit.key, &record.unit.version)?;
        if unit.part != part || unit.opens != record.implementations.len() {
            return Err(Refusal::Use(key()));
        }
        let meaning = unit.meaning.ok_or_else(|| Refusal::Unserved(key()))?;
        let hash = match record.implementations.as_slice() {
            [] => None,
            [Implementation::Named { function }] => Some(hash_named(function)?),
            _ => return Err(Refusal::Use(key())),
        };
        let unit = unit.used(key(), record.arguments.clone(), capacity)?;
        // The declarations that a unit makes, and then all that they are written over.
        let declared = &unit.declared;
        let both = (declared.vocabulary.clone(), declared.fragment.clone());
        if hashed(DECLARATIONS, &both) != pin.declarations {
            return Err(Refusal::Declarations(key()));
        }
        if meaning != pin.meaning {
            return Err(Refusal::Meaning(key()));
        }
        let mut operations = declared.vocabulary.operations.iter();
        if operations.all(|one| hash.is_some_and(|hash| hash.answers(one))) {
            Ok(Self { unit, hash })
        } else {
            Err(Refusal::Unanswered(key()))
        }
    }

    /// This use with its hash, where the hash computes an operation.
    fn serves(&self, key: &OperationKey) -> Option<(&Self, &'static Hash)> {
        let mut declared = self.unit.declared.vocabulary.operations.iter();
        let hash = self.hash?;
        declared.any(|own| own.key == *key).then_some((self, hash))
    }
}

impl Deployment {
    /// The deployment that a record says, at some units. At the units of the library it is served
    /// where Lean closes it at the records of its library (`Quod.Datum.ClosedDeployment.closed`),
    /// but where no line carries the proof, where a hash is not known or does not answer all that
    /// its unit declares, and where the value of a primitive type has more bytes than a `usize`
    /// counts: these are refused here.
    ///
    /// At units in general the two differ in more. Lean counts the arguments of a use, which is
    /// left here to what the unit takes. It checks what the units declare together, and what each
    /// is written over, as a vocabulary, such as that the function which reads a kind is declared.
    /// And it refuses two classes of queries that are counted under one name, which say nothing of
    /// a run. Here alone it is asked that a unit leaves one function open at the most, since no
    /// rule says which of two hashes an operation asks, and that a primitive type has a value and
    /// that its bytes hold each. No statement is about an instance where a use names two hashes, or
    /// one that is not known or does not answer all that its unit declares
    /// (`Demonstrandum.HashRule.answerAll`).
    pub fn closed<'a>(
        units: &[&'static Unit],
        record: &'a ClosedDeployment,
    ) -> Result<Self, Refusal> {
        let choices = &record.choices;
        if choices.format != FORMAT.into() {
            return Err(Refusal::Format(choices.format.clone()));
        }
        let Carrier::Line { transport, .. } = &choices.carrier else {
            return Err(Refusal::Carrier);
        };
        let parts: Parts<'_> = [
            (Part::Transport, slice::from_ref(transport)),
            (Part::Commitment, &choices.commitments),
            (Part::Protocol, &choices.uses),
        ];
        ordered(&parts)?;
        let uses = |(part, uses): (Part, &'a [UnitUse])| uses.iter().map(move |one| (part, one));
        let all: Vec<_> = parts.into_iter().flat_map(uses).collect();
        if all.len() != record.pins.len() {
            return Err(Refusal::Pins);
        }
        let pinned = |((part, one), pin): ((Part, &UnitUse), &Pin)| {
            Use::pinned(units, part, one, pin, &record.capacity)
        };
        let uses: Vec<Use> = all
            .into_iter()
            .zip(&record.pins)
            .map(pinned)
            .collect::<Result<_, _>>()?;
        served(&choices.commitments, &uses)?;
        Ok(Self::new(uses)?)
    }

    /// The deployment of some uses, whose units are to stand together: a program takes what a unit
    /// declares by its name, and does not say of which unit.
    pub fn new(uses: Vec<Use>) -> Result<Self, Refused> {
        let units = Units::new(uses.iter().map(|one| one.unit.clone()).collect())?;
        Ok(Self { units, uses })
    }

    /// The program of some code, each of whose declarations is to be one of a unit here.
    pub fn program<'a>(&'a self, code: &'a Resolved) -> Result<Program<'a>, Refused> {
        Program::new(code, &self.units)
    }

    /// The hash function that computes an operation, with the bytes that it is asked at and the
    /// number of bytes that it gives. An operation that takes what may hold a handle, or whose
    /// reply is not bytes, is refused at the types that it is asked at.
    pub fn asked(&self, operation: &Operation<'_>) -> Run<(&'static Hash, Vec<u8>, usize)> {
        let serving = self.uses.iter().find_map(|one| one.serves(operation.key));
        let (of, hash) = serving.ok_or_else(|| Refused::Operation(operation.key.clone()))?;
        let mut left = operation.limit().0;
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
        rule::filled(&operation.reply()?, &mut output.into_iter(), operation)
    }
}
