//! A deployment: the units of a program and the hash functions that compute their operations.

use crate::hash::{Hash, hash_named};
use crate::refusal::Refusal;
use crate::release::Release;
use crate::rule;
use crate::sample::is_sample;
use erat_code::{
    Carrier, ClosedDeployment, Digest, Implementation, InterfaceUse, OperationKey, Pin, Resolved,
    UnitUse,
};
use erat_run::{Declared, Operation, Part, Program, Refused, Run, Unit, Units, Value};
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
    /// The use that a record of a deployment has in a part, at a unit that declares some things
    /// there and has a meaning. What is computed here of the unit is to be for that part and to
    /// have that meaning, and the hash of the use is to answer all that the unit asks. A use names
    /// no hash of which its unit asks nothing.
    fn pinned(
        units: &[&'static Unit],
        part: Part,
        record: &UnitUse,
        declared: Declared,
        meaning: Digest,
    ) -> Result<Self, Refusal> {
        let key = || record.key.clone();
        let hash = match record.implementations.as_slice() {
            [] => None,
            [Implementation::Named { function }] => Some(hash_named(function)?),
            _ => return Err(Refusal::Use(key())),
        };
        let (name, arguments) = (record.unit.clone(), record.arguments.clone());
        let unit = erat_run::Use::new(units, key(), name, arguments, declared)?;
        if let Some(computed) = unit.computed() {
            if computed.part != part {
                return Err(Refusal::Use(key()));
            }
            if computed.meaning != Some(meaning) {
                return Err(Refusal::Meaning(key()));
            }
        }
        let operations = &unit.declared.vocabulary.operations;
        if operations.is_empty() && hash.is_some() {
            return Err(Refusal::Use(key()));
        }
        let answers = |one| hash.is_some_and(|hash| hash.answers(one));
        if operations.iter().all(answers) {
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
    /// The deployment that a record says, with what a release holds of what its units declare. It
    /// is served where what its programs rest on is known here: the format of values, the hash of
    /// each operation, and the functions and the primitive types that its units declare, each unit
    /// among some that compute them and with the meaning that its pin names.
    ///
    /// A theorem asks more of the deployment of an instance: that Lean closes it at the records of
    /// its library (`Quod.Datum.ClosedDeployment.closed`). What is not asked here, and what is
    /// refused here though a theorem may be about it, stands in one table of the guide
    /// (`docs/development.md`).
    pub fn closed<'a>(
        units: &[&'static Unit],
        release: &Release,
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
        let declared = release.declared(&record.pins)?;
        let pinned = |((part, one), (declared, pin)): (_, (_, &Pin))| {
            Use::pinned(units, part, one, declared, pin.meaning)
        };
        let uses: Vec<Use> = all
            .into_iter()
            .zip(declared.into_iter().zip(&record.pins))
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

    /// The use whose hash computes an operation, with the hash.
    fn serving(&self, key: &OperationKey) -> Option<(&Use, &'static Hash)> {
        self.uses.iter().find_map(|one| one.serves(key))
    }

    /// That a program may ask nothing but what is answered here: an operation that a unit in use
    /// declares, by its hash, and a sample, by the random bytes of a prover. A verifier that may
    /// draw a sample is refused when it draws one. What a program may ask is what its interface
    /// names, with what fills each parameter that its interface has.
    ///
    /// Lean asks of a program that its model answers what it may ask
    /// (`Demonstrandum.Execution.covers`), and that none of this is of an interaction
    /// (`Quod.Datum.Resolved.alone`). Of code that its check takes this is the same, but for a
    /// query of a kind: the model answers it out of the messages that were sent, and nothing here
    /// does. Of other code it leaves out what the program is to hear and is no send. A program that
    /// asks what its interface does not say is no checked code, and is refused when it asks.
    pub fn answers(&self, code: &Resolved) -> Result<(), Refused> {
        let interface = &code.code.signature.interface;
        let filled = interface.parameters.iter().filter_map(|one| {
            let (InterfaceUse::Direct { index } | InterfaceUse::Hear { index }) = one;
            code.interfaces.get(usize::try_from(index).ok()?)
        });
        let mut asked = interface.keys.iter().chain(filled.flatten());
        let unanswered = asked.find(|key| !is_sample(key) && self.serving(key).is_none());
        unanswered.map_or(Ok(()), |key| Err(Refused::Operation(key.clone())))
    }

    /// The hash function that computes an operation, with the bytes that it is asked at and the
    /// number of bytes that it gives. An operation that takes what may hold a handle, or whose
    /// reply is not bytes, is refused at the types that it is asked at.
    pub fn asked(&self, operation: &Operation<'_>) -> Run<(&'static Hash, Vec<u8>, usize)> {
        let serving = self.serving(operation.key);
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
