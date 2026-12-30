//! A deployment: the units of a program and the hash functions that compute their operations.

use crate::hash::{Hash, hash_named};
use crate::refusal::Refusal;
use crate::release::Release;
use crate::rule::{Front, Input, byte_count, filled};
use crate::sample::is_sample;
use erat_code::{
    Carrier, ClosedDeployment, CommitmentUse, Digest, Implementation, InterfaceUse, KindDecl,
    OperationKey, Pin, Resolved, UnitUse,
};
use erat_run::{Declared, Operation, Part, Program, Refused, Run, Unit, Units, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::iter;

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

/// Whether the keys of each part are in increasing order, a shorter one before a longer one, no
/// two uses have one key, and none has the empty key. The uses stand in the order of their parts.
fn ordered(uses: &[(Part, UnitUse)]) -> Result<(), Refusal> {
    let mut seen = BTreeSet::new();
    let mut before = None;
    for (part, UnitUse { key, .. }) in uses {
        let here = Some((part, key.0.0.len(), key));
        if key.0.0.is_empty() || here < before || !seen.insert(key) {
            return Err(Refusal::Order(key.clone()));
        }
        before = here;
    }
    Ok(())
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
    pub fn closed(
        units: &[&'static Unit],
        release: &Release,
        record: &ClosedDeployment,
    ) -> Result<Self, Refusal> {
        let choices = &record.choices;
        if choices.format != FORMAT.into() {
            return Err(Refusal::Format(choices.format.clone()));
        }
        let Carrier::Line { transport, .. } = &choices.carrier else {
            return Err(Refusal::Carrier);
        };
        let commitments = choices.commitments.iter().map(CommitmentUse::unit_use);
        let commitments = commitments.map(|one| (Part::Commitment, one));
        let protocol = choices.uses.iter().map(|one| (Part::Protocol, one.clone()));
        let transport = iter::once((Part::Transport, transport.clone()));
        let all: Vec<_> = transport.chain(commitments).chain(protocol).collect();
        ordered(&all)?;
        if all.len() != record.pins.len() {
            return Err(Refusal::Pins);
        }
        let declared = release.declared(&record.pins)?;
        let pinned = |((part, one), (declared, pin)): ((_, UnitUse), (_, &Pin))| {
            Use::pinned(units, part, &one, declared, pin.meaning)
        };
        let uses: Vec<Use> = all
            .into_iter()
            .zip(declared.into_iter().zip(&record.pins))
            .map(pinned)
            .collect::<Result<_, _>>()?;
        let kinds = choices.commitments.iter().map(|one| one.kind.clone());
        Ok(Self::new(kinds.collect(), uses)?)
    }

    /// The deployment of some uses, whose units are to stand together beside the kinds of messages
    /// that their commitments serve: a program takes what a unit declares by its name, and does not
    /// say of which unit.
    pub fn new(kinds: Vec<KindDecl>, uses: Vec<Use>) -> Result<Self, Refused> {
        let units = Units::new(kinds, uses.iter().map(|one| one.unit.clone()).collect())?;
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

    /// The hash function that computes an operation, with what it is asked at and the number of
    /// bytes that it gives. An operation that takes what may hold a handle, or whose reply is not
    /// bytes, is refused at the types that it is asked at.
    pub fn asked(&self, operation: &Operation<'_>) -> Run<(&'static Hash, Input, usize)> {
        let serving = self.serving(operation.key);
        let (of, hash) = serving.ok_or_else(|| Refused::Operation(operation.key.clone()))?;
        let mut left = operation.limit().0;
        let count = byte_count(&operation.reply()?, operation.key, &mut left)?;
        Ok((hash, Input::new(of, operation, count)?, count))
    }
}

/// The world of a deployed program: the hashes of the deployment, and nothing else. It keeps how
/// far a hash was at the last question of each operation. What it answers does not say so.
#[derive(Debug)]
pub struct World<'a> {
    deployment: &'a Deployment,
    /// What is kept of each operation, by the frame of its tag.
    fronts: BTreeMap<Vec<u8>, Front>,
}

impl<'a> World<'a> {
    /// The world of a deployment, before any question.
    pub fn new(deployment: &'a Deployment) -> Self {
        let fronts = BTreeMap::new();
        Self { deployment, fronts }
    }
}

impl erat_run::World for World<'_> {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        let (hash, input, count) = self.deployment.asked(operation)?;
        let front = self.fronts.entry(input.tag.clone());
        let front = front.or_insert_with(|| Front::new(hash, &input));
        let output = front.output(&input, count);
        filled(&operation.reply()?, &mut output.into_iter(), operation)
    }
}
