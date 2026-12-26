//! Releases made here, for what the one that Lean writes does not hold: instances of programs of a
//! few statements over a line, and records of deployments that are wrong in one place.

use crate::build::positions;
use crate::hex;
use crate::runs::key;
use erat_code::{
    Bytes, Canonical, Carrier, ClosedDeployment, DeploymentChoices, Digest, Implementation,
    InstanceRecord, Node, Pin, Resolved, ResolvedPackage, Size, UnitName, UnitUse, encode_part,
};
use erat_run::{Declared, LIBRARY, Unit};
use sha2::{Digest as _, Sha256};

/// The name of a hash that is known.
pub const HASH: &str = "sha2-256.mgf1";

/// A use of the first version of a unit, with the names of its hashes.
pub fn used(name: &str, unit: &str, arguments: &[u8], hashes: &[&str]) -> UnitUse {
    let named = |name: &&str| Implementation::Named {
        function: key(name),
    };
    UnitUse {
        key: key(name),
        unit: UnitName {
            key: key(unit),
            version: 1_u8.into(),
        },
        arguments: positions(arguments),
        implementations: hashes.iter().map(named).collect(),
    }
}

/// The use of the transport at slots of one byte.
pub fn line() -> UnitUse {
    used("line", "transport", &[1], &[HASH])
}

/// The pin of a use at blocks of one coin. Its digests are zero where the units have not the unit,
/// or it does not take the use.
pub fn pin(units: &[&'static Unit], one: &UnitUse) -> Pin {
    let mut units = units.iter();
    let unit = units.find(|unit| unit.name.as_bytes() == one.unit.key.0.0);
    let declared = unit.and_then(|unit| (unit.declares)(&one.key, &one.arguments, &1_u8.into()));
    let zero = Digest([0; 32]);
    let digest = |declared: Declared| {
        let both = (declared.vocabulary, declared.fragment);
        Digest(Sha256::digest(encode_part(5, &both)).into())
    };
    Pin {
        declarations: declared.map_or(zero, digest),
        meaning: unit.and_then(|unit| unit.meaning).unwrap_or(zero),
    }
}

/// The deployment over a line, at blocks of one coin, with some uses beside its transport, each
/// with the pin that it has at some units.
pub fn beside(
    units: &[&'static Unit],
    transport: UnitUse,
    commitments: Vec<UnitUse>,
    uses: Vec<UnitUse>,
) -> ClosedDeployment {
    let all = [std::slice::from_ref(&transport), &commitments, &uses].concat();
    ClosedDeployment {
        pins: all.iter().map(|one| pin(units, one)).collect(),
        choices: DeploymentChoices {
            format: 0_u8.into(),
            carrier: Carrier::Line {
                purpose: Bytes(vec![2]),
                transport,
            },
            commitments,
            uses,
        },
        capacity: 1_u8.into(),
    }
}

/// The record of an instance over a line with no other unit.
pub fn instance(naturals: &[u8], verifier: Digest) -> InstanceRecord {
    InstanceRecord {
        language: 0_u8.into(),
        deployment: beside(&LIBRARY, line(), vec![], vec![]),
        naturals: positions(naturals),
        verifier,
    }
}

/// The items of a release, each once.
#[derive(Default)]
pub struct Items(Vec<Vec<u8>>);

impl Items {
    /// The digest of a value under the byte that says what it is. Its bytes become an item.
    pub fn add<T: Canonical>(&mut self, kind: u8, value: &T) -> Digest {
        self.bytes(encode_part(kind, value))
    }

    /// The digest of some bytes, which become an item.
    pub fn bytes(&mut self, bytes: Vec<u8>) -> Digest {
        let digest = Digest(Sha256::digest(&bytes).into());
        if !self.0.contains(&bytes) {
            self.0.push(bytes);
        }
        digest
    }

    /// The digest of code in hand, with the items of all that fills it.
    pub fn whole(&mut self, code: &Resolved) -> Digest {
        let node = Node {
            part: self.add(0, &code.code),
            naturals: code.naturals.clone(),
            families: code.families.clone(),
            interfaces: code.interfaces.clone(),
            slots: self.fillers(&code.slots, Self::whole),
            packages: self.fillers(&code.packages, Self::package),
        };
        self.add(2, &node)
    }

    fn package(&mut self, code: &ResolvedPackage) -> Digest {
        let node = Node {
            part: self.add(1, &code.code),
            naturals: code.naturals.clone(),
            families: code.families.clone(),
            interfaces: code.interfaces.clone(),
            slots: self.fillers(&code.slots, Self::whole),
            packages: self.fillers(&code.packages, Self::package),
        };
        self.add(3, &node)
    }

    fn fillers<T>(
        &mut self,
        fillers: &[(T, Vec<Size>)],
        one: fn(&mut Self, &T) -> Digest,
    ) -> Vec<(Digest, Vec<Size>)> {
        let filler = |(code, leading): &(T, Vec<Size>)| (one(self, code), leading.clone());
        fillers.iter().map(filler).collect()
    }

    /// The digest of a program whose slots are filled by programs with digests. It has no packages.
    pub fn program(&mut self, code: &Resolved, slots: Vec<(Digest, Vec<Size>)>) -> Digest {
        let node = Node {
            part: self.add(0, &code.code),
            naturals: code.naturals.clone(),
            families: code.families.clone(),
            interfaces: code.interfaces.clone(),
            slots,
            packages: vec![],
        };
        self.add(2, &node)
    }

    /// The digest of an instance, whose record becomes an item.
    pub fn instance(&mut self, record: &InstanceRecord) -> Digest {
        self.add(4, record)
    }

    /// The text of the items, as a release has it.
    pub fn text(&self) -> String {
        self.0.iter().map(|bytes| hex(bytes) + "\n").collect()
    }
}
