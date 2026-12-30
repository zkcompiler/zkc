//! Releases made here, for what the one that Lean writes does not hold: instances of programs of a
//! few statements over a line, and records of deployments that are wrong in one place.

use crate::build::{first_version, positions};
use crate::runs::key;
use crate::{file, hex, records, unhex};
use erat_code::{
    Bytes, Canonical, Carrier, ClosedDeployment, CommitmentUse, DeploymentChoices, Digest,
    Implementation, InstanceRecord, ItemKind, KindDecl, Node, Pin, Resolved, ResolvedPackage, Size,
    UnitUse, decode, decode_item, encode_item,
};
use erat_run::Declared;
use sha2::{Digest as _, Sha256};
use std::sync::LazyLock;

/// The name of a hash that is known.
pub const HASH: &str = "sha2-256.mgf1";

/// A use of the first version of a unit, with the names of its hashes.
pub fn used(name: &str, unit: &str, arguments: &[u8], hashes: &[&str]) -> UnitUse {
    let named = |name: &&str| Implementation::Named {
        function: key(name),
    };
    UnitUse {
        key: key(name),
        unit: first_version(unit),
        arguments: positions(arguments),
        implementations: hashes.iter().map(named).collect(),
    }
}

/// A use of a unit in a deployment that is made here, which may be the commitment to a kind.
#[derive(Clone)]
pub struct Placed<R = UnitUse> {
    /// The use.
    pub record: R,
    /// What the unit declares there.
    pub declared: Declared,
    /// The digest of the meaning of the unit.
    pub meaning: Digest,
}

impl Placed {
    /// The use as the commitment to a kind, under the key of the kind.
    pub fn serving(self, kind: KindDecl) -> Placed<CommitmentUse> {
        let record = CommitmentUse {
            kind,
            unit: self.record.unit,
            arguments: self.record.arguments,
            implementations: self.record.implementations,
        };
        Placed {
            record,
            declared: self.declared,
            meaning: self.meaning,
        }
    }
}

/// The use of the transport at slots of one byte and blocks of one coin: that of the first record
/// of `deployments.txt`, with what its pin has the digest of.
pub fn line() -> Placed {
    static LINE: LazyLock<Placed> = LazyLock::new(|| {
        let whole = records().swap_remove(0);
        let whole: ClosedDeployment = decode(&whole.bytes).expect("a deployment");
        let (Carrier::Line { transport, .. }, [pin]) = (whole.choices.carrier, &whole.pins[..])
        else {
            panic!("the first deployment has more than a line");
        };
        let items = file("declarations.txt");
        let mut items = items.lines().map(unhex);
        let item = items.find(|item| Sha256::digest(item)[..] == pin.declarations.0);
        let item = item.expect("what the line declares");
        let (vocabulary, fragment) =
            decode_item(ItemKind::Declarations, &item).expect("what a unit declares");
        Placed {
            record: transport,
            declared: Declared {
                vocabulary,
                fragment,
            },
            meaning: pin.meaning,
        }
    });
    LINE.clone()
}

/// The record of an instance over a line with no other unit.
pub fn instance(naturals: &[u8], verifier: Digest) -> InstanceRecord {
    InstanceRecord {
        language: 0_u8.into(),
        deployment: Items::default().deployment(line(), vec![], vec![]),
        naturals: positions(naturals),
        verifier,
    }
}

/// The items of a release, each once.
#[derive(Default)]
pub struct Items(Vec<Vec<u8>>);

/// What fills slots, each by its digest, with its leading naturals.
type Fillers = Vec<(Digest, Vec<Size>)>;

impl Items {
    /// The digest of a value of a kind. Its bytes become an item.
    pub fn add<T: Canonical>(&mut self, kind: ItemKind, value: &T) -> Digest {
        self.bytes(encode_item(kind, value))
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
        let slots = self.fillers(&code.slots, Self::whole);
        let packages = self.fillers(&code.packages, Self::package);
        self.definition(code, slots, packages)
    }

    /// The digest of a program whose slots are filled by programs with digests. It has no packages.
    pub fn program(&mut self, code: &Resolved, slots: Fillers) -> Digest {
        self.definition(code, slots, vec![])
    }

    fn definition(&mut self, code: &Resolved, slots: Fillers, packages: Fillers) -> Digest {
        let node = Node {
            part: self.add(ItemKind::Definition, &code.code),
            naturals: code.naturals.clone(),
            families: code.families.clone(),
            interfaces: code.interfaces.clone(),
            slots,
            packages,
        };
        self.add(ItemKind::DefinitionNode, &node)
    }

    fn package(&mut self, code: &ResolvedPackage) -> Digest {
        let node = Node {
            part: self.add(ItemKind::Package, &code.code),
            naturals: code.naturals.clone(),
            families: code.families.clone(),
            interfaces: code.interfaces.clone(),
            slots: self.fillers(&code.slots, Self::whole),
            packages: self.fillers(&code.packages, Self::package),
        };
        self.add(ItemKind::PackageNode, &node)
    }

    fn fillers<T>(
        &mut self,
        fillers: &[(T, Vec<Size>)],
        one: fn(&mut Self, &T) -> Digest,
    ) -> Fillers {
        let filler = |(code, leading): &(T, Vec<Size>)| (one(self, code), leading.clone());
        fillers.iter().map(filler).collect()
    }

    /// The digest of an instance over a line with no other unit. Its record becomes an item, and so
    /// does what the line declares.
    pub fn instance(&mut self, record: &InstanceRecord) -> Digest {
        let digest = self.add(ItemKind::Instance, record);
        self.deployment(line(), vec![], vec![]);
        digest
    }

    /// The record of a use, with a pin more. What its unit declares becomes an item, which the pin
    /// names.
    fn pinned<R>(&mut self, one: Placed<R>, pins: &mut Vec<Pin>) -> R {
        let declared = (one.declared.vocabulary, one.declared.fragment);
        pins.push(Pin {
            declarations: self.add(ItemKind::Declarations, &declared),
            meaning: one.meaning,
        });
        one.record
    }

    /// The record of a deployment over a line, at blocks of one coin.
    pub fn deployment(
        &mut self,
        transport: Placed,
        commitments: Vec<Placed<CommitmentUse>>,
        uses: Vec<Placed>,
    ) -> ClosedDeployment {
        let mut pins = vec![];
        let transport = self.pinned(transport, &mut pins);
        let commitment = |one| self.pinned(one, &mut pins);
        let commitments = commitments.into_iter().map(commitment).collect();
        let uses = uses.into_iter().map(|one| self.pinned(one, &mut pins));
        let uses = uses.collect();
        ClosedDeployment {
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
            pins,
        }
    }

    /// The text of the items, as a release has it.
    pub fn text(&self) -> String {
        self.0.iter().map(|bytes| hex(bytes) + "\n").collect()
    }
}
