//! The records behind a published digest: a deployment and an instance, `Quod.Datum.Deployment` and
//! `Quod.Datum.Instance` in Lean with the bytes of `Quod.Codec`, a table for each type.

use crate::bytes::Bytes;
use crate::code::{Key, KindDecl};
use crate::node::Digest;
use crate::table::canonical;
use alloc::vec::Vec;
#[cfg(feature = "words")]
use alloc::{format, string::String};
use num_bigint::BigUint;

canonical! {
    /// The name of a version of a unit.
    struct UnitName {
        /// The name of the unit.
        key: Key,
        /// The number of the version.
        version: BigUint,
    }
}

canonical! {
    /// What answers something that a unit leaves open.
    enum Implementation: "implementation" {
        /// The implementation that is known by a name.
        0 Named { function: Key },
    }
}

canonical! {
    /// A use of a unit in a deployment.
    struct UnitUse {
        /// The key of the use, which no other use of the deployment has.
        key: Key,
        /// The unit.
        unit: UnitName,
        /// The arguments that the unit is used at.
        arguments: Vec<BigUint>,
        /// What answers each thing that the unit leaves open, in the unit's order.
        implementations: Vec<Implementation>,
    }
}

canonical! {
    /// A commitment in a deployment, with the kind of messages that it serves.
    struct CommitmentUse {
        /// The kind. Its key is the key of the use.
        kind: KindDecl,
        /// The unit.
        unit: UnitName,
        /// The arguments that the unit is used at.
        arguments: Vec<BigUint>,
        /// What answers each thing that the unit leaves open, in the unit's order.
        implementations: Vec<Implementation>,
    }
}

impl CommitmentUse {
    /// The use of the unit of the commitment, under the key of the kind.
    pub fn unit_use(&self) -> UnitUse {
        UnitUse {
            key: self.kind.key.clone(),
            unit: self.unit.clone(),
            arguments: self.arguments.clone(),
            implementations: self.implementations.clone(),
        }
    }
}

canonical! {
    /// How a proof is carried and where the coins of the verifier come from.
    enum Carrier: "carrier of a proof" {
        /// The proof is the transcript, given whole.
        0 Transcript,
        /// The verifier hears the prover as it speaks.
        1 Channel,
        /// The line, at a purpose: a proof is chunks, and the use of a transport draws the coins.
        2 Line { purpose: Bytes, transport: UnitUse },
    }
}

canonical! {
    /// What an author chooses of a deployment.
    struct DeploymentChoices {
        /// The number of the format of every value that is written as bytes.
        format: BigUint,
        /// How a proof is carried.
        carrier: Carrier,
        /// The commitments, each with the kind that it serves, in increasing order of the keys of
        /// the kinds.
        commitments: Vec<CommitmentUse>,
        /// The uses of the units of the protocol itself, in increasing order of their keys.
        uses: Vec<UnitUse>,
    }
}

canonical! {
    /// What fixes the content of a unit's version at a use.
    struct Pin {
        /// The digest of what the unit declares at the use.
        declarations: Digest,
        /// The digest of the meaning of the unit in Lean.
        meaning: Digest,
    }
}

canonical! {
    /// A closed deployment.
    struct ClosedDeployment {
        /// What the author chose.
        choices: DeploymentChoices,
        /// The capacity of a block of coins.
        capacity: BigUint,
        /// A pin for each use: the transport's, then the commitments', then the protocol's.
        pins: Vec<Pin>,
    }
}

canonical! {
    /// An instance of a scheme with its verifier by digest: all that a verdict depends on.
    struct InstanceRecord {
        /// The number of the language that the code is read in.
        language: BigUint,
        /// The deployment.
        deployment: ClosedDeployment,
        /// The naturals that the programs are run at.
        naturals: Vec<BigUint>,
        /// The digest of the verifier.
        verifier: Digest,
    }
}
