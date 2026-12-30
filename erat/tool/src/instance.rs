//! An instance of a scheme, found from its digest. The digest fixes the record: the number of the
//! language, the deployment, the naturals and the verifier. The number of the language stands for
//! the meaning of code, for the rule by which an operation becomes the input of a hash (`rule`) and
//! for the function that the name of a hash stands for (`hash`), and the number of the formats for
//! the format of values. That each of them is here what it is in Lean is not proved: the cases
//! compare them.

use crate::deployment::{Deployment, World};
use crate::refusal::Refusal;
use crate::release::{Release, sha256};
use crate::sample::{ProverWorld, Random};
use erat_code::{
    Bytes, Canonical, Digest, InstanceRecord, ItemKind, Resolved, encode_item, natural_prefix,
};
use erat_run::{End, Ground, LIBRARY, Limit, Run};
use num_bigint::BigUint;

/// The number of the language that is run here: which meaning code has, and what a hash answers.
const LANGUAGE: u8 = 0;

/// An instance of a scheme that is served here, with its programs in hand and the limit that they
/// are run with.
#[derive(Debug)]
pub struct Instance {
    digest: Digest,
    record: InstanceRecord,
    deployment: Deployment,
    verifier: Resolved,
    claim: Ground,
    limit: Limit,
}

/// The format of a string of bytes: its length, then the bytes.
fn string(bytes: &[u8]) -> Vec<u8> {
    let mut out = vec![];
    Bytes(bytes.to_vec()).write(&mut out);
    out
}

/// What a program with a digest takes beside the tag, at naturals and within a limit, and the type
/// of what it gives. It is refused where the first of three arguments is no string of bytes, and
/// where it may ask what nothing answers.
fn shape(
    deployment: &Deployment,
    (digest, code): (&Digest, &Resolved),
    naturals: &[BigUint],
    limit: Limit,
) -> Result<([Ground; 2], Ground), Refusal> {
    let program = deployment.program(code)?;
    deployment.answers(code)?;
    let (parameters, result) = program.signature(naturals, limit)?;
    match <[Ground; 3]>::try_from(parameters) {
        Ok([Ground::Bytes, claim, beside]) => Ok(([claim, beside], result)),
        _ => Err(Refusal::Shape(*digest)),
    }
}

impl Instance {
    /// The instance with a digest, from what a release holds, whose programs are run with a limit.
    /// It is refused where the release does not hold all of it, where its language or its
    /// deployment is not known here ([`Deployment::closed`]), where its verifier does not take a
    /// tag, a claim and a proof or may ask what nothing answers ([`Deployment::answers`]), and
    /// where one of these is above the limit: a natural of its own, an argument of a unit that it
    /// is deployed with, or a size in the type of a parameter or of the result of its verifier, but
    /// for the type of an item of a sequence, which is read with the item ([`Ground`]).
    pub fn open(release: &Release, digest: Digest, limit: Limit) -> Result<Self, Refusal> {
        let record = release.instance(&digest)?;
        if record.language != LANGUAGE.into() {
            return Err(Refusal::Language(record.language));
        }
        let deployment = Deployment::closed(&LIBRARY, release, &record.deployment)?;
        let verifier = release.program(&record.verifier)?;
        let named = (&record.verifier, &verifier);
        let ([claim, proof], result) = shape(&deployment, named, &record.naturals, limit)?;
        match (proof, result) {
            (Ground::Bytes, Ground::Tuple(none)) if none.is_empty() => Ok(Self {
                digest,
                record,
                deployment,
                verifier,
                claim,
                limit,
            }),
            _ => Err(Refusal::Shape(record.verifier)),
        }
    }

    /// The prover with a digest, from what a release holds. It is refused where it does not take a
    /// tag, a claim of the instance and a witness, where it does not give bytes, and where it may
    /// ask what nothing answers.
    pub fn prover(&self, release: &Release, digest: &Digest) -> Result<Resolved, Refusal> {
        let prover = release.program(digest)?;
        let (named, naturals) = ((digest, &prover), &self.record.naturals);
        let ([claim, _], result) = shape(&self.deployment, named, naturals, self.limit)?;
        if matches!(result, Ground::Bytes) && claim.same(&self.claim)? {
            Ok(prover)
        } else {
            Err(Refusal::Shape(*digest))
        }
    }

    /// The type of a claim.
    pub fn claim(&self) -> &Ground {
        &self.claim
    }

    /// The digest that names the instance.
    pub fn digest(&self) -> Digest {
        self.digest
    }

    /// The record of the instance.
    pub fn record(&self) -> &InstanceRecord {
        &self.record
    }

    /// The tag of a run of the instance: the SHA-256 of the version, the byte that says that a run
    /// follows, and the digest of the instance. It stands in what is hashed for each coin, so it
    /// binds a proof to the instance where the verdict rests on a coin. An instance has no setup,
    /// whose output would follow.
    pub fn tag(&self) -> Digest {
        sha256(&encode_item(ItemKind::Run, &self.digest))
    }

    /// Run a program of the instance at the tag, a claim and what the program takes beside it.
    fn run(
        &self,
        code: &Resolved,
        world: &mut dyn erat_run::World,
        [claim, beside]: [&[u8]; 2],
    ) -> Run<Vec<u8>> {
        let program = self.deployment.program(code)?;
        let arguments = [&string(&self.tag().0), claim, beside];
        program.run(world, &self.record.naturals, &arguments, self.limit)
    }

    /// Whether the verifier accepts a proof of a claim, which is the format of a value of its type.
    /// The verifier has no random bytes.
    pub fn verify(&self, claim: &[u8], proof: &[u8]) -> Run<()> {
        let mut world = World::new(&self.deployment);
        let result = self.run(&self.verifier, &mut world, [claim, &string(proof)]);
        result.map(|_| ())
    }

    /// The proof that a prover gives of a claim with a witness, each the format of a value of its
    /// type. Its samples are drawn from a source of random bytes.
    pub fn prove(
        &self,
        prover: &Resolved,
        random: &mut dyn Random,
        [claim, witness]: [&[u8]; 2],
    ) -> Run<Vec<u8>> {
        let mut world = ProverWorld::new(&self.deployment, random);
        let result = self.run(prover, &mut world, [claim, witness])?;
        let proof = natural_prefix(&result).map(|(_, proof)| proof.to_vec());
        proof.ok_or(End::Fault("a proof that is no string of bytes"))
    }
}
