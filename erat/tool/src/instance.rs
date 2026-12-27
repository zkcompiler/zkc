//! An instance of a scheme, found from its digest. The digest fixes the record: the number of the
//! language, the deployment, the naturals and the verifier. The number of the language stands for
//! the meaning of code, for the rule by which an operation becomes the input of a hash (`rule`) and
//! for the function that the name of a hash stands for (`hash`), and the number of the formats for
//! the format of values. That each of them is here what it is in Lean is not proved: the cases
//! compare them.

use crate::deployment::{Deployment, World};
use crate::digest::{RUN, digest_of, hashed};
use crate::refusal::Refusal;
use crate::release::Release;
use crate::sample::{ProverWorld, Random};
use erat_code::{Bytes, Canonical, Digest, InstanceRecord, Resolved, natural_prefix};
use erat_run::{End, Ground, LIBRARY, Limit, Run};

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
    limit: Limit,
}

/// The format of a string of bytes: its length, then the bytes.
fn string(bytes: &[u8]) -> Vec<u8> {
    let mut out = vec![];
    Bytes(bytes.to_vec()).write(&mut out);
    out
}

impl Instance {
    /// The instance with a digest, from what a release holds, whose programs are run with a limit.
    /// It is refused where the release does not hold all of it, where its language or its
    /// deployment is not known here ([`Deployment::closed`]), where its verifier does not take a
    /// tag, a claim and a proof or may ask what nothing answers ([`Deployment::answers`]), and
    /// where one of these is above the limit: a natural of its own, an argument of a unit that it
    /// is deployed with, or a size in the type of a parameter or of the result of its verifier. A
    /// size in the type of an item of a sequence is computed where the item is read ([`Ground`]).
    pub fn open(release: &Release, digest: Digest, limit: Limit) -> Result<Self, Refusal> {
        let record = release.instance(&digest)?;
        if record.language != LANGUAGE.into() {
            return Err(Refusal::Language(record.language));
        }
        let opened = Self {
            digest,
            deployment: Deployment::closed(&LIBRARY, release, &record.deployment)?,
            verifier: release.program(&record.verifier)?,
            record,
            limit,
        };
        let ([.., proof], result) = opened.shape(&opened.verifier)?;
        match (proof, result) {
            (Ground::Bytes, Ground::Tuple(none)) if none.is_empty() => Ok(opened),
            _ => Err(Refusal::Shape(opened.record.verifier)),
        }
    }

    /// What a program of the instance takes beside the tag, and the type of what it gives. It is
    /// refused where the first of three arguments is no string of bytes, and where it may ask what
    /// nothing answers.
    fn shape(&self, code: &Resolved) -> Result<([Ground; 2], Ground), Refusal> {
        let program = self.deployment.program(code)?;
        self.deployment.answers(code)?;
        let (parameters, result) = program.signature(&self.record.naturals, self.limit)?;
        match <[Ground; 3]>::try_from(parameters) {
            Ok([Ground::Bytes, claim, beside]) => Ok(([claim, beside], result)),
            _ => Err(Refusal::Shape(digest_of(code))),
        }
    }

    /// The prover with a digest, from what a release holds. It is refused where it does not take a
    /// tag, a claim of the instance and a witness, where it does not give bytes, and where it may
    /// ask what nothing answers.
    pub fn prover(&self, release: &Release, digest: &Digest) -> Result<Resolved, Refusal> {
        let prover = release.program(digest)?;
        let ([claim, _], result) = self.shape(&prover)?;
        if matches!(result, Ground::Bytes) && claim.same(&self.claim()?)? {
            Ok(prover)
        } else {
            Err(Refusal::Shape(*digest))
        }
    }

    /// The type of a claim.
    pub fn claim(&self) -> Result<Ground, Refusal> {
        self.shape(&self.verifier).map(|([claim, _], _)| claim)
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
        hashed(RUN, &self.digest)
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
        let mut world = World(&self.deployment);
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
        let deployment = &self.deployment;
        let mut world = ProverWorld { deployment, random };
        let result = self.run(prover, &mut world, [claim, witness])?;
        let proof = natural_prefix(&result).map(|(_, proof)| proof.to_vec());
        proof.ok_or(End::Fault("a proof that is no string of bytes"))
    }
}
