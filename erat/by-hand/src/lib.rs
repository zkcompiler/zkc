//! Protocols written by hand, one module for each, from their texts and from the page of [the bytes
//! of a proof](../../../docs/proof-bytes.md). They give the verdicts that `erat` gives and take
//! nothing from the crates that it is made of, so the time that they take is what a run of the same
//! steps costs with no interpreter.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

mod equal_logarithm;
mod line;
mod repeated_round;

pub use equal_logarithm::RANDOM;
pub use repeated_round::Rounds;

/// A scheme that is written by hand, at its static naturals.
#[derive(Clone, Copy, Debug)]
pub enum Scheme {
    /// The equality of two logarithms.
    EqualLogarithm,
    /// The repeated round, so many times and up to some natural.
    RepeatedRound(Rounds),
}

impl Scheme {
    /// The scheme that the library has under a name, if it is written by hand and has as many
    /// static naturals.
    pub fn named(name: &str, naturals: &[usize]) -> Option<Self> {
        match (name, naturals) {
            ("EqualLogarithm", []) => Some(Self::EqualLogarithm),
            ("RepeatedRound", &[count, top]) => Some(Self::RepeatedRound(Rounds { count, top })),
            _ => None,
        }
    }

    /// A proof of a claim at the instance with a digest. What the prover samples is read from the
    /// random bytes. There is no proof where the claim or the witness is no value.
    pub fn prove(
        self,
        instance: &[u8; 32],
        claim: &[u8],
        witness: &[u8],
        random: &[u8; RANDOM],
    ) -> Option<Vec<u8>> {
        match self {
            Self::EqualLogarithm => equal_logarithm::prove(instance, claim, witness, random),
            Self::RepeatedRound(rounds) => rounds.prove(instance, claim, witness),
        }
    }

    /// Whether a proof of a claim is accepted at the instance with a digest. There is no verdict
    /// where the claim is no value.
    pub fn verify(self, instance: &[u8; 32], claim: &[u8], proof: &[u8]) -> Option<bool> {
        match self {
            Self::EqualLogarithm => equal_logarithm::verify(instance, claim, proof),
            Self::RepeatedRound(rounds) => rounds.verify(instance, claim, proof),
        }
    }
}
