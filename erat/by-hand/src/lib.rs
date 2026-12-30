//! Protocols written by hand, one module for each, from their texts and from the page of [the bytes
//! of a proof](../../../docs/proof-bytes.md). They give the verdicts that `erat` gives and take
//! nothing from the crates that it is made of, so the time that they take is what a run costs with
//! no interpreter. They compute the values that the texts do, each once and some by a shorter
//! formula, but for two steps of `Circuit`: the text goes through all rows of a table for each
//! gate, and here one whose kind and places are zeros and ones is looked up at its row; and the
//! prover of the text computes the outputs from the layer below them, which it does not use.
//!
//! Three of them compute with the elements of a field in one of two ways: as `erat` does, which is
//! with naturals of any size, or in words of the processor. The proofs and the verdicts are the
//! same.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

mod circuit;
mod cube;
mod equal_logarithm;
mod field;
mod line;
mod product_tree;
mod repeated_round;
mod run;
mod sum_check;

pub use equal_logarithm::RANDOM;

use circuit::Circuit;
use field::{Limbs, Residue};
use product_tree::Tree;
use repeated_round::Rounds;
use run::Protocol;
use sum_check::Table;

/// The most columns or variables that a table or a tree is written by hand for. With so many
/// variables a claim is longer than any memory.
const MOST: usize = 48;

/// The greatest width and the most layers that a circuit is written by hand for. A layer of this
/// width has a table that is longer than any memory.
const MOST_WIDE: usize = 20;
const MOST_LAYERS: usize = 1 << 20;

/// A scheme that is written by hand, at its static naturals.
#[derive(Clone, Copy, Debug)]
pub struct Scheme {
    of: Of,
    /// Whether the elements of its field are computed with in words.
    words: bool,
}

/// The schemes, each with its static naturals.
#[derive(Clone, Copy, Debug)]
enum Of {
    /// The equality of two logarithms.
    EqualLogarithm,
    /// The repeated round, so many times and up to some natural.
    RepeatedRound(Rounds),
    /// Sum-check of a table that both sides have.
    Table(Table),
    /// The tree of products.
    Tree(Tree),
    /// A circuit of layers of gates.
    Circuit(Circuit),
}

impl Scheme {
    /// The scheme that the library has under a name, if it is written by hand and has as many
    /// static naturals.
    pub fn named(name: &str, naturals: &[usize]) -> Option<Self> {
        let of = match (name, naturals) {
            ("EqualLogarithm", []) => Of::EqualLogarithm,
            ("RepeatedRound", &[count, top]) => Of::RepeatedRound(Rounds { count, top }),
            ("Table", &[columns @ 1..=MOST, variables @ ..=MOST]) => {
                Of::Table(Table { columns, variables })
            }
            ("Tree", &[variables @ ..=MOST]) => Of::Tree(Tree { variables }),
            ("Circuit", &[width @ ..=MOST_WIDE, layers @ ..=MOST_LAYERS]) => {
                Of::Circuit(Circuit { width, layers })
            }
            _ => return None,
        };
        Some(Self { of, words: false })
    }

    /// The scheme with the elements of its field in words, if it has a field.
    pub fn in_words(self) -> Option<Self> {
        let has_field = !matches!(self.of, Of::EqualLogarithm | Of::RepeatedRound(_));
        has_field.then_some(Self {
            words: true,
            ..self
        })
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
        match self.of {
            Of::EqualLogarithm => equal_logarithm::prove(instance, claim, witness, random),
            Of::RepeatedRound(rounds) => rounds.prove(instance, claim, witness),
            Of::Table(table) => self.prove_over_field(table, instance, claim, witness),
            Of::Tree(tree) => self.prove_over_field(tree, instance, claim, witness),
            Of::Circuit(circuit) => self.prove_over_field(circuit, instance, claim, witness),
        }
    }

    /// Whether a proof of a claim is accepted at the instance with a digest. There is no verdict
    /// where the claim is no value.
    pub fn verify(self, instance: &[u8; 32], claim: &[u8], proof: &[u8]) -> Option<bool> {
        match self.of {
            Of::EqualLogarithm => equal_logarithm::verify(instance, claim, proof),
            Of::RepeatedRound(rounds) => rounds.verify(instance, claim, proof),
            Of::Table(table) => self.verify_over_field(table, instance, claim, proof),
            Of::Tree(tree) => self.verify_over_field(tree, instance, claim, proof),
            Of::Circuit(circuit) => self.verify_over_field(circuit, instance, claim, proof),
        }
    }

    fn prove_over_field(
        self,
        protocol: impl Protocol,
        instance: &[u8; 32],
        claim: &[u8],
        witness: &[u8],
    ) -> Option<Vec<u8>> {
        if self.words {
            run::prove::<Limbs>(protocol, instance, claim, witness)
        } else {
            run::prove::<Residue>(protocol, instance, claim, witness)
        }
    }

    fn verify_over_field(
        self,
        protocol: impl Protocol,
        instance: &[u8; 32],
        claim: &[u8],
        proof: &[u8],
    ) -> Option<bool> {
        if self.words {
            run::verify::<Limbs>(protocol, instance, claim, proof)
        } else {
            run::verify::<Residue>(protocol, instance, claim, proof)
        }
    }
}
