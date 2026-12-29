//! Protocols written by hand, one module for each, from their texts and from the page of [the bytes
//! of a proof](../../../docs/proof-bytes.md). They give the verdicts that `erat` gives and take
//! nothing from the crates that it is made of, so the time that they take is what a run of the same
//! steps costs with no interpreter. Two of them compute with the elements of a field in one of two
//! ways: as `erat` does, which is with naturals of any size, or in words of the processor. The
//! proofs and the verdicts are the same.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

mod equal_logarithm;
mod field;
mod line;
mod product_tree;
mod repeated_round;
mod run;
mod sum_check;

pub use equal_logarithm::RANDOM;
pub use product_tree::Tree;
pub use repeated_round::Rounds;
pub use sum_check::Table;

/// The most columns or variables that a table or a tree is written by hand for. With so many
/// variables a claim is longer than any memory.
const MOST: usize = 48;

/// A scheme that is written by hand, at its static naturals.
#[derive(Clone, Copy, Debug)]
pub enum Scheme {
    /// The equality of two logarithms.
    EqualLogarithm,
    /// The repeated round, so many times and up to some natural.
    RepeatedRound(Rounds),
    /// Sum-check of a table that both sides have.
    Table(Table),
    /// The tree of products.
    Tree(Tree),
}

impl Scheme {
    /// The scheme that the library has under a name, if it is written by hand and has as many
    /// static naturals.
    pub fn named(name: &str, naturals: &[usize]) -> Option<Self> {
        match (name, naturals) {
            ("EqualLogarithm", []) => Some(Self::EqualLogarithm),
            ("RepeatedRound", &[count, top]) => Some(Self::RepeatedRound(Rounds { count, top })),
            ("Table", &[columns @ 1..=MOST, variables @ ..=MOST]) => Some(Self::Table(Table {
                columns,
                variables,
                words: false,
            })),
            ("Tree", &[variables @ ..=MOST]) => Some(Self::Tree(Tree {
                variables,
                words: false,
            })),
            _ => None,
        }
    }

    /// The scheme with the elements of its field in words, if it has a field.
    pub fn in_words(self) -> Option<Self> {
        match self {
            Self::Table(table) => Some(Self::Table(Table {
                words: true,
                ..table
            })),
            Self::Tree(tree) => Some(Self::Tree(Tree {
                words: true,
                ..tree
            })),
            Self::EqualLogarithm | Self::RepeatedRound(_) => None,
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
            Self::Table(table) => table.prove(instance, claim, witness),
            Self::Tree(tree) => tree.prove(instance, claim, witness),
        }
    }

    /// Whether a proof of a claim is accepted at the instance with a digest. There is no verdict
    /// where the claim is no value.
    pub fn verify(self, instance: &[u8; 32], claim: &[u8], proof: &[u8]) -> Option<bool> {
        match self {
            Self::EqualLogarithm => equal_logarithm::verify(instance, claim, proof),
            Self::RepeatedRound(rounds) => rounds.verify(instance, claim, proof),
            Self::Table(table) => table.verify(instance, claim, proof),
            Self::Tree(tree) => tree.verify(instance, claim, proof),
        }
    }
}
