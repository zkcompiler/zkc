//! The scheme `Tree` of `sum_check.quod`: that 2^n inputs have a product. They are multiplied two
//! by two, those at one place in the two halves, until one value is left. So layer i has 2^i
//! values, the inputs are the last layer, and a claim on a layer comes down by sum-check to one on
//! the next.

use crate::field::{Field, Limbs, Residue};
use crate::line::Line;
use crate::run::{Prover, Verifier, elements};
use crate::sum_check::{self, SLOT};

/// The purpose that the text gives the line.
const PURPOSE: &[u8] = &[7];

/// The columns of the table of a layer: the weights of its points, and the two halves of the next
/// layer.
const COLUMNS: usize = 3;

/// The size of an instance.
#[derive(Clone, Copy, Debug)]
pub struct Tree {
    /// How many layers there are above the inputs. These are as many as two to it.
    pub variables: usize,
    /// Whether the elements are computed with in words.
    pub words: bool,
}

/// The layer above some values.
fn above<F: Field>(values: &[F]) -> Vec<F> {
    let (low, high) = values.split_at(values.len() / 2);
    low.iter()
        .zip(high)
        .map(|(low, high)| low.times(high))
        .collect()
}

/// For each point of zeros and ones the polynomial that is one there and zero at the others, at a
/// place.
fn weights<F: Field>(place: &[F]) -> Vec<F> {
    let mut found = vec![F::of(1)];
    for x in place {
        let low = F::of(1).minus(x);
        let scaled = |by: &F| found.iter().map(|one| one.times(by)).collect::<Vec<_>>();
        found = [scaled(&low), scaled(x)].concat();
    }
    found
}

/// The value of the column of these weights at another point.
fn weight<F: Field>(place: &[F], point: &[F]) -> F {
    let one = F::of(1);
    place.iter().zip(point).fold(F::of(1), |product, (x, y)| {
        let apart = one.minus(x).times(&one.minus(y));
        product.times(&x.times(y).plus(&apart))
    })
}

/// The value of a column at a point.
fn evaluate<F: Field>(column: &[F], point: &[F]) -> F {
    let weighted = weights(point);
    let both = weighted.iter().zip(column);
    both.fold(F::of(0), |sum, (weight, value)| {
        sum.plus(&weight.times(value))
    })
}

/// The value at a coin of the line through two values, which are those at zero and at one.
fn joined<F: Field>(low: &F, high: &F, at: &F) -> F {
    low.plus(&at.times(&high.minus(low)))
}

impl Tree {
    /// The inputs and the output that some bytes are, if they are both.
    fn claimed<F: Field>(self, claim: &[u8]) -> Option<(Vec<F>, F)> {
        let mut inputs = elements(claim)?;
        let output = inputs.pop()?;
        (inputs.len() == 1 << self.variables).then_some((inputs, output))
    }

    fn line(self, instance: &[u8; 32], claim: &[u8]) -> Line {
        Line::new(PURPOSE, SLOT, instance, &[self.variables], claim)
    }

    /// A proof of a claim, which is accepted where the claim is true. The witness has no bytes.
    /// There is no proof where the claim or the witness is no value.
    pub fn prove(self, instance: &[u8; 32], claim: &[u8], witness: &[u8]) -> Option<Vec<u8>> {
        match witness {
            [] if self.words => self.prove_in::<Limbs>(instance, claim),
            [] => self.prove_in::<Residue>(instance, claim),
            _ => None,
        }
    }

    /// Whether a proof of a claim is accepted. There is no verdict where the claim is no value.
    pub fn verify(self, instance: &[u8; 32], claim: &[u8], proof: &[u8]) -> Option<bool> {
        if self.words {
            self.verify_in::<Limbs>(instance, claim, proof)
        } else {
            self.verify_in::<Residue>(instance, claim, proof)
        }
    }

    fn prove_in<F: Field>(self, instance: &[u8; 32], claim: &[u8]) -> Option<Vec<u8>> {
        let (inputs, _) = self.claimed::<F>(claim)?;
        let mut run = Prover::new(self.line(instance, claim));
        // The layers from the inputs up, all but the output.
        let mut layers = vec![inputs];
        for _ in 1..self.variables {
            layers.push(above(&layers[layers.len() - 1]));
        }
        let mut place = vec![];
        for (i, next) in layers.iter().rev().take(self.variables).enumerate() {
            let (low, high) = next.split_at(1 << i);
            let rows = weights(&place).into_iter().zip(low.iter().zip(high));
            let row = |(weight, (low, high)): (F, (&F, &F))| [weight, low.clone(), high.clone()];
            let (mut point, left) =
                sum_check::prove(&mut run, COLUMNS, rows.flat_map(row).collect());
            run.say(&left[1..2]);
            run.say(&left[2..]);
            point.push(run.coin());
            place = point;
        }
        Some(run.proof())
    }

    fn verify_in<F: Field>(self, instance: &[u8; 32], claim: &[u8], proof: &[u8]) -> Option<bool> {
        let (inputs, output) = self.claimed::<F>(claim)?;
        let mut run = Verifier::new(self.line(instance, claim), proof);
        let accepted = || {
            let (mut place, mut value) = (vec![], output);
            for i in 0..self.variables {
                let (mut point, last) = sum_check::verify(&mut run, COLUMNS, i, value)?;
                let (low, high) = (run.hear(1)?.pop()?, run.hear(1)?.pop()?);
                if weight(&place, &point).times(&low).times(&high) != last {
                    return None;
                }
                let at = run.coin();
                value = joined(&low, &high, &at);
                point.push(at);
                place = point;
            }
            Some(evaluate(&inputs, &place) == value && run.is_at_the_end())
        };
        Some(accepted().unwrap_or(false))
    }
}
