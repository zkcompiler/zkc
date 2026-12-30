//! The scheme `Tree` of `sum_check.quod`: that 2^n inputs have a product. They are multiplied two
//! by two, those at one place in the two halves, until one value is left. So layer i has 2^i
//! values, the inputs are the last layer, and a claim on a layer comes down by sum-check to one on
//! the next.

use crate::cube::{between, evaluate, weight, weights};
use crate::field::Field;
use crate::line::Line;
use crate::run::{Protocol, Prover, Verifier};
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
}

/// The layer above some values.
fn above<F: Field>(values: &[F]) -> Vec<F> {
    let (low, high) = values.split_at(values.len() / 2);
    low.iter()
        .zip(high)
        .map(|(low, high)| low.times(high))
        .collect()
}

impl Protocol for Tree {
    /// The inputs and the output.
    type Claim<F: Field> = (Vec<F>, F);

    fn claim<F: Field>(self, mut inputs: Vec<F>) -> Option<(Vec<F>, F)> {
        let output = inputs.pop()?;
        (inputs.len() == 1 << self.variables).then_some((inputs, output))
    }

    fn line(self, instance: &[u8; 32], claim: &[u8]) -> Line {
        Line::new(PURPOSE, SLOT, instance, &[self.variables], claim)
    }

    fn prove<F: Field>(self, (inputs, _): (Vec<F>, F), run: &mut Prover) {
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
            let (mut point, left) = sum_check::prove(run, COLUMNS, rows.flat_map(row).collect());
            run.say(&left[1..2]);
            run.say(&left[2..]);
            point.push(run.coin());
            place = point;
        }
    }

    fn verify<F: Field>(self, claim: (Vec<F>, F), run: &mut Verifier<'_>) -> Option<bool> {
        let (inputs, mut value) = claim;
        let mut place = vec![];
        for i in 0..self.variables {
            let (mut point, last) = sum_check::verify(run, COLUMNS, i, value)?;
            let (low, high) = (run.hear(1)?.pop()?, run.hear(1)?.pop()?);
            if weight(&place, &point).times(&low).times(&high) != last {
                return Some(false);
            }
            let at = run.coin();
            value = between(&low, &high, &at);
            point.push(at);
            place = point;
        }
        Some(evaluate(&inputs, &place) == value)
    }
}
