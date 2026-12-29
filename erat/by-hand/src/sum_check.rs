//! Sum-check, as `sum_check.quod` says it, and its scheme `Table`: of a table with some columns and
//! a row for each point of zeros and ones, that the products of its rows have a sum.
//!
//! A table is its rows one after the other. The first coordinate of a point is the lowest digit of
//! its place, so a pair of rows that follow each other has the two values of the first variable.

use crate::field::{Field, Limbs, Residue};
use crate::line::Line;
use crate::run::{Prover, Verifier, elements};

/// The purpose that the text gives the line.
const PURPOSE: &[u8] = &[6];

/// The bytes that a coin is read from.
pub const SLOT: usize = 64;

/// The products of the rows, summed over zero and one in all variables but the first: the
/// coefficients of a polynomial in the first one, the constant one first.
fn summed<F: Field>(table: &[F], columns: usize) -> Vec<F> {
    let mut sum = vec![F::of(0); columns + 1];
    let mut product = Vec::with_capacity(columns + 1);
    for pair in table.chunks(2 * columns) {
        let (low, high) = pair.split_at(columns);
        product.clear();
        product.push(F::of(1));
        for (low, high) in low.iter().zip(high) {
            // Times low + slope * X, from the highest coefficient down.
            let slope = high.minus(low);
            product.push(F::of(0));
            for at in (1..product.len()).rev() {
                product[at] = product[at].times(low).plus(&product[at - 1].times(&slope));
            }
            product[0] = product[0].times(low);
        }
        for (sum, coefficient) in sum.iter_mut().zip(&product) {
            *sum = sum.plus(coefficient);
        }
    }
    sum
}

/// The table with its first variable fixed at a value.
fn fixed<F: Field>(table: &[F], columns: usize, at: &F) -> Vec<F> {
    let row = |pair: &[F]| {
        let (low, high) = pair.split_at(columns);
        let both = low.iter().zip(high);
        let row = both.map(|(low, high)| low.plus(&at.times(&high.minus(low))));
        row.collect::<Vec<_>>()
    };
    table.chunks(2 * columns).flat_map(row).collect()
}

/// The value of a polynomial.
fn value<F: Field>(polynomial: &[F], at: &F) -> F {
    let down = polynomial.iter().rev();
    down.fold(F::of(0), |sum, coefficient| sum.times(at).plus(coefficient))
}

/// The sum of the values at zero and at one: the constant coefficient, and all of them.
fn ends<F: Field>(polynomial: &[F]) -> F {
    let all = polynomial.iter();
    all.fold(polynomial[0].clone(), |sum, one| sum.plus(one))
}

/// The product of some elements.
fn product<F: Field>(row: &[F]) -> F {
    row.iter().fold(F::of(1), |product, one| product.times(one))
}

/// The rounds of the prover: the point of the coins, and the row that is left there.
pub fn prove<F: Field>(run: &mut Prover, columns: usize, mut table: Vec<F>) -> (Vec<F>, Vec<F>) {
    let mut point = vec![];
    while table.len() > columns {
        run.say(&summed(&table, columns));
        let at = run.coin();
        table = fixed(&table, columns, &at);
        point.push(at);
    }
    (point, table)
}

/// The rounds of the verifier, one for each variable: the point of the coins, and the value that is
/// claimed for the product there. There is none where a message is no polynomial or has not the
/// sum that was claimed.
pub fn verify<F: Field>(
    run: &mut Verifier<'_>,
    columns: usize,
    variables: usize,
    sum: F,
) -> Option<(Vec<F>, F)> {
    let (mut point, mut claim) = (vec![], sum);
    for _ in 0..variables {
        let message = run.hear(columns + 1)?;
        if ends(&message) != claim {
            return None;
        }
        let at = run.coin();
        claim = value(&message, &at);
        point.push(at);
    }
    Some((point, claim))
}

/// The size of an instance of the scheme.
#[derive(Clone, Copy, Debug)]
pub struct Table {
    /// How many columns the table has, one at least.
    pub columns: usize,
    /// How many variables there are.
    pub variables: usize,
    /// Whether the elements are computed with in words.
    pub words: bool,
}

impl Table {
    /// The table and the sum that some bytes are, if they are both.
    fn claimed<F: Field>(self, claim: &[u8]) -> Option<(Vec<F>, F)> {
        let mut table = elements(claim)?;
        let sum = table.pop()?;
        (table.len() == self.columns << self.variables).then_some((table, sum))
    }

    fn line(self, instance: &[u8; 32], claim: &[u8]) -> Line {
        let naturals = [self.columns, self.variables];
        Line::new(PURPOSE, SLOT, instance, &naturals, claim)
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
        let (table, _) = self.claimed::<F>(claim)?;
        let mut run = Prover::new(self.line(instance, claim));
        prove(&mut run, self.columns, table);
        Some(run.proof())
    }

    fn verify_in<F: Field>(self, instance: &[u8; 32], claim: &[u8], proof: &[u8]) -> Option<bool> {
        let (mut table, sum) = self.claimed::<F>(claim)?;
        let mut run = Verifier::new(self.line(instance, claim), proof);
        let Some((point, last)) = verify(&mut run, self.columns, self.variables, sum) else {
            return Some(false);
        };
        for at in &point {
            table = fixed(&table, self.columns, at);
        }
        Some(product(&table) == last && run.is_at_the_end())
    }
}
