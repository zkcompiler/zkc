//! Sum-check, as `sum_check.quod` says it, and its scheme `Table`: of a table with some columns and
//! a row for each point of zeros and ones, that the products of its rows have a sum.
//!
//! A table is its rows one after the other. The first coordinate of a point is the lowest digit of
//! its place, so a pair of rows that follow each other has the two values of the first variable.

use crate::cube::between;
use crate::field::Field;
use crate::line::Line;
use crate::run::{Protocol, Prover, Verifier};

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
        both.map(|(low, high)| between(low, high, at))
            .collect::<Vec<_>>()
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
}

impl Protocol for Table {
    /// The table and its sum.
    type Claim<F: Field> = (Vec<F>, F);

    fn claim<F: Field>(self, mut table: Vec<F>) -> Option<(Vec<F>, F)> {
        let sum = table.pop()?;
        (table.len() == self.columns << self.variables).then_some((table, sum))
    }

    fn line(self, instance: &[u8; 32], claim: &[u8]) -> Line {
        let naturals = [self.columns, self.variables];
        Line::new(PURPOSE, SLOT, instance, &naturals, claim)
    }

    fn prove<F: Field>(self, (table, _): (Vec<F>, F), run: &mut Prover) {
        prove(run, self.columns, table);
    }

    fn verify<F: Field>(
        self,
        (mut table, sum): (Vec<F>, F),
        run: &mut Verifier<'_>,
    ) -> Option<bool> {
        let (point, last) = verify(run, self.columns, self.variables, sum)?;
        for at in &point {
            table = fixed(&table, self.columns, at);
        }
        Some(product(&table) == last)
    }
}
