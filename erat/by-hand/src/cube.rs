//! Columns with a value for each point of zeros and ones. The first coordinate of a point is the
//! lowest digit of its place in the column.

use crate::field::Field;

/// The value at some place of the line through two values, which are those at zero and at one.
pub fn between<F: Field>(low: &F, high: &F, at: &F) -> F {
    low.plus(&at.times(&high.minus(low)))
}

/// The sum of some values, each with its weight.
pub fn weighed<F: Field>(weights: &[F], values: &[F]) -> F {
    let both = weights.iter().zip(values);
    both.fold(F::of(0), |sum, (weight, value)| {
        sum.plus(&weight.times(value))
    })
}

/// For each point of zeros and ones the polynomial that is one there and zero at the others, at a
/// place.
pub fn weights<F: Field>(place: &[F]) -> Vec<F> {
    let mut found = vec![F::of(1)];
    for x in place {
        let low = F::of(1).minus(x);
        let scaled = |by: &F| found.iter().map(|one| one.times(by)).collect::<Vec<_>>();
        found = [scaled(&low), scaled(x)].concat();
    }
    found
}

/// The value of the column of these weights at another point.
pub fn weight<F: Field>(place: &[F], point: &[F]) -> F {
    let one = F::of(1);
    place.iter().zip(point).fold(F::of(1), |product, (x, y)| {
        let apart = one.minus(x).times(&one.minus(y));
        product.times(&x.times(y).plus(&apart))
    })
}

/// The value of a column at a point.
pub fn evaluate<F: Field>(column: &[F], point: &[F]) -> F {
    weighed(&weights(point), column)
}
