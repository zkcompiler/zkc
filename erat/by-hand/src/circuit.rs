//! The scheme `Circuit` of `sum_check.quod`: that a circuit of layers of gates has some outputs at
//! some inputs. Each layer has 2^w values, and a gate adds two values of the layer below or
//! multiplies them. The claim is brought down by sum-check from the outputs to the inputs, one
//! layer of gates at a time.
//!
//! A gate has a kind and the places of its two inputs, which are any elements of the field. Where
//! all of them are zeros and ones, as in a circuit, a gate stands at one row of the table of its
//! layer, and both sides look that row up. So the prover adds up the first column in a step for
//! each gate. The text has no such lookup: it goes through all rows for each gate.

use crate::cube::{evaluate, weighed, weight, weights};
use crate::field::Field;
use crate::line::Line;
use crate::run::{Protocol, Prover, Verifier};
use crate::sum_check::{self, SLOT};

/// The purpose that the text gives the line.
const PURPOSE: &[u8] = &[9];

/// The columns of the table of a layer: the shares of the gates at a place of two inputs and a
/// kind, and two sums whose product is what a gate of that kind makes of these inputs.
const COLUMNS: usize = 3;

/// The size of an instance.
#[derive(Clone, Copy, Debug)]
pub struct Circuit {
    /// A layer has as many values as two to it.
    pub width: usize,
    /// How many layers of gates there are.
    pub layers: usize,
}

/// A gate by its coordinates: those of the place of its left input, those of the right one, each
/// the lowest digit first, and its kind.
pub struct Gate<F> {
    coordinates: Vec<F>,
    /// The row of the table of its layer that it stands at, where there is one.
    row: Option<usize>,
}

impl<F: Field> Gate<F> {
    fn new(kind: &F, places: &[F]) -> Self {
        let coordinates: Vec<_> = places.iter().chain([kind]).cloned().collect();
        let digit = |one: &F| (0..2).find(|digit| F::of(*digit) == *one);
        let digits = coordinates.iter().map(digit).enumerate();
        let row = digits.map(|(at, digit)| Some(usize::from(digit?) << at));
        Self {
            row: row.sum(),
            coordinates,
        }
    }

    /// What the gate makes of the layer below.
    fn output(&self, values: &[F]) -> F {
        let (width, places) = (values.len(), self.coordinates.len() - 1);
        let (left, right, kind) = if let Some(row) = self.row {
            let (left, right) = (&values[row % width], &values[row / width % width]);
            (left.clone(), right.clone(), row >> places == 1)
        } else {
            let (left, right) = self.coordinates[..places].split_at(places / 2);
            let (left, right) = (evaluate(values, left), evaluate(values, right));
            let (kind, both) = (&self.coordinates[places], left.times(&right));
            let sum = F::of(1).minus(kind).times(&left.plus(&right));
            return sum.plus(&kind.times(&both));
        };
        if kind {
            left.times(&right)
        } else {
            left.plus(&right)
        }
    }
}

/// The parts of a claim: the gates, a layer after the other from the inputs up, the inputs and the
/// outputs.
pub struct Claimed<F> {
    gates: Vec<Gate<F>>,
    inputs: Vec<F>,
    outputs: Vec<F>,
}

impl<F> Claimed<F> {
    /// The layers of gates, from the inputs up.
    fn layers(&self) -> std::slice::Chunks<'_, Gate<F>> {
        self.gates.chunks(self.inputs.len())
    }
}

/// The table of a layer, whose products sum to the weighted sum of its values: a row for each kind
/// of a gate, each right input and each left one, the left input going through its places first.
fn table<F: Field>(gates: &[Gate<F>], shares: &[F], values: &[F]) -> Vec<F> {
    let pairs = values.len() * values.len();
    let mut sums = vec![F::of(0); 2 * pairs];
    for (gate, share) in gates.iter().zip(shares) {
        if let Some(row) = gate.row {
            sums[row] = sums[row].plus(share);
        } else {
            for (sum, weight) in sums.iter_mut().zip(weights(&gate.coordinates)) {
                *sum = sum.plus(&weight.times(share));
            }
        }
    }
    let row = |(row, sum): (usize, F)| {
        let (left, right) = (row % values.len(), row / values.len() % values.len());
        let (left, right) = (&values[left], &values[right]);
        if row < pairs {
            [sum, F::of(1), left.plus(right)]
        } else {
            [sum, left.clone(), right.clone()]
        }
    };
    sums.into_iter().enumerate().flat_map(row).collect()
}

/// The points of the two inputs in the last point of the sum-check of a layer, by the weights of
/// the places there.
fn inputs<F: Field>(point: &[F]) -> (Vec<F>, Vec<F>) {
    let (left, right) = point[..point.len() - 1].split_at(point.len() / 2);
    (weights(left), weights(right))
}

/// The weights of two claims made one by a coin.
fn joined<F: Field>(left: &[F], right: &[F], at: &F) -> Vec<F> {
    let both = left.iter().zip(right);
    both.map(|(left, right)| left.plus(&at.times(right)))
        .collect()
}

impl Protocol for Circuit {
    type Claim<F: Field> = Claimed<F>;

    fn claim<F: Field>(self, elements: Vec<F>) -> Option<Claimed<F>> {
        let (values, gate) = (1 << self.width, 2 * self.width + 1);
        let gates = values * self.layers;
        if elements.len() != gates * gate + 2 * values {
            return None;
        }
        let (circuit, ends) = elements.split_at(gates * gate);
        let (inputs, outputs) = ends.split_at(values);
        let gates = circuit.chunks(gate);
        Some(Claimed {
            gates: gates.map(|gate| Gate::new(&gate[0], &gate[1..])).collect(),
            inputs: inputs.to_vec(),
            outputs: outputs.to_vec(),
        })
    }

    /// The coins of the first point are drawn with no message between them, and no other two are.
    fn line(self, instance: &[u8; 32], claim: &[u8]) -> Line {
        let coins = self.width.max(usize::from(self.layers > 0));
        let naturals = [self.width, self.layers];
        Line::new(PURPOSE, SLOT, instance, &naturals, claim).in_blocks(coins)
    }

    fn prove<F: Field>(self, claim: Claimed<F>, run: &mut Prover) {
        // What each layer of gates is given, from the inputs up.
        let mut values = vec![claim.inputs.clone()];
        for gates in claim.layers().take(self.layers.saturating_sub(1)) {
            let below = &values[values.len() - 1];
            values.push(gates.iter().map(|gate| gate.output(below)).collect());
        }
        let mut shares = weights(&run.coins(self.width));
        for (gates, values) in claim.layers().zip(&values).rev() {
            let (point, _) = sum_check::prove(run, COLUMNS, table(gates, &shares, values));
            let (left, right) = inputs(&point);
            run.say(&[weighed(&left, values), weighed(&right, values)]);
            shares = joined(&left, &right, &run.coin());
        }
    }

    fn verify<F: Field>(self, claim: Claimed<F>, run: &mut Verifier<'_>) -> Option<bool> {
        let mut shares = weights(&run.coins(self.width));
        let mut sum = weighed(&shares, &claim.outputs);
        for gates in claim.layers().rev() {
            let (point, last) = sum_check::verify(run, COLUMNS, 2 * self.width + 1, sum)?;
            let said: Vec<F> = run.hear(2)?;
            let (left, right) = inputs(&point);
            if closed(gates, &shares, &point, (&left, &right), &said) != last {
                return Some(false);
            }
            let at = run.coin();
            shares = joined(&left, &right, &at);
            sum = said[0].plus(&at.times(&said[1]));
        }
        Some(weighed(&shares, &claim.inputs) == sum)
    }
}

/// The product of a row of the table of a layer at the last point, from the values that the layer
/// below has at the places of the two inputs there.
fn closed<F: Field>(
    gates: &[Gate<F>],
    shares: &[F],
    point: &[F],
    (lefts, rights): (&[F], &[F]),
    said: &[F],
) -> F {
    let (kind, width) = (&point[point.len() - 1], lefts.len());
    let other = F::of(1).minus(kind);
    // The shares of the gates that add and of those that multiply, each with its weight.
    let mut sums = [F::of(0), F::of(0)];
    let mut rest = F::of(0);
    for (gate, share) in gates.iter().zip(shares) {
        if let Some(row) = gate.row {
            let weight = lefts[row % width].times(&rights[row / width % width]);
            let sum = &mut sums[row / (width * width)];
            *sum = sum.plus(&weight.times(share));
        } else {
            rest = rest.plus(&weight(&gate.coordinates, point).times(share));
        }
    }
    let first = rest
        .plus(&other.times(&sums[0]))
        .plus(&kind.times(&sums[1]));
    let second = other.plus(&kind.times(&said[0]));
    let third = other
        .times(&said[0].plus(&said[1]))
        .plus(&kind.times(&said[1]));
    first.times(&second).times(&third)
}
