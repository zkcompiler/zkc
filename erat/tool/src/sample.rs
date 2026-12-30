//! The private samples of a prover, drawn from random bytes that the caller has.

use crate::deployment::{Deployment, World};
use erat_code::OperationKey;
use erat_run::{End, Ground, Operation, Refused, Run, Value};
use num_bigint::BigUint;
use num_traits::CheckedSub;

/// A source of random bytes.
pub trait Random {
    /// Fill a string of bytes: each string of its length is as likely as each other one, whatever
    /// the source gave before.
    fn fill(&mut self, bytes: &mut [u8]) -> Run<()>;
}

/// The random bytes of the operating system.
#[derive(Debug)]
pub struct System;

impl Random for System {
    fn fill(&mut self, bytes: &mut [u8]) -> Run<()> {
        let filled = getrandom::fill(bytes);
        filled.map_err(|_| End::NoSample("the operating system gives no random bytes"))
    }
}

/// Whether an operation is the draw of a sample.
pub(crate) fn is_sample(key: &OperationKey) -> bool {
    matches!(key, OperationKey::Declared { key } if key.0.0 == b"sample")
}

/// The world of a deployed prover: the hashes of the deployment, and samples that are drawn from a
/// source. Nothing here hides a sample from one who measures the time or reads the memory of the
/// run.
pub struct ProverWorld<'a> {
    hashes: World<'a>,
    random: &'a mut dyn Random,
}

impl<'a> ProverWorld<'a> {
    /// The world of a deployment and of a source, before any question.
    pub fn new(deployment: &'a Deployment, random: &'a mut dyn Random) -> Self {
        let hashes = World::new(deployment);
        Self { hashes, random }
    }
}

impl erat_run::World for ProverWorld<'_> {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        if !is_sample(operation.key) {
            return self.hashes.answer(operation);
        }
        let mut sample = Sample {
            operation,
            random: self.random,
            left: operation.limit().0,
        };
        sample.value(&operation.reply()?)
    }
}

/// How many times a natural is drawn at most. Each draw is below the bound at least half of the
/// time, so a source of which none is in so many is no random one.
const DRAWS: usize = 256;

/// A sample while it is drawn.
struct Sample<'a> {
    /// The operation that asks for it.
    operation: &'a Operation<'a>,
    random: &'a mut dyn Random,
    /// How many items its sequences may have yet.
    left: usize,
}

impl Sample<'_> {
    /// A value of a type of coins, each as likely as each other one, as a sample is in Lean
    /// (`Demonstrandum.Sampling.draw`). A natural, a string, a variant, a handle and a value of a
    /// primitive type without ranks are no coins and are refused.
    fn value(&mut self, ty: &Ground) -> Run<Value> {
        let limit = self.operation.limit();
        Ok(match ty {
            Ground::Bool => Value::Bool(self.below(&2_u8.into())?.bit(0)),
            Ground::Bounded(bound) => Value::natural(self.below(bound)?, limit)?,
            Ground::Primitive(ty) => {
                let ranks = ty.ranks().ok_or_else(|| self.refused())?;
                Value::primitive(ty, self.below(ranks)?, limit)?
            }
            Ground::Sequence(..) => {
                let types = ty.items_within(&mut self.left)?;
                let items = types.map(|ty| self.value(&ty?));
                Value::sequence(items.collect::<Run<_>>()?, limit)?
            }
            Ground::Tuple(types) => {
                let items = types.iter().map(|ty| self.value(ty));
                Value::tuple(items.collect::<Run<_>>()?)
            }
            _ => return Err(self.refused()),
        })
    }

    /// A natural below a bound, each as likely as each other one: as many random bits as the
    /// greatest has, drawn again where they are a natural above it, and [`DRAWS`] times at most. A
    /// bound of zero has none.
    fn below(&mut self, bound: &BigUint) -> Run<BigUint> {
        let greatest = bound.checked_sub(&1_u8.into());
        let greatest = greatest.ok_or_else(|| self.refused())?;
        let bits = greatest.bits();
        let length = usize::try_from(bits.div_ceil(8)).map_err(|_| Refused::Limit)?;
        let mut bytes = vec![0; length];
        for _ in 0..DRAWS {
            self.random.fill(&mut bytes)?;
            let mut drawn = BigUint::from_bytes_le(&bytes);
            for place in bits..bits.next_multiple_of(8) {
                drawn.set_bit(place, false);
            }
            if drawn <= greatest {
                return Ok(drawn);
            }
        }
        Err(End::NoSample("the random bytes give no sample"))
    }

    fn refused(&self) -> End {
        Refused::Operation(self.operation.key.clone()).into()
    }
}
