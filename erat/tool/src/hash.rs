//! The hash functions that a deployment can name. In Lean they are
//! `Demonstrandum.HashRule.functions`. That the two are one is not proved: the cases have the names
//! that Lean knows, and compare the functions at each input that a run asks.

use crate::refusal::Refusal;
use erat_code::{Key, OperationDecl, Size, Term, Ty, TypeClass};
use num_bigint::BigUint;
use sha2::{Digest, Sha256};
use std::fmt::Debug;

/// A hash function on its way through an input.
pub trait Hashing: Debug {
    /// Go through the next bytes of the input. How an input is cut does not matter.
    fn take(&mut self, bytes: &[u8]);

    /// As many bytes as asked, up to the number that the function has, at the input so far.
    fn give(&self, count: usize) -> Vec<u8>;

    /// The same state, from which another input goes on.
    fn copied(&self) -> Box<dyn Hashing>;
}

/// A hash function whose output is as long as is asked, up to a number.
#[derive(Debug)]
pub struct Hash {
    /// Its name in a deployment.
    pub name: &'static str,
    /// The greatest number of bytes that it has at an input.
    pub most: u64,
    /// Its state before any byte of an input.
    pub start: fn() -> Box<dyn Hashing>,
}

impl Hash {
    /// Whether a declaration shows that this function answers the operation wherever it is asked:
    /// the arguments are data, whatever types it is asked at, and it writes how many bytes a reply
    /// has, which are no more than the function has. In Lean it is
    /// `Demonstrandum.HashRule.answerable`.
    pub fn answers(&self, operation: &OperationDecl) -> bool {
        let mut parameters = operation.parameters.iter();
        parameters.all(|ty| is_data(ty, &operation.statics.types))
            && declared_count(&operation.reply).is_some_and(|count| count <= self.most.into())
    }
}

/// Whether a type holds no handle, whatever types of these classes stand for its parameters.
fn is_data(ty: &Ty, classes: &[TypeClass]) -> bool {
    match ty {
        Ty::Bool | Ty::Nat | Ty::Bounded { .. } | Ty::Bytes | Ty::Primitive { .. } => true,
        Ty::Sequence { item, .. } => is_data(item, classes),
        Ty::Tuple { items } | Ty::Variant { cases: items } => {
            items.iter().all(|item| is_data(item, classes))
        }
        Ty::Parameter { position, .. } => {
            let class = usize::try_from(position)
                .ok()
                .and_then(|at| classes.get(at));
            matches!(class, Some(TypeClass::Data | TypeClass::Coin))
        }
        Ty::Handle { .. } => false,
    }
}

/// The number of bytes that fill a type whose bounds and lengths are written as numbers.
fn declared_count(ty: &Ty) -> Option<BigUint> {
    match ty {
        Ty::Bounded { bound } if number(bound)? == 256_u16.into() => Some(1_u8.into()),
        Ty::Sequence { item, length } => {
            let factors = [number(length)?, declared_count(item)?];
            Some(factors.into_iter().product())
        }
        _ => None,
    }
}

/// The number that a size is, where it is written as one.
fn number(size: &Size) -> Option<BigUint> {
    let [term] = size.terms.as_slice() else {
        return size.terms.is_empty().then(BigUint::default);
    };
    let Term {
        coefficient,
        atoms,
        exponent,
    } = term;
    (atoms.is_empty() && exponent.terms.is_empty()).then(|| coefficient.clone())
}

/// The hash functions that are known.
pub static HASHES: &[Hash] = &[Hash {
    name: "sha2-256.mgf1",
    most: 1 << 37,
    start: || Box::new(Mgf1(Sha256::new())),
}];

/// The hash function of a name.
pub fn hash_named(name: &Key) -> Result<&'static Hash, Refusal> {
    let mut known = HASHES.iter();
    known
        .find(|hash| hash.name.as_bytes() == name.0.0)
        .ok_or_else(|| Refusal::Hash(name.clone()))
}

/// MGF1 of RFC 8017 with SHA-256: the hashes of the input and a counter of four bytes, the high
/// byte first, one after the other. The counter has 2^32 values, and each hash 32 bytes.
#[derive(Debug, Clone)]
struct Mgf1(Sha256);

impl Hashing for Mgf1 {
    fn take(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }

    fn give(&self, count: usize) -> Vec<u8> {
        let block = |number: u32| self.0.clone().chain_update(number.to_be_bytes()).finalize();
        (0..=u32::MAX).flat_map(block).take(count).collect()
    }

    fn copied(&self) -> Box<dyn Hashing> {
        Box::new(self.clone())
    }
}
