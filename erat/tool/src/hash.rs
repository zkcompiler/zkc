//! The hash functions that a deployment can name. In Lean they are
//! `Demonstrandum.HashRule.functions`. That the two are one is not proved: the cases have the names
//! that Lean knows, and compare the functions at each input that a run asks.

use erat_code::Key;
use erat_run::Refused;
use sha2::{Digest, Sha256};

/// A hash function whose output is as long as is asked.
#[derive(Debug)]
pub struct Hash {
    /// Its name in a deployment.
    pub name: &'static str,
    /// As many bytes as asked, from an input.
    pub expand: fn(&[u8], usize) -> Vec<u8>,
}

/// The hash functions that are known.
pub static HASHES: &[Hash] = &[Hash {
    name: "sha2-256.mgf1",
    expand: sha256_mgf1,
}];

/// The hash function of a name.
pub fn hash_named(name: &Key) -> Result<&'static Hash, Refused> {
    let mut known = HASHES.iter();
    known
        .find(|hash| hash.name.as_bytes() == name.0.0)
        .ok_or_else(|| Refused::Hash(name.clone()))
}

/// MGF1 of RFC 8017 with SHA-256: the hashes of the input and a counter of four bytes, the high
/// byte first, one after the other.
fn sha256_mgf1(input: &[u8], count: usize) -> Vec<u8> {
    let start = Sha256::new().chain_update(input);
    let block = |number: u32| start.clone().chain_update(number.to_be_bytes()).finalize();
    (0..=u32::MAX).flat_map(block).take(count).collect()
}
