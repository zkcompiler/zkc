//! The equality of two logarithms, as `equal_logarithm.quod` says and deploys it: of four elements
//! (g, h, u, v) of a group, that one scalar x has u = x * g and v = x * h.
//!
//! It is written to do what the text says and not to be the fastest. It takes a power for each
//! element that it reads, and one for each product with a scalar, though faster ways are known to
//! test some elements at once and to add two products.

use crate::line::{Line, frame};
use num_bigint::BigUint;

/// The residues modulo a number of 4,096 bits whose power by the order, a prime, is one. The sum of
/// two elements is the product of their residues.
struct Group {
    modulus: BigUint,
    order: BigUint,
}

const MODULUS: &str = concat!(
    "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    "b17217f7d1cf79abc9e3b39803f2f6af40f343267298b62d8a0d175b8baafa2b",
    "e7b876206debac98559552fb4afa1b10ed2eae35c138214427573b291169b825",
    "3e96ca16224ae8c51acbda11317c387eb9ea9bc3b136603b256fa0ec7657f74b",
    "72ce87b19d6548caf5dfa6bd38303248655fa1872f20e3a2da2d97c50f3fd5c6",
    "07f4ca11fb5bfb90610d30f88fe551a2ee569d6dfc1efa157d2e23de1400b396",
    "17460775db8990e5c943e732b479cd33cccc4e659393514c4c1a1e0bd1d6095d",
    "25669b333564a3376a9c7f8a5e148e82074db6015cfe7aa30c480a5417350d2c",
    "955d5179b1e17b9dae313cdb6c606cb1078f735d1b2db31b5f50b5185064c18b",
    "4d162db3b365853d7598a1951ae273ee5570b6c68f96983496d4e6d330af889b",
    "44a02554731cdc8ea17293d1228a4ef98d6f5177fbcf0755268a5c1f9538b982",
    "61affd446b1ca3cf5e9222b88c66d3c5422183edc99421090bbb16faf3d949f2",
    "36e02b20cee886b905c128d53d0bd2f9621363196af503020060e49908391a0c",
    "57339ba2beba7d052ac5b61cc4e9207cef2f0ce2d7373958d762265890445744",
    "fb5f2da4b751005892d356890defe9cad9b9d4b713e06162a2d8fdd0df2fd608",
    "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
);

/// The bytes of an element and of a scalar, the lowest first.
const ELEMENT: usize = 512;
const SCALAR: usize = 32;

/// The bytes that the coin is read from.
const SLOT: usize = 64;

/// The random bytes that the prover's one sample is read from.
pub const RANDOM: usize = 64;

/// The purpose that the text gives the line.
const PURPOSE: &[u8] = &[5];

impl Group {
    fn new() -> Self {
        let modulus = BigUint::parse_bytes(MODULUS.as_bytes(), 16).expect("a number");
        let order = (BigUint::from(1u8) << 256u32) - 189u8;
        Self { modulus, order }
    }

    /// A scalar times an element.
    fn times(&self, scalar: &BigUint, element: &BigUint) -> BigUint {
        element.modpow(scalar, &self.modulus)
    }

    /// The elements that some bytes are, if they are as many elements.
    fn elements<const N: usize>(&self, bytes: &[u8]) -> Option<[BigUint; N]> {
        let element = |bytes: &[u8]| {
            let found = BigUint::from_bytes_le(bytes);
            let ours =
                found < self.modulus && self.times(&self.order, &found) == BigUint::from(1u8);
            ours.then_some(found)
        };
        if bytes.len() != N * ELEMENT {
            return None;
        }
        let found: Option<Vec<_>> = bytes.chunks(ELEMENT).map(element).collect();
        found?.try_into().ok()
    }

    /// The scalar that some bytes are, if they are one.
    fn scalar(&self, bytes: &[u8]) -> Option<BigUint> {
        let found = BigUint::from_bytes_le(bytes);
        (bytes.len() == SCALAR && found < self.order).then_some(found)
    }

    /// The coin after the commitment.
    fn coin(&self, instance: &[u8; 32], claim: &[u8], commitment: &[u8]) -> BigUint {
        let mut line = Line::new(PURPOSE, SLOT, instance, &[], claim);
        line.hear(commitment);
        BigUint::from_bytes_le(&line.reply(1)) % &self.order
    }
}

/// Append a number in some bytes, the lowest first.
fn write(value: &BigUint, width: usize, to: &mut Vec<u8>) {
    let mut bytes = value.to_bytes_le();
    bytes.resize(width, 0);
    to.extend(bytes);
}

/// A proof of a claim, which is accepted where the witness is one of the claim. The scalar that
/// hides the witness is drawn from the random bytes. There is no proof where the claim or the
/// witness is no value.
pub fn prove(
    instance: &[u8; 32],
    claim: &[u8],
    witness: &[u8],
    random: &[u8; RANDOM],
) -> Option<Vec<u8>> {
    let group = Group::new();
    let [g, h, _, _] = group.elements(claim)?;
    let x = group.scalar(witness)?;
    let r = BigUint::from_bytes_le(random) % &group.order;
    let (mut commitment, mut response, mut proof) = (vec![], vec![], vec![]);
    write(&group.times(&r, &g), ELEMENT, &mut commitment);
    write(&group.times(&r, &h), ELEMENT, &mut commitment);
    let c = group.coin(instance, claim, &commitment);
    write(&((r + c * x) % &group.order), SCALAR, &mut response);
    frame(&commitment, &mut proof);
    frame(&response, &mut proof);
    Some(proof)
}

/// The two messages of a proof, each after the number of its bytes.
fn messages(proof: &[u8]) -> Option<(&[u8], &[u8])> {
    let (commitment, rest) = proof
        .strip_prefix(&[128, 8])?
        .split_at_checked(2 * ELEMENT)?;
    Some((commitment, rest.strip_prefix(&[SCALAR as u8])?))
}

/// Whether a proof of a claim is accepted. There is no verdict where the claim is no value.
pub fn verify(instance: &[u8; 32], claim: &[u8], proof: &[u8]) -> Option<bool> {
    let group = Group::new();
    let [g, h, u, v] = group.elements(claim)?;
    let accepted = || {
        let (commitment, response) = messages(proof)?;
        let [a, b] = group.elements(commitment)?;
        let z = group.scalar(response)?;
        let c = group.coin(instance, claim, commitment);
        let holds = |base: &BigUint, said: &BigUint, of: &BigUint| {
            group.times(&z, base) == said * group.times(&c, of) % &group.modulus
        };
        Some(holds(&g, &a, &u) && holds(&h, &b, &v))
    };
    Some(accepted().unwrap_or(false))
}
