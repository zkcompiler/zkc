//! The integers modulo 2^255 - 19 with two arithmetics: the one that `erat` has, which is that of
//! naturals of any size, and one in words of the processor, for this modulus alone.

use fiat_crypto::curve25519_64::{
    fiat_25519_add, fiat_25519_carry, fiat_25519_carry_mul, fiat_25519_from_bytes,
    fiat_25519_loose_field_element, fiat_25519_relax, fiat_25519_sub,
    fiat_25519_tight_field_element, fiat_25519_to_bytes,
};
use num_bigint::BigUint;
use std::sync::LazyLock;

/// The bytes of an element, the lowest first.
pub const ELEMENT: usize = 32;

static MODULUS: LazyLock<BigUint> = LazyLock::new(|| (BigUint::from(1u8) << 255u32) - 19u8);

/// An element of the field.
pub trait Field: Clone + PartialEq {
    /// The element that a byte is as a natural.
    fn of(value: u8) -> Self;

    /// The element that some bytes are, if they are one: a natural below the modulus.
    fn read(bytes: &[u8]) -> Option<Self>;

    /// The element that is the residue of some bytes as a natural.
    fn coin(bytes: &[u8]) -> Self;

    /// Append the bytes of the element.
    fn write(&self, to: &mut Vec<u8>);

    /// The sum.
    fn plus(&self, other: &Self) -> Self;

    /// The difference.
    fn minus(&self, other: &Self) -> Self;

    /// The product.
    fn times(&self, other: &Self) -> Self;
}

/// An element as a natural below the modulus. A product is divided by it.
#[derive(Clone, Debug, PartialEq)]
pub struct Residue(BigUint);

impl Field for Residue {
    fn of(value: u8) -> Self {
        Self(value.into())
    }

    fn read(bytes: &[u8]) -> Option<Self> {
        let found = BigUint::from_bytes_le(bytes);
        (bytes.len() == ELEMENT && found < *MODULUS).then_some(Self(found))
    }

    fn coin(bytes: &[u8]) -> Self {
        Self(BigUint::from_bytes_le(bytes) % &*MODULUS)
    }

    fn write(&self, to: &mut Vec<u8>) {
        let mut bytes = self.0.to_bytes_le();
        bytes.resize(ELEMENT, 0);
        to.extend(bytes);
    }

    fn plus(&self, other: &Self) -> Self {
        let sum = &self.0 + &other.0;
        Self(if sum < *MODULUS { sum } else { sum - &*MODULUS })
    }

    fn minus(&self, other: &Self) -> Self {
        Self(if self.0 < other.0 {
            &self.0 + &*MODULUS - &other.0
        } else {
            &self.0 - &other.0
        })
    }

    fn times(&self, other: &Self) -> Self {
        Self(&self.0 * &other.0 % &*MODULUS)
    }
}

/// An element in five words of 51 bits each and little more, by the code of a crate that is
/// written by a program with a proof. One element has more than one such form.
#[derive(Clone, Copy)]
pub struct Limbs(fiat_25519_tight_field_element);

impl Limbs {
    const ZERO: Self = Self(fiat_25519_tight_field_element([0; 5]));

    /// The bytes of the residue, which are the same for each form of an element.
    fn bytes(&self) -> [u8; ELEMENT] {
        let mut bytes = [0; ELEMENT];
        fiat_25519_to_bytes(&mut bytes, &self.0);
        bytes
    }

    /// What a function of the crate writes into a loose element, with its carries done.
    #[inline]
    fn carried(write: impl FnOnce(&mut fiat_25519_loose_field_element)) -> Self {
        let mut loose = fiat_25519_loose_field_element([0; 5]);
        write(&mut loose);
        let mut found = Self::ZERO;
        fiat_25519_carry(&mut found.0, &loose);
        found
    }

    #[inline]
    fn loose(&self) -> fiat_25519_loose_field_element {
        let mut loose = fiat_25519_loose_field_element([0; 5]);
        fiat_25519_relax(&mut loose, &self.0);
        loose
    }
}

impl PartialEq for Limbs {
    fn eq(&self, other: &Self) -> bool {
        self.bytes() == other.bytes()
    }
}

impl Field for Limbs {
    fn of(value: u8) -> Self {
        let mut found = Self::ZERO;
        found.0.0[0] = value.into();
        found
    }

    fn read(bytes: &[u8]) -> Option<Self> {
        let bytes: &[u8; ELEMENT] = bytes.try_into().ok()?;
        // The crate takes no bytes with the highest bit.
        if bytes[ELEMENT - 1] > 127 {
            return None;
        }
        let mut found = Self::ZERO;
        fiat_25519_from_bytes(&mut found.0, bytes);
        (found.bytes() == *bytes).then_some(found)
    }

    fn coin(bytes: &[u8]) -> Self {
        let mut reduced = vec![];
        Residue::coin(bytes).write(&mut reduced);
        Self::read(&reduced).expect("a residue")
    }

    fn write(&self, to: &mut Vec<u8>) {
        to.extend(self.bytes());
    }

    #[inline]
    fn plus(&self, other: &Self) -> Self {
        Self::carried(|sum| fiat_25519_add(sum, &self.0, &other.0))
    }

    #[inline]
    fn minus(&self, other: &Self) -> Self {
        Self::carried(|rest| fiat_25519_sub(rest, &self.0, &other.0))
    }

    #[inline]
    fn times(&self, other: &Self) -> Self {
        let mut found = Self::ZERO;
        fiat_25519_carry_mul(&mut found.0, &self.loose(), &other.loose());
        found
    }
}

#[cfg(test)]
mod tests {
    use super::{ELEMENT, Field, Limbs, MODULUS, Residue};
    use num_bigint::BigUint;

    fn bytes(value: &BigUint) -> Vec<u8> {
        let mut bytes = value.to_bytes_le();
        bytes.resize(ELEMENT, 0);
        bytes
    }

    /// Of each operation in turn, on elements that come out of the one before it, so that the words
    /// of an element have other forms than those that are read.
    #[test]
    fn the_two_arithmetics_are_alike() {
        let edges = [0u8, 1, 2, 18, 19, 20].map(BigUint::from);
        let high = edges.iter().skip(1).map(|less| &*MODULUS - less);
        let powers = (50..=254).map(|bits: u32| BigUint::from(1u8) << bits);
        let mut values: Vec<_> = edges.iter().cloned().chain(high).chain(powers).collect();
        let mut state = BigUint::from(3u8);
        for _ in 0..200 {
            state = state.modpow(&BigUint::from(65_537u32), &MODULUS) + 1u8;
            values.push(&state % &*MODULUS);
        }
        let both: Vec<_> = values
            .iter()
            .map(|value| {
                let bytes = bytes(value);
                let read = (Residue::read(&bytes), Limbs::read(&bytes));
                (read.0.expect("an element"), read.1.expect("an element"))
            })
            .collect();
        let same = |(plain, words): &(Residue, Limbs)| {
            let (mut one, mut other) = (vec![], vec![]);
            plain.write(&mut one);
            words.write(&mut other);
            assert_eq!(one, other);
        };
        for (a, x) in &both {
            let mut last = (a.clone(), *x);
            for (b, y) in &both {
                for (c, z) in [
                    (a.plus(b), x.plus(y)),
                    (a.minus(b), x.minus(y)),
                    (a.times(b), x.times(y)),
                    (last.0.minus(b), last.1.minus(y)),
                    (last.0.plus(&a.minus(b)), last.1.plus(&x.minus(y))),
                    (last.0.times(&b.plus(a)), last.1.times(&y.plus(x))),
                ] {
                    same(&(c.clone(), z));
                    last = (c, z);
                }
            }
        }
    }

    #[test]
    fn an_element_has_one_string_of_bytes() {
        let top = BigUint::from(1u8) << 255u32;
        let above = (0..19u8).map(|more| &*MODULUS + more);
        let far = [
            top.clone(),
            &top - 1u8,
            &*MODULUS + &*MODULUS,
            (&top << 1u32) - 1u8,
        ];
        for value in above.chain(far) {
            assert!(Residue::read(&bytes(&value)).is_none(), "{value}");
            assert!(Limbs::read(&bytes(&value)).is_none(), "{value}");
        }
        for length in [0, 31, 33] {
            assert!(Residue::read(&vec![0; length]).is_none());
            assert!(Limbs::read(&vec![0; length]).is_none());
        }
    }

    #[test]
    fn a_coin_is_the_residue_of_its_bytes() {
        for given in [
            vec![0; 64],
            vec![255; 64],
            (0..64).collect(),
            bytes(&MODULUS),
        ] {
            let (mut plain, mut words) = (vec![], vec![]);
            Residue::coin(&given).write(&mut plain);
            Limbs::coin(&given).write(&mut words);
            assert_eq!(plain, bytes(&(BigUint::from_bytes_le(&given) % &*MODULUS)));
            assert_eq!(plain, words);
        }
    }

    /// Two forms of zero are one element.
    #[test]
    fn elements_are_compared_and_not_their_words() {
        let (zero, one) = (Limbs::of(0), Limbs::of(1));
        let other = one.minus(&one);
        assert!(other == zero && other.0.0 != zero.0.0);
        assert!(one != zero);
    }
}
