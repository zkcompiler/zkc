//! Code in hand over digests: a part in use, as it is hashed.

use crate::bytes::{Canonical, Reader, Result};
use crate::code::{OperationKey, Size, Ty};
use crate::table::canonical;
#[cfg(feature = "words")]
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;
use num_bigint::BigUint;

/// A SHA-256. Its canonical bytes are its 32 bytes, with no length before them.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Digest(pub [u8; 32]);

impl Digest {
    /// The digest that a numeral in a statement of Lean is: `0x` and 64 hexadecimal digits in lower
    /// case, the first byte highest. Nothing where a text is no such numeral.
    pub const fn named(text: &str) -> Option<Self> {
        let Some((b"0x", mut digits)) = text.as_bytes().split_first_chunk() else {
            return None;
        };
        if digits.len() != 64 {
            return None;
        }
        let (mut high, mut low) = (0_u128, 0_u128);
        while let Some((digit, rest)) = digits.split_first() {
            let value = match *digit {
                b'0'..=b'9' => digit.wrapping_sub(b'0'),
                b'a'..=b'f' => digit.wrapping_sub(b'a').wrapping_add(10),
                _ => return None,
            };
            high = (high << 4) | (low >> 124);
            low = (low << 4) | value as u128;
            digits = rest;
        }
        match [high.to_be_bytes(), low.to_be_bytes()]
            .as_flattened()
            .first_chunk()
        {
            Some(bytes) => Some(Self(*bytes)),
            None => None,
        }
    }
}

impl Canonical for Digest {
    fn read(from: &mut Reader<'_>) -> Result<Self> {
        from.fixed().map(Self)
    }
    fn write(&self, out: &mut Vec<u8>) {
        out.extend(self.0);
    }
}

/// The digest as the numeral that Lean has for it (`Quod.Datum.Resolved.digestNumber`), in
/// hexadecimal: 64 digits, those of the first byte first.
impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("0x")?;
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Digest({self})")
    }
}

canonical! {
    /// A part in use: code in hand with digests for the definition or the package and for what
    /// fills it.
    struct Node {
        /// The digest of the definition or the package.
        part: Digest,
        /// The number of the naturals of the instance.
        naturals: BigUint,
        /// What its families are bound to.
        families: Vec<Ty>,
        /// What the parameters of its interfaces are bound to.
        interfaces: Vec<Vec<OperationKey>>,
        /// The digest of what fills each slot, with its leading naturals.
        slots: Vec<(Digest, Vec<Size>)>,
        /// The digest of what fills each package, with its leading naturals.
        packages: Vec<(Digest, Vec<Size>)>,
    }
}
