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
