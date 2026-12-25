//! The digest that names a program: `Quod.Codec.Digest` in Lean.
//!
//! It is one SHA-256 over the parts of the code. A **part** is a definition or a package, hashed as
//! its canonical bytes. A **node** is a part in use, hashed as a [`Node`]: it holds digests of the
//! part and of what fills it. A program is named by the digest of its node, so a change of any part
//! of it changes the digests on the way to that one.

use erat_code::{Canonical, Digest, Node, Resolved, ResolvedPackage, Size, encode_part};
use sha2::{Digest as _, Sha256};

/// What the byte after the version says is hashed.
pub(crate) const DEFINITION: u8 = 0;
pub(crate) const PACKAGE: u8 = 1;
pub(crate) const NODE_OF_DEFINITION: u8 = 2;
pub(crate) const NODE_OF_PACKAGE: u8 = 3;
pub(crate) const INSTANCE: u8 = 4;
pub(crate) const DECLARATIONS: u8 = 5;
pub(crate) const RUN: u8 = 6;

/// The SHA-256 of a part or a record, of which the byte says what it is.
pub(crate) fn hashed(kind: u8, part: &impl Canonical) -> Digest {
    Digest(Sha256::digest(encode_part(kind, part)).into())
}

/// The digest of code in hand.
pub fn digest_of(code: &Resolved) -> Digest {
    let node = Node {
        part: hashed(DEFINITION, &code.code),
        naturals: code.naturals.clone(),
        families: code.families.clone(),
        interfaces: code.interfaces.clone(),
        slots: named(&code.slots, digest_of),
        packages: named(&code.packages, digest_of_package),
    };
    hashed(NODE_OF_DEFINITION, &node)
}

/// The digest of a package in hand.
fn digest_of_package(code: &ResolvedPackage) -> Digest {
    let node = Node {
        part: hashed(PACKAGE, &code.code),
        naturals: code.naturals.clone(),
        families: code.families.clone(),
        interfaces: code.interfaces.clone(),
        slots: named(&code.slots, digest_of),
        packages: named(&code.packages, digest_of_package),
    };
    hashed(NODE_OF_PACKAGE, &node)
}

/// What fills slots, each by its digest, with its leading naturals.
fn named<T>(fillers: &[(T, Vec<Size>)], digest: fn(&T) -> Digest) -> Vec<(Digest, Vec<Size>)> {
    let name = |(filler, leading): &(T, Vec<Size>)| (digest(filler), leading.clone());
    fillers.iter().map(name).collect()
}
