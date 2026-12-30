//! A release: the sequences of bytes that were hashed for published digests.
//!
//! A release is a folder, and two of its files are read here, both of text. `items.txt` has one
//! sequence of bytes on a line, in hexadecimal: the record of an instance, what a unit declares at
//! a use of its deployment, a node, a definition or a package, each once. `theorems.txt` names the
//! theorems that speak of the digests.
//!
//! Neither file is trusted. An item is taken only by its SHA-256, and only where a digest names it
//! that the caller asks for or that stands inside an item so taken. So what a digest leads to is
//! what was hashed for it, or two sequences of bytes have one SHA-256.

use crate::refusal::Refusal;
use erat_code::{
    Canonical, Digest, InstanceRecord, ItemKind, Node, Pin, Resolved, ResolvedPackage, Size,
    decode_item,
};
use erat_run::Declared;
use sha2::{Digest as _, Sha256};
use std::cell::Cell;
use std::collections::BTreeMap;

/// The most bytes of a file of a release: 64 MiB.
pub(crate) const MOST_TEXT: usize = 1 << 26;

/// The most lines of a file of a release. With the bytes, they bound the memory that a release
/// takes before a digest is looked for in it.
const MOST_LINES: usize = 1 << 16;

/// The most bytes that the items of one program have, each counted as often as the program holds
/// it. A program shares its items, and is written whole to be run. What the units of a deployment
/// declare is counted so as well, and has no more; nor has the record of an instance.
const MOST_BYTES: usize = 1 << 24;

/// The most fillers inside each other.
const DEPTH: usize = 64;

/// What a theorem of a release says.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Goal {
    /// Soundness of the instance.
    Sound,
    /// Completeness of the instance with a prover, by the digest of its program.
    Complete(Digest),
}

/// A theorem that a release names. That there is such a theorem in Lean is not checked here.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Theorem {
    /// Its name in Lean, of ASCII characters that are seen, so that no name looks like something
    /// else that is said beside it.
    pub name: String,
    /// The instance that it speaks of.
    pub instance: Digest,
    /// What it says.
    pub goal: Goal,
}

/// A sequence of bytes that was hashed, and whether something came to it.
#[derive(Debug)]
struct Item {
    bytes: Vec<u8>,
    taken: Cell<bool>,
}

/// The items of a release, each by its digest. They are held in the order of the digests, for which
/// the system is asked nothing: a map that hashes asks it for random bytes, and ends the command
/// where there are none.
#[derive(Debug)]
pub struct Release(BTreeMap<Digest, Item>);

/// The SHA-256 of some bytes.
pub(crate) fn sha256(bytes: &[u8]) -> Digest {
    Digest(Sha256::digest(bytes).into())
}

/// The bytes of a line of hexadecimal digits in lower case, of which there is one at the least.
fn unhex(text: &str) -> Option<Vec<u8>> {
    let digit = |digit: &u8| match digit {
        b'0'..=b'9' => digit.checked_sub(b'0'),
        b'a'..=b'f' => digit.checked_sub(b'a')?.checked_add(10),
        _ => None,
    };
    let (pairs @ [_, ..], []) = text.as_bytes().as_chunks::<2>() else {
        return None;
    };
    let byte = |[high, low]: &[u8; 2]| digit(high)?.checked_mul(16)?.checked_add(digit(low)?);
    pairs.iter().map(byte).collect()
}

fn theorem(line: &str) -> Option<Theorem> {
    let mut words = line.split(' ');
    let (goal, name) = (words.next()?, words.next()?);
    if name.is_empty() || !name.bytes().all(|byte| byte.is_ascii_graphic()) {
        return None;
    }
    let instance = Digest::named(words.next()?)?;
    let goal = match goal {
        "sound" => Goal::Sound,
        "complete" => Goal::Complete(Digest::named(words.next()?)?),
        _ => return None,
    };
    words.next().is_none().then_some(Theorem {
        name: name.into(),
        instance,
        goal,
    })
}

/// What each line of a file says. The first line that says nothing is refused, and the first that
/// is too many.
fn lines<T>(file: &'static str, text: &str, of: fn(&str) -> Option<T>) -> Result<Vec<T>, Refusal> {
    let line = |(place, line)| match of(line) {
        _ if place >= MOST_LINES => Err(Refusal::Lines(file)),
        said => said.ok_or_else(|| no_line(file, place)),
    };
    text.lines().enumerate().map(line).collect()
}

/// The refusal of the line of a file at a place, counted from zero.
fn no_line(file: &'static str, place: usize) -> Refusal {
    let number = place.saturating_add(1);
    Refusal::Line { file, number }
}

/// The theorems that a text names, which is that of [`THEOREMS`] in a release.
pub fn theorems(text: &str) -> Result<Vec<Theorem>, Refusal> {
    lines(THEOREMS, text, theorem)
}

/// The file of the items of a release.
pub const ITEMS: &str = "items.txt";
/// The file of its theorems.
pub const THEOREMS: &str = "theorems.txt";

impl Release {
    /// The release whose items a text has, which is that of [`ITEMS`].
    pub fn read(text: &str) -> Result<Self, Refusal> {
        let mut items = BTreeMap::new();
        for (place, bytes) in lines(ITEMS, text, unhex)?.into_iter().enumerate() {
            let (digest, taken) = (sha256(&bytes), Cell::new(false));
            if items.insert(digest, Item { bytes, taken }).is_some() {
                return Err(no_line(ITEMS, place));
            }
        }
        Ok(Self(items))
    }

    /// The value of the item with a digest, which is to be of a kind.
    fn item<T: Canonical>(
        &self,
        kind: ItemKind,
        digest: &Digest,
        left: &mut usize,
    ) -> Result<T, Refusal> {
        let item = self.0.get(digest).ok_or(Refusal::NoItem(*digest))?;
        item.taken.set(true);
        *left = left
            .checked_sub(item.bytes.len())
            .ok_or(Refusal::Large(*digest))?;
        decode_item(kind, &item.bytes).map_err(|why| Refusal::Item(*digest, why))
    }

    /// The record of the instance with a digest.
    pub fn instance(&self, digest: &Digest) -> Result<InstanceRecord, Refusal> {
        self.item(ItemKind::Instance, digest, &mut { MOST_BYTES })
    }

    /// What the units of a deployment declare, each at the use of a pin: its own declarations, and
    /// then all that they are written over.
    pub(crate) fn declared(&self, pins: &[Pin]) -> Result<Vec<Declared>, Refusal> {
        let mut left = MOST_BYTES;
        let declared = |pin: &Pin| {
            let declarations = &pin.declarations;
            let (vocabulary, fragment) =
                self.item(ItemKind::Declarations, declarations, &mut left)?;
            Ok(Declared {
                vocabulary,
                fragment,
            })
        };
        pins.iter().map(declared).collect()
    }

    /// The program with a digest.
    pub fn program(&self, digest: &Digest) -> Result<Resolved, Refusal> {
        let left = MOST_BYTES;
        Building { from: self, left }.definition(digest, DEPTH)
    }

    /// An item that nothing came to.
    pub fn unused(&self) -> Option<Digest> {
        let mut items = self.0.iter();
        items.find_map(|(digest, item)| (!item.taken.get()).then_some(*digest))
    }
}

/// A program that is written whole from the items that it shares.
struct Building<'a> {
    from: &'a Release,
    /// The bytes that it may still have.
    left: usize,
}

impl Building<'_> {
    fn item<T: Canonical>(&mut self, kind: ItemKind, digest: &Digest) -> Result<T, Refusal> {
        self.from.item(kind, digest, &mut self.left)
    }

    fn definition(&mut self, digest: &Digest, depth: usize) -> Result<Resolved, Refusal> {
        let node: Node = self.item(ItemKind::DefinitionNode, digest)?;
        Ok(Resolved {
            code: self.item(ItemKind::Definition, &node.part)?,
            naturals: node.naturals,
            families: node.families,
            interfaces: node.interfaces,
            slots: self.fillers(node.slots, depth, Self::definition)?,
            packages: self.fillers(node.packages, depth, Self::package)?,
        })
    }

    fn package(&mut self, digest: &Digest, depth: usize) -> Result<ResolvedPackage, Refusal> {
        let node: Node = self.item(ItemKind::PackageNode, digest)?;
        Ok(ResolvedPackage {
            code: self.item(ItemKind::Package, &node.part)?,
            naturals: node.naturals,
            families: node.families,
            interfaces: node.interfaces,
            slots: self.fillers(node.slots, depth, Self::definition)?,
            packages: self.fillers(node.packages, depth, Self::package)?,
        })
    }

    /// What fills slots, each named by its digest, with its leading naturals.
    fn fillers<T>(
        &mut self,
        named: Vec<(Digest, Vec<Size>)>,
        depth: usize,
        one: fn(&mut Self, &Digest, usize) -> Result<T, Refusal>,
    ) -> Result<Vec<(T, Vec<Size>)>, Refusal> {
        let filler = |(digest, leading): (Digest, Vec<Size>)| {
            let depth = depth.checked_sub(1).ok_or(Refusal::Large(digest))?;
            Ok((one(self, &digest, depth)?, leading))
        };
        named.into_iter().map(filler).collect()
    }
}
