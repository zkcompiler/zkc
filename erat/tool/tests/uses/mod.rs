//! The uses of units that the cases say.

use erat::{Use, hash_named};
use erat_cases::runs::UseLine;

/// The use that a line of the cases says, with its hash.
pub fn use_of(line: &UseLine) -> Use {
    let hash = line.hash.as_ref();
    Use {
        unit: line.supplied().expect("a use of a known unit"),
        hash: hash.map(|name| hash_named(name).expect("a known hash")),
    }
}
