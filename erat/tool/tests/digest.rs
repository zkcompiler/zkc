//! The digests of programs against those that Lean computes for the same programs.

use erat::digest_of;
use erat_cases::{damaged, hex, programs, runs};
use erat_code::{Digest, decode};
use std::collections::BTreeMap;

/// The digest of a program from its stored bytes alone.
fn digest(bytes: &[u8]) -> Digest {
    digest_of(&decode(bytes).expect("a program of the cases"))
}

/// Every program of the cases, with its bytes and with its digest in Lean.
fn every_program() -> Vec<(String, Vec<u8>, String)> {
    let read = programs()
        .into_iter()
        .map(|program| (program.name, program.bytes, program.digest));
    let run = runs::FILES
        .into_iter()
        .flat_map(runs::deployments)
        .flat_map(|deployment| deployment.programs)
        .map(|program| (program.name, program.bytes, program.digest));
    read.chain(run).collect()
}

#[test]
fn every_program_has_the_digest_of_lean() {
    for (name, bytes, leans) in every_program() {
        assert_eq!(digest(&bytes).to_string(), format!("0x{leans}"), "{name}");
    }
}

/// A damaged copy that is read is another program: each has the digest that Lean computes for it.
#[test]
fn every_damaged_copy_has_the_digest_of_lean() {
    let mut read = 0;
    for copy in damaged() {
        let Ok(leans) = copy.answer else { continue };
        let ours = digest(&copy.bytes);
        assert_eq!(hex(&ours.0[..8]), leans.digest, "{}", copy.name);
        read += 1;
    }
    println!("{read} damaged copies are read");
    assert!(read > 1000, "only {read} damaged copies are read");
}

/// The programs and their damaged copies differ in every part that code has. Two that have one
/// digest have the same bytes.
#[test]
fn another_program_has_another_digest() {
    let mut named: BTreeMap<Digest, Vec<u8>> = BTreeMap::new();
    let copies = damaged()
        .into_iter()
        .filter(|copy| copy.answer.is_ok())
        .map(|copy| (copy.name, copy.bytes));
    let whole = every_program()
        .into_iter()
        .map(|(name, bytes, _)| (name, bytes));
    for (name, bytes) in whole.chain(copies) {
        let first = named.entry(digest(&bytes)).or_insert_with(|| bytes.clone());
        assert!(*first == bytes, "{name}: the digest of another program");
    }
}
