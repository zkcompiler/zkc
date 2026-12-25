//! The cases that Lean writes, read for the tests of the crates beside this one.
//!
//! The files stand beside this source. Here are those of the reader, whose lines
//! `QuodSchemesTests.Support.ReaderCases` describes in Lean, and in [`runs`] those of the
//! interpreter. A file that is not as Lean writes it fails the test that reads it.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

#[cfg(feature = "runs")]
pub mod build;
#[cfg(feature = "runs")]
pub mod runs;

use std::collections::BTreeMap;
use std::path::Path;

/// The text of a file of cases.
pub fn file(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|why| panic!("{}: {why}", path.display()))
}

/// Bytes as hexadecimal digits.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The bytes of hexadecimal digits.
pub fn unhex(text: &str) -> Vec<u8> {
    assert!(text.len().is_multiple_of(2), "half a byte in {text}");
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).expect("two hexadecimal digits"))
        .collect()
}

/// A program of `tree.txt`.
pub struct Program {
    /// Its name in the file.
    pub name: String,
    /// Its canonical bytes.
    pub bytes: Vec<u8>,
    /// Its digest, as hexadecimal digits.
    pub digest: String,
    /// The words of its tree.
    pub words: Words,
}

/// What Lean says of the words of a tree.
pub enum Words {
    /// The words, one space between two.
    InFull(String),
    /// The SHA-256 of the words, where they are long.
    Sha256(String),
}

/// The programs of `tree.txt`.
pub fn programs() -> Vec<Program> {
    let text = file("tree.txt");
    let lines: Vec<(&str, &str)> = text
        .lines()
        .map(|line| line.split_once(' ').expect("a word and its value"))
        .collect();
    let programs: Vec<Program> = lines
        .chunks(4)
        .map(|lines| match lines {
            [
                ("program", name),
                ("bytes", bytes),
                ("digest", digest),
                (kind, words),
            ] => Program {
                name: (*name).into(),
                bytes: unhex(bytes),
                digest: (*digest).into(),
                words: match *kind {
                    "words" => Words::InFull((*words).into()),
                    "sha256" => Words::Sha256((*words).into()),
                    other => panic!("{name}: no words but `{other}`"),
                },
            },
            _ => panic!("not a program: {lines:?}"),
        })
        .collect();
    assert!(!programs.is_empty(), "no program");
    programs
}

/// A damaged copy of the bytes of a program, with what Lean's reader makes of it.
pub struct Damaged {
    /// The program, what was done to its bytes, and where.
    pub name: String,
    /// The bytes.
    pub bytes: Vec<u8>,
    /// The tree that Lean reads, or why Lean refuses the bytes.
    pub answer: Result<Brief, String>,
}

/// What Lean says of a tree that it reads, each as the hexadecimal digits of eight bytes.
pub struct Brief {
    /// The front of the SHA-256 of its words.
    pub words: String,
    /// The front of its digest.
    pub digest: String,
}

/// The damaged copies of `read.txt`, some of each program of `tree.txt`.
pub fn damaged() -> Vec<Damaged> {
    let whole: BTreeMap<String, Vec<u8>> = programs()
        .into_iter()
        .map(|program| (program.name, program.bytes))
        .collect();
    let mut found: Vec<Damaged> = vec![];
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    let mut name = "";
    let text = file("read.txt");
    for line in text.lines() {
        if let Some(program) = line.strip_prefix("program ") {
            name = program;
            continue;
        }
        let mut parts = line.splitn(3, ' ');
        let (Some(what), Some(place), Some(answer)) = (parts.next(), parts.next(), parts.next())
        else {
            panic!("not a damaged copy: {line}");
        };
        let brief = |text: &str| {
            let (words, digest) = text.split_once(' ').expect("the words and the digest");
            Brief {
                words: words.into(),
                digest: digest.into(),
            }
        };
        found.push(Damaged {
            name: format!("{name}, {what} at {place}"),
            bytes: damage(&whole[name], what, place.parse().expect("a place")),
            answer: answer
                .strip_prefix("read ")
                .map(brief)
                .ok_or_else(|| answer.into()),
        });
        *seen.entry(name).or_default() += 1;
    }
    for program in whole.keys() {
        assert!(seen.contains_key(program.as_str()), "{program}: undamaged");
    }
    found
}

fn damage(whole: &[u8], what: &str, place: usize) -> Vec<u8> {
    let mut bytes = whole.to_vec();
    match (what, what.strip_prefix("turned:")) {
        (_, Some(mask)) => bytes[place] ^= mask.parse::<u8>().expect("a mask"),
        ("dropped", _) => drop(bytes.remove(place)),
        ("cut", _) => bytes.truncate(place),
        _ => panic!("no damage is named {what}"),
    }
    bytes
}
