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
        .chunks(3)
        .map(|lines| match lines {
            [("program", name), ("bytes", bytes), (kind, words)] => Program {
                name: (*name).into(),
                bytes: unhex(bytes),
                words: match *kind {
                    "words" => Words::InFull((*words).into()),
                    "digest" => Words::Sha256((*words).into()),
                    other => panic!("{name}: no words but `{other}`"),
                },
            },
            _ => panic!("not a program: {lines:?}"),
        })
        .collect();
    assert!(!programs.is_empty(), "no program");
    programs
}
