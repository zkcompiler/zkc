//! The files of cases that Lean writes (`QuodSchemesTests.Support.ReaderCases`).

// Each test program uses a part of what is here.
#![allow(dead_code)]

use std::path::PathBuf;

/// The text of a file of cases.
pub fn file(name: &str) -> String {
    let path: PathBuf = [env!("CARGO_MANIFEST_DIR"), "..", "cases", name]
        .iter()
        .collect();
    std::fs::read_to_string(&path).unwrap_or_else(|why| panic!("{}: {why}", path.display()))
}

pub fn unhex(text: &str) -> Vec<u8> {
    assert!(text.len().is_multiple_of(2), "half a byte in {text}");
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).expect("two hexadecimal digits"))
        .collect()
}

/// A program of `tree.txt`.
pub struct Program {
    pub name: String,
    pub bytes: Vec<u8>,
    pub words: Words,
}

/// What Lean says of the words of a tree.
pub enum Words {
    InFull(String),
    Sha256(String),
}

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
