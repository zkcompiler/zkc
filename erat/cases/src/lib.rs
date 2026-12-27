//! The cases that Lean writes, read for the tests of the crates beside this one.
//!
//! The files stand beside this source. Here are those of the reader, whose lines
//! `QuodSchemesTests.Support.ReaderCases` describes in Lean, and in `runs` those of the
//! interpreter. A file that is not as Lean writes it fails the test that reads it.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

#[cfg(feature = "runs")]
pub mod build;
#[cfg(feature = "runs")]
pub mod command;
#[cfg(feature = "runs")]
pub mod release;
#[cfg(feature = "runs")]
pub mod runs;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// Where a file or a folder of the cases stands.
pub fn place(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(name)
}

/// The text of a file of cases.
pub fn file(name: &str) -> String {
    let path = place(name);
    std::fs::read_to_string(&path).unwrap_or_else(|why| panic!("{}: {why}", path.display()))
}

/// Bytes as hexadecimal digits.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The bytes of hexadecimal digits, and none for a dash.
pub fn unhex(text: &str) -> Vec<u8> {
    if text == "-" {
        return vec![];
    }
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

/// A claim at an instance of a scheme with the proof that a prover gives of it in Lean, as
/// `instances.txt` has it.
pub struct Instance {
    /// The digest of the instance, as a statement in Lean has it.
    pub digest: String,
    /// The tag of a run of the instance.
    pub tag: String,
    /// The digest of the prover.
    pub prover: String,
    /// The format of the claim.
    pub claim: Vec<u8>,
    /// The format of a witness.
    pub witness: Vec<u8>,
    /// Whether the prover samples, so that it gives another proof at each run.
    pub samples: bool,
    /// The proof.
    pub proof: Vec<u8>,
    /// Whether the verifier accepts it in Lean.
    pub accepted: bool,
}

/// The cases of a file, each of as many lines as there are names: what stands after the names.
fn cases<const N: usize>(name: &str, names: [&str; N]) -> Vec<[String; N]> {
    let text = file(name);
    let lines: Vec<&str> = text.lines().collect();
    let (cases, []) = lines.as_chunks::<N>() else {
        panic!("{name}: a piece of a case");
    };
    let value = |line: &str, kind: &str| match line.split_once(' ') {
        Some((found, value)) if found == kind => value.into(),
        _ => panic!("{name}: no {kind}: {line}"),
    };
    let case = |lines: &[&str; N]| std::array::from_fn(|at| value(lines[at], names[at]));
    assert!(!cases.is_empty(), "{name}: no case");
    cases.iter().map(case).collect()
}

/// Claims at the instances of the release that stands in the folder `release`.
pub fn instances() -> Vec<Instance> {
    let names = [
        "instance", "tag", "prover", "claim", "witness", "samples", "proof", "accepted",
    ];
    let truth = |text: String| text.parse().expect("a Boolean");
    let instance = |case: [String; 8]| {
        let [digest, tag, prover, of_a_claim @ ..] = case;
        let [claim, witness, samples, proof, accepted] = of_a_claim;
        Instance {
            digest,
            tag,
            prover,
            claim: unhex(&claim),
            witness: unhex(&witness),
            samples: truth(samples),
            proof: unhex(&proof),
            accepted: truth(accepted),
        }
    };
    cases("instances.txt", names)
        .into_iter()
        .map(instance)
        .collect()
}

/// Bytes given as a claim and as a proof at an instance, as `verdicts.txt` has them.
pub struct Judged {
    /// The digest of the instance.
    pub digest: String,
    /// The bytes that are given as a claim.
    pub claim: Vec<u8>,
    /// The bytes that are given as a proof.
    pub proof: Vec<u8>,
    /// Whether the verdict of the instance in Lean is an acceptance. None where there is no
    /// verdict.
    pub accepted: Option<bool>,
}

/// Verdicts at the instances of the release that stands in the folder `release`.
pub fn verdicts() -> Vec<Judged> {
    let judged = |[digest, claim, proof, verdict]: [String; 4]| Judged {
        digest,
        claim: unhex(&claim),
        proof: unhex(&proof),
        accepted: match verdict.as_str() {
            "accepted" => Some(true),
            "rejected" => Some(false),
            "none" => None,
            other => panic!("no verdict but `{other}`"),
        },
    };
    cases("verdicts.txt", ["instance", "claim", "proof", "verdict"])
        .into_iter()
        .map(judged)
        .collect()
}

/// A record of a deployment, as `deployments.txt` has it.
pub struct Deployment {
    /// Its name in the file.
    pub name: String,
    /// Its stored bytes.
    pub bytes: Vec<u8>,
    /// Whether Lean closes it at the records of the library.
    pub closed: bool,
    /// Whether the functions that it names answer all that its units declare, as Lean says.
    pub answered: bool,
    /// The words of the record.
    pub words: String,
}

/// The records of deployments.
pub fn deployments() -> Vec<Deployment> {
    let names = ["deployment", "bytes", "closed", "answered", "words"];
    let deployment = |[name, bytes, closed, answered, words]: [String; 5]| Deployment {
        name,
        bytes: unhex(&bytes),
        closed: closed.parse().expect("a Boolean"),
        answered: answered.parse().expect("a Boolean"),
        words,
    };
    cases("deployments.txt", names)
        .into_iter()
        .map(deployment)
        .collect()
}

/// A program of the parameters of a verifier or of a prover, as `interfaces.txt` has it, with what
/// Lean says of it. It asks nothing, or a hash alone.
pub struct Asking {
    /// Its name in the file: what it is, a point, and the name of its interface.
    pub name: String,
    /// The deployment at which it is asked, by the name of its record in `deployments.txt`.
    pub deployment: String,
    /// Its canonical bytes.
    pub bytes: Vec<u8>,
    /// Whether the check of code takes it.
    pub checked: bool,
    /// Whether the model of the deployment answers every operation that it may ask.
    pub covered: bool,
    /// Whether none of them is of an interaction.
    pub alone: bool,
    /// Whether the deployment carries it as its verifier.
    pub carried: bool,
}

/// The programs that may ask one thing or another.
pub fn interfaces() -> Vec<Asking> {
    let names = [
        "program",
        "deployment",
        "bytes",
        "checked",
        "covered",
        "alone",
        "carried",
    ];
    let truth = |text: String| text.parse().expect("a Boolean");
    let asking = |of: [String; 7]| {
        let [name, deployment, bytes, checked, covered, alone, carried] = of;
        Asking {
            name,
            deployment,
            bytes: unhex(&bytes),
            checked: truth(checked),
            covered: truth(covered),
            alone: truth(alone),
            carried: truth(carried),
        }
    };
    let cases = cases("interfaces.txt", names);
    cases.into_iter().map(asking).collect()
}

/// The declaration of an operation, as `answers.txt` has it.
pub struct Declared {
    /// Its name in the file.
    pub name: String,
    /// Its stored bytes.
    pub bytes: Vec<u8>,
    /// Whether it shows that the hash that is known answers the operation wherever it is asked, as
    /// Lean says.
    pub answered: bool,
}

/// The declarations of operations.
pub fn declared() -> Vec<Declared> {
    let names = ["operation", "bytes", "answered"];
    let declared = |[name, bytes, answered]: [String; 3]| Declared {
        name,
        bytes: unhex(&bytes),
        answered: answered.parse().expect("a Boolean"),
    };
    cases("answers.txt", names)
        .into_iter()
        .map(declared)
        .collect()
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
