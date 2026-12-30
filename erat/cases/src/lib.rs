//! What the tests of the crates beside this one share.
//!
//! The first part of it is the cases that Lean writes. Their files stand beside this source, but
//! for the examples of a release, which stand in its folder beside this workspace. Here are those
//! of the reader and of the instances, whose lines `QuodSchemesTests.Support.ReaderCases` and
//! `QuodSchemesTests.Support.ReleaseCases` describe in Lean, and in `runs` those of the
//! interpreter. A file that is not as Lean writes it fails the test that reads it.
//!
//! The second part is what tests make for what the cases do not hold: programs and uses of units in
//! `build`, releases in `release`, and in `command` runs of a command on the files of a test.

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

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// Where a file or a folder of the cases stands.
pub fn place(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(name)
}

/// The text of a file.
pub fn text(path: impl AsRef<Path>) -> String {
    let path = path.as_ref();
    std::fs::read_to_string(path).unwrap_or_else(|why| panic!("{}: {why}", path.display()))
}

/// The text of a file of cases.
pub fn file(name: &str) -> String {
    text(place(name))
}

/// Bytes as hexadecimal digits, and a dash for none.
pub fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".into();
    }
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
pub struct TreeCase {
    /// Its name in the file.
    pub name: String,
    /// Its canonical bytes.
    pub bytes: Vec<u8>,
    /// Its digest, as hexadecimal digits.
    pub digest: String,
    /// The words of its tree.
    pub words: TreeWords,
}

/// What Lean says of the words of a tree.
pub enum TreeWords {
    /// The words, one space between two.
    InFull(String),
    /// The SHA-256 of the words, where they are long.
    Sha256(String),
}

/// The programs of `tree.txt`.
pub fn programs() -> Vec<TreeCase> {
    let text = file("tree.txt");
    let lines: Vec<(&str, &str)> = text
        .lines()
        .map(|line| line.split_once(' ').expect("a word and its value"))
        .collect();
    let programs: Vec<TreeCase> = lines
        .chunks(4)
        .map(|lines| match lines {
            [
                ("program", name),
                ("bytes", bytes),
                ("digest", digest),
                (kind, words),
            ] => TreeCase {
                name: (*name).into(),
                bytes: unhex(bytes),
                digest: (*digest).into(),
                words: match *kind {
                    "words" => TreeWords::InFull((*words).into()),
                    "sha256" => TreeWords::Sha256((*words).into()),
                    other => panic!("{name}: no words but `{other}`"),
                },
            },
            _ => panic!("not a program: {lines:?}"),
        })
        .collect();
    assert!(!programs.is_empty(), "no program");
    programs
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

/// The folders of the releases: each that stands beside this workspace, by its name, and then
/// `release` of the cases, which has the instances that are tried and in none of the others.
pub fn releases() -> Vec<String> {
    let beside = place("../../releases");
    let folders = std::fs::read_dir(&beside);
    let folders = folders.unwrap_or_else(|why| panic!("{}: {why}", beside.display()));
    let mut folders: Vec<_> = folders.map(|one| one.expect("a folder").path()).collect();
    folders.sort();
    folders.push(place("release"));
    let text = |folder: PathBuf| folder.into_os_string().into_string();
    let folders = folders.into_iter().map(text);
    folders.collect::<Result<_, _>>().expect("paths of text")
}

/// The lines of a file of all the releases, each once: those of `items.txt` are the items of every
/// instance that is tried.
pub fn of_releases(name: &str) -> String {
    let texts = releases().into_iter();
    let texts: Vec<_> = texts.map(|one| text(format!("{one}/{name}"))).collect();
    let lines: BTreeSet<_> = texts.iter().flat_map(|text| text.lines()).collect();
    lines.into_iter().map(|line| format!("{line}\n")).collect()
}

/// Bytes given as a claim and as a proof at an instance.
pub struct VerdictCase {
    /// The digest of the instance, as a statement in Lean has it.
    pub digest: String,
    /// The bytes that are given as a claim.
    pub claim: Vec<u8>,
    /// The bytes that are given as a proof.
    pub proof: Vec<u8>,
    /// Whether the verdict of the instance in Lean is an acceptance. None where there is no
    /// verdict.
    pub accepted: Option<bool>,
}

impl VerdictCase {
    fn new([digest, claim, proof, verdict]: [String; 4]) -> Self {
        Self {
            digest,
            claim: unhex(&claim),
            proof: unhex(&proof),
            accepted: match &*verdict {
                "accepted" => Some(true),
                "rejected" => Some(false),
                "none" => None,
                other => panic!("no verdict but `{other}`"),
            },
        }
    }
}

/// An instance that is tried with its examples, as `examples.txt` of a release has them.
pub struct ExamplesCase {
    /// The folder of the release.
    pub release: String,
    /// The digest of the instance.
    pub digest: String,
    /// The tag of its runs.
    pub tag: String,
    /// The examples by their names.
    pub examples: BTreeMap<String, VerdictCase>,
}

/// The instances that are tried, each with its examples.
pub fn examples() -> Vec<ExamplesCase> {
    let mut found: Vec<ExamplesCase> = vec![];
    for release in releases() {
        let text = text(format!("{release}/examples.txt"));
        let mut lines = text
            .lines()
            .map(|line| line.split_once(' ').expect("a word"));
        while let Some((word, said)) = lines.next() {
            let mut next = |word: &str| -> String {
                let line = lines.find(|(first, _)| *first == word);
                line.unwrap_or_else(|| panic!("{release}: no {word}"))
                    .1
                    .into()
            };
            match (word, found.last_mut()) {
                ("instance", _) => found.push(ExamplesCase {
                    release: release.clone(),
                    digest: said.into(),
                    tag: next("tag"),
                    examples: BTreeMap::new(),
                }),
                ("example", Some(at)) => {
                    let [claim, proof, verdict] = ["claim", "proof", "verdict"].map(next);
                    let case = VerdictCase::new([at.digest.clone(), claim, proof, verdict]);
                    at.examples.insert(said.into(), case);
                }
                _ => {}
            }
        }
    }
    found
}

/// Verdicts at the instances that are tried: those of the examples, and those of `verdicts.txt`.
pub fn verdicts() -> Vec<VerdictCase> {
    let examples = examples().into_iter();
    let examples = examples.flat_map(|at| at.examples.into_values());
    let others = cases("verdicts.txt", ["instance", "claim", "proof", "verdict"]);
    examples
        .chain(others.into_iter().map(VerdictCase::new))
        .collect()
}

/// An example whose proof is that of a prover in Lean, as `instances.txt` has it.
pub struct InstanceCase {
    /// The folder of the release that has the instance.
    pub release: String,
    /// The digest of the instance, as a statement in Lean has it.
    pub digest: String,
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

/// Claims at the instances that are tried, with the proofs that the provers give of them.
pub fn instances() -> Vec<InstanceCase> {
    let mut tried: BTreeMap<_, _> = examples()
        .into_iter()
        .map(|at| (at.digest.clone(), at))
        .collect();
    let names = ["instance", "example", "prover", "witness", "samples"];
    let instance = |[digest, name, prover, witness, samples]: [String; 5]| {
        let at = tried.get_mut(&digest).expect("the examples of an instance");
        let example = at.examples.remove(&name).expect("an example");
        InstanceCase {
            release: at.release.clone(),
            digest,
            prover,
            claim: example.claim,
            witness: unhex(&witness),
            samples: samples.parse().expect("a Boolean"),
            proof: example.proof,
            accepted: example.accepted.expect("a verdict"),
        }
    };
    cases("instances.txt", names)
        .into_iter()
        .map(instance)
        .collect()
}

/// A record of a deployment, as `deployments.txt` has it.
pub struct RecordCase {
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
pub fn records() -> Vec<RecordCase> {
    let names = ["deployment", "bytes", "closed", "answered", "words"];
    let deployment = |[name, bytes, closed, answered, words]: [String; 5]| RecordCase {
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
pub struct InterfaceCase {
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
pub fn interfaces() -> Vec<InterfaceCase> {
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
        InterfaceCase {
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
pub struct OperationCase {
    /// Its name in the file.
    pub name: String,
    /// Its stored bytes.
    pub bytes: Vec<u8>,
    /// Whether it shows that the hash that is known answers the operation wherever it is asked, as
    /// Lean says.
    pub answered: bool,
}

/// The declarations of operations.
pub fn operations() -> Vec<OperationCase> {
    let names = ["operation", "bytes", "answered"];
    let declared = |[name, bytes, answered]: [String; 3]| OperationCase {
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
pub struct DamagedCase {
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
pub fn damaged() -> Vec<DamagedCase> {
    let whole: BTreeMap<String, Vec<u8>> = programs()
        .into_iter()
        .map(|program| (program.name, program.bytes))
        .collect();
    let mut found: Vec<DamagedCase> = vec![];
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
        found.push(DamagedCase {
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
