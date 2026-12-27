//! What is released, read by the command `erat`: each folder of `releases/` is whole, its theorems
//! are about an instance and a prover that the cases have too, and at its instance a proof is made
//! from files and accepted. The verifier rejects that proof for a claim that has no witness, and
//! without its last byte. The folder stands beside this workspace, so these tests are not among
//! those that are run on copies of the workspace with a mistake.

use erat_cases::command::{Files, Of, ran};
use erat_cases::file;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn erat(words: &[&str]) -> (i32, String) {
    ran(Command::new(env!("CARGO_BIN_EXE_erat")).args(words))
}

/// The folder of the releases.
fn releases() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../releases")
}

/// What is tried at the instance of a release: a claim with some witnesses of it, and a claim with
/// none.
struct Tried {
    release: &'static str,
    claim: Vec<u8>,
    witnesses: Vec<Vec<u8>>,
    wrong: Vec<u8>,
}

impl Tried {
    /// The folder of the release, and the text of its theorems.
    fn read(&self) -> (String, String) {
        let folder = releases().join(self.release);
        let theorems = fs::read_to_string(folder.join("theorems.txt")).expect("the theorems");
        let folder = folder.to_str().expect("a path of text");
        (folder.into(), theorems)
    }
}

/// An element of the field in 32 bytes, the low byte first.
fn element(low: u8) -> Vec<u8> {
    let mut bytes = vec![0; 32];
    bytes[0] = low;
    bytes
}

/// Every release, in the order of the names.
fn tried() -> [Tried; 3] {
    [
        // Two bases and their products with the witness, 5. In the wrong claim the ratios differ.
        Tried {
            release: "equal-ratio-line",
            claim: [2, 3, 10, 15].map(element).concat(),
            witnesses: vec![element(5)],
            wrong: [2, 3, 10, 16].map(element).concat(),
        },
        // A Boolean, and four naturals, each of them zero. The verifier accepts the false claim
        // where the natural that it draws below 2 ^ 128 is zero.
        Tried {
            release: "opened-entry",
            claim: vec![1],
            witnesses: vec![vec![0; 4]],
            wrong: vec![0],
        },
        // A Boolean, and the value that the prover says in each round. The verifier accepts the
        // false claim where a challenge is that value, which it is with none of these.
        Tried {
            release: "repeated-round",
            claim: vec![1],
            witnesses: (0..8).map(|said| vec![said]).collect(),
            wrong: vec![0],
        },
    ]
}

/// No release is left out, and none is there that nothing is tried at.
#[test]
fn the_releases_are_these() {
    let found = fs::read_dir(releases()).expect("the releases");
    let name = |one: std::io::Result<fs::DirEntry>| one.expect("a release").file_name();
    let mut names: Vec<_> = found.map(name).collect();
    names.sort();
    assert_eq!(names, tried().map(|tried| tried.release));
}

/// A line of a list of theorems, with the scheme alone in the place of the name.
fn of_scheme(line: &str) -> Vec<&str> {
    let mut words: Vec<_> = line.split(' ').collect();
    words[1] = words[1].split('.').nth(1).expect("the name of a scheme");
    words
}

/// Each theorem of a release names an instance and a prover that the cases have of its scheme. Lean
/// writes the cases from the code of the schemes, and what the schemes publish is among them.
#[test]
fn each_release_is_of_an_instance_of_the_cases() {
    let cases = file("release/theorems.txt");
    let cases: BTreeSet<_> = cases.lines().map(of_scheme).collect();
    for tried in tried() {
        let (folder, theorems) = tried.read();
        for line in theorems.lines() {
            assert!(cases.contains(&of_scheme(line)), "{folder}: {line}");
        }
    }
}

/// Each theorem of a release leads to an instance that is served, and each item is reached so.
/// Each instance has a theorem of soundness.
#[test]
fn each_release_is_whole() {
    for tried in tried() {
        let (folder, theorems) = tried.read();
        let (code, said) = erat(&["check", "--release", &folder]);
        assert!(code == 0 && said.starts_with("whole\n"), "{folder}: {said}");
        assert!(
            said.ends_with(&format!(":\n{theorems}")),
            "{folder}: {said}"
        );
        assert!(
            !said.contains("no theorem of soundness"),
            "{folder}: {said}"
        );
    }
}

/// The command makes a proof with each prover that a theorem names, and the verifier accepts it. It
/// rejects the proof for a claim with no witness, and the proof without its last byte.
#[test]
fn each_release_proves_and_verifies() {
    for tried in tried() {
        let (folder, theorems) = tried.read();
        let files = Files::new(env!("CARGO_TARGET_TMPDIR"), tried.release);
        let claim = files.with("claim", &tried.claim);
        let wrong = files.with("wrong", &tried.wrong);
        let lines = theorems.lines().map(|line| line.split(' ').collect());
        let lines: Vec<Vec<_>> = lines.collect();
        let instances: BTreeSet<_> = lines.iter().map(|line| line[2]).collect();
        assert_eq!(
            instances.len(),
            1,
            "{folder}: the claims are of one instance"
        );
        let mut proved = 0;
        for line in lines {
            let ["complete", _, instance, prover] = line[..] else {
                continue;
            };
            for (place, witness) in tried.witnesses.iter().enumerate() {
                let witness = files.with("witness", witness);
                let of = Of {
                    release: &folder,
                    instance,
                    claim: &claim,
                    proof: &files.at(&format!("proof {place}")),
                };
                let (code, said) = erat(&of.prove(prover, &witness));
                assert_eq!(code, 0, "{folder}: {said}");
                let (code, said) = erat(&of.verify());
                assert_eq!(code, 0, "{folder}: {said}");
                let bytes = fs::read(of.proof).expect("a proof");
                let cut = &files.with("cut", &bytes[..bytes.len() - 1]);
                for not_so in [
                    Of {
                        claim: &wrong,
                        ..of
                    },
                    Of { proof: cut, ..of },
                ] {
                    let verdict = erat(&not_so.verify());
                    assert_eq!(verdict, (1, "rejected\n".into()), "{folder}: {place}");
                }
                proved += 1;
            }
        }
        assert!(proved > 0, "{folder}: no theorem of completeness");
    }
}
