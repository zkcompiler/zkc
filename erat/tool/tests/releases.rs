//! What is released, read by the command `erat`: each folder of `releases/` is whole, its theorems
//! are about an instance and a prover that the cases have too, and from its items the command makes
//! and verifies the proofs that the cases have there, and gives each verdict that they have and
//! that of each example, of the release of the cases too. The folder stands beside this workspace,
//! so these tests are not among those that are run on copies of the workspace with a mistake.

use erat_cases::command::{Files, Of, as_in_lean, ran};
use erat_cases::{Instance, file, instances, place, unhex, verdicts};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::Command;

fn erat(words: &[&str]) -> (i32, String) {
    ran(Command::new(env!("CARGO_BIN_EXE_erat")).args(words))
}

/// The folder of each release, with the text of its theorems.
fn releases() -> Vec<(String, String)> {
    let folders = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../releases");
    let read = |one: std::io::Result<fs::DirEntry>| {
        let folder = one.expect("a release").path();
        let theorems = fs::read_to_string(folder.join("theorems.txt")).expect("the theorems");
        (folder.to_str().expect("a path of text").into(), theorems)
    };
    let folders = fs::read_dir(folders).expect("the releases");
    let releases: Vec<_> = folders.map(read).collect();
    assert!(!releases.is_empty(), "no release");
    releases
}

/// A line of a list of theorems, with the scheme alone in the place of the name.
fn of_scheme(line: &str) -> Vec<&str> {
    let mut words: Vec<_> = line.split(' ').collect();
    words[1] = words[1].split('.').nth(1).expect("the name of a scheme");
    words
}

/// What the command says of a claim and a proof at the verdict of Lean. Where there is none, the
/// claim is refused.
fn at_verdict(instance: &str, accepted: Option<bool>) -> (i32, String) {
    match accepted {
        Some(true) => (0, format!("accepted\ninstance {instance}\n")),
        Some(false) => (1, "rejected\n".into()),
        None => (2, "refused: the claim is no value of its type\n".into()),
    }
}

/// Each theorem of a release names an instance and a prover that the cases have of its scheme. Lean
/// writes the cases from the code of the schemes, and what the schemes publish is among them.
#[test]
fn each_release_is_of_an_instance_of_the_cases() {
    let cases = file("release/theorems.txt");
    let cases: BTreeSet<_> = cases.lines().map(of_scheme).collect();
    for (folder, theorems) in releases() {
        for line in theorems.lines() {
            assert!(cases.contains(&of_scheme(line)), "{folder}: {line}");
        }
    }
}

/// Each theorem of a release leads to an instance that is served, and each item is reached so.
/// Each instance has a theorem of soundness.
#[test]
fn each_release_is_whole() {
    for (folder, theorems) in releases() {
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

/// With each prover that a theorem names the command does what Lean does at the claims that the
/// cases have of the instance, and a proof of one of them is accepted.
#[test]
fn each_release_proves_and_verifies() {
    let cases = instances();
    for (folder, theorems) in releases() {
        let mut provers = 0;
        for line in theorems.lines() {
            let ["complete", _, instance, prover] = line.split(' ').collect::<Vec<_>>()[..] else {
                continue;
            };
            let named = |case: &&Instance| case.digest == instance && case.prover == prover;
            let tried: Vec<_> = cases.iter().filter(named).collect();
            for case in &tried {
                let files = Files::new(env!("CARGO_TARGET_TMPDIR"), "released");
                as_in_lean(erat, &folder, &files, case);
            }
            assert!(tried.iter().any(|case| case.accepted), "{folder}: {line}");
            provers += 1;
        }
        assert!(provers > 0, "{folder}: no theorem of completeness");
    }
}

/// At each instance that a theorem names the command gives the verdict of Lean on each claim and
/// proof that the cases have there. One is accepted, one is rejected, and of one the claim is no
/// value. A prover may give no proof of a false claim, so a rejected one is not asked among those
/// that provers give.
#[test]
fn each_release_has_the_verdicts_of_lean() {
    let cases = verdicts();
    for (folder, theorems) in releases() {
        let instances: BTreeSet<_> = theorems.lines().map(|line| of_scheme(line)[2]).collect();
        let files = Files::new(env!("CARGO_TARGET_TMPDIR"), "judged");
        for instance in instances {
            let mut verdicts = BTreeSet::new();
            for (place, case) in cases.iter().enumerate() {
                if case.digest != instance {
                    continue;
                }
                let of = Of {
                    release: &folder,
                    instance,
                    claim: &files.with("claim", &case.claim),
                    proof: &files.with("proof", &case.proof),
                };
                let said = at_verdict(instance, case.accepted);
                assert_eq!(erat(&of.verify()), said, "{folder}: verdict {place}");
                verdicts.insert(case.accepted);
            }
            assert_eq!(verdicts.len(), 3, "{folder}: {instance}: {verdicts:?}");
        }
    }
}

/// The command gives the verdict of each example of a release, and of the release of the cases: a
/// claim that is no value has none. A line is a word and what it says, and the verdict stands after
/// the claim and the proof.
#[test]
fn each_example_has_its_verdict() {
    let cases = place("release").to_str().expect("a path of text").into();
    let released = releases().into_iter().map(|(folder, _)| folder);
    for folder in released.chain([cases]) {
        let examples = Path::new(&folder).join("examples.txt");
        let examples = fs::read_to_string(examples).expect("the examples");
        let files = Files::new(env!("CARGO_TARGET_TMPDIR"), "examples");
        let (claim, proof) = (files.at("claim"), files.at("proof"));
        let (mut instance, mut example, mut accepted) = ("", "", 0);
        for line in examples.lines() {
            match line.split_once(' ').expect("a word and what it says") {
                ("instance", digest) => instance = digest,
                ("example", name) => example = name,
                (word @ ("claim" | "proof"), bytes) => {
                    files.with(word, &unhex(bytes));
                }
                ("verdict", verdict) => {
                    let of = Of {
                        release: &folder,
                        instance,
                        claim: &claim,
                        proof: &proof,
                    };
                    let verdict = match verdict {
                        "accepted" => Some(true),
                        "rejected" => Some(false),
                        "none" => None,
                        other => panic!("{folder}: {example}: no such verdict: {other}"),
                    };
                    let said = at_verdict(instance, verdict);
                    assert_eq!(erat(&of.verify()), said, "{folder}: {example}");
                    accepted += usize::from(verdict == Some(true));
                }
                _ => {}
            }
        }
        assert!(accepted > 0, "{folder}: no example is accepted");
    }
}
