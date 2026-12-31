//! The command `erat`, run as a program of its own on the releases and on that of the cases: proofs
//! made and verified, an instance shown, a release checked, and what each command refuses.

use erat_cases::build::{compute, empty, literal, program, rows, size, tuple};
use erat_cases::command::{Files, Of, ran};
use erat_cases::release::{Items, instance};
use erat_cases::{
    InstanceCase, file, instances, interfaces, of_releases, records, releases, text, unhex,
};
use erat_code::{Atom, Bytes, Carrier, InstanceRecord, Key, Resolved, Ty, decode};
use num_bigint::BigUint;
use std::fs;
use std::process::Command;

fn erat(words: &[&str]) -> (i32, String) {
    ran(Command::new(env!("CARGO_BIN_EXE_erat")).args(words))
}

fn files(test: &str) -> Files {
    Files::new(env!("CARGO_TARGET_TMPDIR"), test)
}

/// A claim at an instance, with a proof that is accepted.
fn one() -> InstanceCase {
    let mut instances = instances().into_iter();
    instances.find(|case| case.accepted).expect("a proof")
}

/// A claim at an instance of a scheme, with a proof that is accepted. The name of a scheme is a
/// part of the names of its theorems.
fn one_of(scheme: &str) -> InstanceCase {
    let theorems = of_releases("theorems.txt");
    let named = |line: &&str| line.split([' ', '.']).any(|part| part == scheme);
    let named: Vec<_> = theorems.lines().filter(named).collect();
    let mut instances = instances().into_iter().filter(|case| case.accepted);
    let of_it = instances.find(|case| named.iter().any(|line| line.contains(&case.digest)));
    of_it.expect("a proof")
}

/// The line under which the theorems of a release are told.
const NAMED: &str = "theorems that the release names, not looked up in Lean:";

/// What is said of a release that is whole: what a theorem asks of an instance beside.
const WHOLE: &str = "\
whole
not asked here of an instance, which may accept anything where one of these does not hold:
- that the programs are code which Lean's check takes;
- that the deployment carries the verifier: that it is what the line makes of some programs, with
  the purpose, the format and the checks of the commitments that the deployment names;
- that Lean's library has the units, each for its part, at its arguments and with its meaning, and
  that they declare what the release says;
- that what the units declare is one vocabulary with the kinds of messages, where each kind gives
  the function that reads it the static arguments that it takes and has the types that it has there,
  all of them declared and well formed over its own numbers and types, an answer that has a value,
  and no handle, and that Lean's library gives it a model;
- that each run of the verifier ends with an acceptance or a rejection.";

/// Make the proof of a case from files on the release that has its instance, and verify it. The
/// verdict is that of Lean, and the proof is the one that Lean has, but where the prover samples.
/// One with a byte more or a byte less is rejected; where the prover says nothing, none has a byte
/// less. A proof that the verifier rejects is not given out.
fn as_in_lean(files: &Files, case: &InstanceCase) {
    let InstanceCase {
        release,
        digest,
        prover,
        ..
    } = case;
    let (claim, proof) = (files.with("claim", &case.claim), files.at("proof"));
    let of = Of {
        release,
        instance: digest,
        claim: &claim,
        proof: &proof,
    };
    let verdict = |bytes: &[u8]| {
        let given = files.with("given", bytes);
        erat(
            &Of {
                proof: &given,
                ..of
            }
            .verify(),
        )
    };
    let made = erat(&of.prove(prover, &files.with("witness", &case.witness)));
    let rejected = (1, "rejected\n".into());
    if case.accepted {
        let proved = format!("proved\ninstance {digest}\nprover {prover}\n");
        assert_eq!(made, (0, proved), "{release}");
        let accepted = (0, format!("accepted\ninstance {digest}\n"));
        assert_eq!(erat(&of.verify()), accepted, "{release}");
        assert_eq!(verdict(&case.proof), accepted, "{release}");
        let made = fs::read(&proof).expect("a proof");
        assert_eq!(made == case.proof, !case.samples, "{release}: {digest}");
        assert_eq!(verdict(&[&made[..], &[0]].concat()), rejected, "{release}");
        if let [less @ .., _] = &made[..] {
            assert_eq!(verdict(less), rejected, "{release}");
        }
    } else {
        assert_eq!(made, rejected, "{release}");
        assert_eq!(verdict(&case.proof), rejected, "{release}");
        assert!(!fs::exists(&proof).expect("a folder"), "{release}");
    }
}

/// One call makes a proof from files and one verifies it, with the verdict that Lean has. Of each
/// prover that a theorem of a release names a proof is accepted.
#[test]
fn a_proof_is_made_and_verified_from_files() {
    let cases = instances();
    for case in &cases {
        as_in_lean(&files("made"), case);
    }
    let rejected = cases.iter().filter(|case| !case.accepted).count();
    assert!(rejected > 2, "{rejected}");
    let mut provers = 0;
    for line in of_releases("theorems.txt").lines() {
        if let ["complete", _, instance, prover] = line.split(' ').collect::<Vec<_>>()[..] {
            let mut of_it = cases.iter().filter(|case| case.digest == instance);
            let proved = of_it.any(|case| case.prover == prover && case.accepted);
            assert!(proved, "{line}");
            provers += 1;
        }
    }
    assert!(provers > 4, "{provers}");
}

/// An element of a claim is below the modulus that the instance names, the prime `2^255 - 19`, and
/// a scalar of a witness is below the order of the group that its instance names, `2^256 - 189`.
#[test]
fn an_element_at_the_modulus_is_no_value() {
    let (files, case) = (files("elements"), one_of("Table"));
    let mut modulus = [0xff; 32];
    modulus[0] = 0xed;
    modulus[31] = 0x7f;
    let mut below = modulus;
    below[0] = 0xec;
    // The place that is changed is that of the first element that is not the greatest one.
    let mut elements = case.claim.as_chunks::<32>().0.iter();
    let place = 32 * elements.position(|element| *element != below).expect("one");
    let changed = |element: [u8; 32]| {
        let (before, after) = (&case.claim[..place], &case.claim[place + 32..]);
        [before, &element, after].concat()
    };
    let proof = files.with("proof", &case.proof);
    let verify = |claim: &[u8]| {
        let of = Of {
            release: &case.release,
            instance: &case.digest,
            claim: &files.with("claim", claim),
            proof: &proof,
        };
        erat(&of.verify())
    };
    let accepted = format!("accepted\ninstance {}\n", case.digest);
    assert_eq!(verify(&case.claim), (0, accepted));
    assert_eq!(verify(&changed(below)), (1, "rejected\n".into()));
    let no_value = |of: &str| (2, format!("refused: the {of} is no value of its type\n"));
    assert_eq!(verify(&changed(modulus)), no_value("claim"));

    let case = one_of("EqualLogarithm");
    let mut order = [0xff; 32];
    order[0] = 0x43;
    let made = files.at("made");
    let of = Of {
        release: &case.release,
        instance: &case.digest,
        claim: &files.with("claim", &case.claim),
        proof: &made,
    };
    let witness = files.with("witness", &order);
    assert_eq!(erat(&of.prove(&case.prover, &witness)), no_value("witness"));
    assert!(!fs::exists(&made).expect("a folder"));
}

/// What is no verdict has a code of its own, and says why.
#[test]
fn a_refusal_is_no_verdict() {
    let (files, case) = (files("refused"), one());
    let claim = files.with("claim", &case.claim);
    let proof = files.with("proof", &case.proof);
    let of = Of {
        release: &case.release,
        instance: &case.digest,
        claim: &claim,
        proof: &proof,
    };
    let refused = |words: &[&str], why: &str| {
        let (code, said) = erat(words);
        let refused = said.starts_with(&format!("refused: {why}"));
        assert!(code == 2 && refused, "{words:?}: {said}");
    };
    let at = |instance: &str, why: &str| refused(&Of { instance, ..of }.verify(), why);

    let none = format!("0x{}", "00".repeat(32));
    at(&none, "the release has nothing with the digest 0x0000");
    at(&case.prover, "the item 0x");
    for digest in [&case.digest[2..], &case.digest.to_uppercase(), "0x", ""] {
        at(digest, "--instance is to be a digest");
    }
    let prove = of.prove("0x", &proof);
    refused(&prove, "--prover is to be a digest");
    let other = files.with("claim of another type", &[2]);
    let words = Of {
        claim: &other,
        ..of
    }
    .verify();
    refused(&words, "the claim is no value of its type\n");
    // What the verifier hashes is longer than the proof.
    let length = case.proof.len().to_string();
    let limited = [&of.verify()[..], &["--limit", &length]].concat();
    refused(&limited, "a value above the limit of the run\n");

    let usage = "the words are none of these commands\nerat verify ";
    let whole = of.verify();
    let more = |more: &[&str]| refused(&[&whole[..], more].concat(), usage);
    more(&["--claim", &claim]);
    more(&["--witness", &claim]);
    more(&["limit", "64"]);
    more(&["--limit", "64", "--limit", "64"]);
    more(&["more"]);
    more(&["--limit"]);
    for words in [
        &[][..],
        &["verified"],
        &["--release", &case.release],
        &["check"],
        &["check", "--release", &case.release, "--limit", "64"],
        &["show", "--release", &case.release],
        &["help", "verify"],
        &whole[..whole.len() - 1],
        &whole[..whole.len() - 2],
    ] {
        refused(words, usage);
    }
}

/// The commands are told, with their codes, with what a digest is trusted for, and with what no
/// theorem says. What no command asks is told in the words of `check`.
#[test]
fn the_commands_are_told() {
    let (code, said) = erat(&["help"]);
    assert_eq!(code, 0);
    let (_, unasked) = WHOLE.split_once(":\n").expect("a list");
    for told in [
        "erat verify ",
        "erat prove ",
        "erat show ",
        "erat check ",
        "statement of a theorem",
        "0 where a proof is accepted",
        "1 where a proof is\nrejected",
        "2 where nothing is decided",
        "3 where a file is not read",
        "the system gives no random bytes",
        "A theorem asks more of an instance than any command does",
        &format!("Not\nasked here is\n\n{unasked}\n\n"),
        "is run all the same, and may accept anything",
        "as Lean means it is compared on cases and not proved",
        "SHA-256 is as\ngood as the random function of a theorem is assumed",
        "does not say\nwhat a proof tells of it",
        "A prover is given the witness, which may be a secret key",
        "How long `prove` runs and what stands in its memory tell of the witness",
        "nor for a power by a secret scalar",
        "Run it where nobody else can measure the one or read\nthe other",
    ] {
        assert!(said.contains(told), "{said}");
    }
}

/// A prover is given the witness: the command runs the one that its caller names, and no other.
#[test]
fn a_prover_is_named_by_its_digest() {
    let (files, case) = (files("prover"), one());
    let claim = files.with("claim", &case.claim);
    let (proof, witness) = (files.at("proof"), files.with("witness", &case.witness));
    let release = &case.release;
    let of = Of {
        release,
        instance: &case.digest,
        claim: &claim,
        proof: &proof,
    };
    let refused = |prover: &str, witness: &str, why: &str| {
        let (code, said) = erat(&of.prove(prover, witness));
        assert!(code == 2 && said.contains(why), "{said}");
    };
    // The record of the instance names the verifier, which gives no proof.
    let (code, shown) = erat(&["show", "--release", release, "--instance", &case.digest]);
    assert_eq!(code, 0, "{shown}");
    let mut lines = shown.lines();
    let verifier = lines.find_map(|line| line.strip_prefix("verifier "));
    let verifier = verifier.expect("a verifier");
    refused(
        verifier,
        &witness,
        "is no verifier or prover of the instance",
    );
    refused(&case.digest, &witness, "refused: the item 0x");
    let empty = files.with("nothing", &[]);
    refused(&case.prover, &empty, "the witness is no value of its type");
    assert!(!fs::exists(&proof).expect("a folder"));
}

/// A file that is not there is neither a verdict nor a refusal.
#[test]
fn a_file_that_is_not_there_is_a_failure() {
    let (files, case) = (files("failed"), one());
    let claim = files.with("claim", &case.claim);
    let proof = files.with("proof", &case.proof);
    let (none, nowhere) = (files.at("none"), files.at("none/items.txt"));
    let new = files.at("new");
    let of = Of {
        release: &case.release,
        instance: &case.digest,
        claim: &claim,
        proof: &proof,
    };
    for (words, file) in [
        (Of { claim: &none, ..of }.verify(), &none),
        (Of { proof: &none, ..of }.verify(), &none),
        (Of { proof: &new, ..of }.prove(&case.prover, &none), &none),
        (
            Of {
                release: &none,
                ..of
            }
            .verify(),
            &nowhere,
        ),
    ] {
        let (code, said) = erat(&words);
        let failed = format!("failed: the file {file:?} is not read: ");
        assert!(code == 3 && said.starts_with(&failed), "{words:?}: {said}");
    }
}

/// A release is whole where each theorem leads to an instance that is served, each to a prover of
/// it, and every item is reached so. Those that are given out are whole, and have a theorem of
/// soundness of each instance.
#[test]
fn a_release_is_checked_whole() {
    for release in releases() {
        let theorems = text(format!("{release}/theorems.txt"));
        let whole = format!("{WHOLE}\n{NAMED}\n{theorems}");
        let checked = erat(&["check", "--release", &release]);
        assert_eq!(checked, (0, whole), "{release}");
    }

    let files = files("checked");
    let [items, theorems] = ["release/items.txt", "release/theorems.txt"].map(file);
    let checked = |items: &str, theorems: &str| {
        let folder = files.release("release", items, theorems);
        erat(&["check", "--release", &folder])
    };

    // Each item left out, changed, and cut.
    let lines: Vec<&str> = items.lines().collect();
    let without = |place: usize, instead: &str| {
        let mut lines = lines.clone();
        lines[place] = instead;
        lines.retain(|line| !line.is_empty());
        lines.join("\n") + "\n"
    };
    let refused = |items: &str, theorems: &str, why: &str| {
        let (code, said) = checked(items, theorems);
        let refused = said.starts_with(&format!("refused: {why}"));
        assert!(code == 2 && refused, "{said}");
    };
    for (place, line) in lines.iter().enumerate() {
        let missing = "the release has nothing with the digest 0x";
        refused(&without(place, ""), &theorems, missing);
        let last = if line.ends_with('0') { "1" } else { "0" };
        let turned = [&line[..line.len() - 1], last].concat();
        for changed in [&*turned, &line[..line.len() - 2]] {
            refused(&without(place, changed), &theorems, missing);
        }
        let what = format!("the line {} of items.txt is no such line\n", place + 1);
        refused(&without(place, &line[1..]), &theorems, &what);
    }

    // An item that nothing leads to: one more, as a definition or as what a unit declares, and
    // those of the prover where no theorem names it.
    let unused = "no theorem of the release leads to 0x";
    for more in ["0000", "00050000000000000000"] {
        refused(&format!("{items}{more}\n"), &theorems, unused);
    }
    let mut sound = theorems.lines().filter(|line| line.starts_with("sound"));
    let sound = sound.next().expect("a theorem");
    refused(&items, sound, unused);

    let [_, name, digest] = sound.split(' ').collect::<Vec<_>>()[..] else {
        panic!("a theorem of soundness");
    };
    let no_line = "the line 1 of theorems.txt is no such line\n";
    refused(&items, &format!("proved {name} {digest}\n"), no_line);
    refused(&items, "", "the release names no theorem\n");
    // A prover that is no prover of the instance.
    let other = format!("complete {name} {digest} {digest}\n");
    refused(&items, &other, "the item 0x");
}

/// Of each instance that no theorem of a release says is sound this is told, by `check` and by
/// `show`. A theorem of soundness is of its own instance alone.
#[test]
fn an_instance_without_a_theorem_of_soundness_is_told() {
    let files = files("sound");
    let [items, theorems] = ["release/items.txt", "release/theorems.txt"].map(file);
    let of = |goal: &str| -> Vec<&str> {
        let lines = theorems.split_inclusive('\n');
        lines.filter(|line| line.starts_with(goal)).collect()
    };
    let digest = |line: &str| {
        line.split_whitespace()
            .nth(2)
            .expect("a digest")
            .to_string()
    };
    let (sound, complete) = (of("sound"), of("complete"));
    let mut digests: Vec<_> = sound.iter().map(|line| digest(line)).collect();
    digests.sort();
    assert!(
        digests.len() > 2 && complete.len() == digests.len(),
        "{theorems}"
    );
    for kept in [&[][..], &sound[..1], &sound[1..], &sound[..]] {
        let left: Vec<_> = kept.iter().map(|line| digest(line)).collect();
        let theorems = [&complete[..], kept].concat().concat();
        let folder = files.release("release", &items, &theorems);
        let mut missing = String::new();
        for digest in &digests {
            let told = format!("no theorem of soundness is named for {digest}\n");
            let (code, said) = erat(&["show", "--release", &folder, "--instance", digest]);
            assert_eq!(code, 0, "{said}");
            let named = left.contains(digest);
            assert_eq!(said.contains("no theorem of soundness"), !named, "{said}");
            if !named {
                assert!(said.contains(&told), "{said}");
                missing += &told;
            }
        }
        let whole = format!("{WHOLE}\n{missing}{NAMED}\n{theorems}");
        assert_eq!(erat(&["check", "--release", &folder]), (0, whole));
    }
}

/// A verifier from the cases that hashes the purpose of its line and accepts whatever it is given.
/// Lean says that its check takes the program, which may ask nothing but what is answered, at a
/// deployment that is closed and whose hash answers. And it says that the deployment does not carry
/// the program.
fn accepting() -> Resolved {
    let mut cases = interfaces().into_iter();
    let case = cases.find(|case| case.name == "verifier.purpose");
    let case = case.expect("a verifier");
    let leans = [case.checked, case.covered, case.alone, case.carried];
    assert_eq!(leans, [true, true, true, false]);
    let code = decode(&case.bytes).expect("a program");
    // The deployment is that of the instances that are made here.
    let mut records = records().into_iter();
    let at = records.find(|at| at.name == case.deployment);
    let at = at.expect("a deployment");
    assert!(at.closed && at.answered);
    let made = instance(&[], Items::default().whole(&code)).deployment;
    assert_eq!(decode(&at.bytes), Ok(made));
    code
}

/// It is not asked that the program of a verifier is well typed, nor that the deployment carries
/// it. One of which this is not so is run, and may accept whatever it is given: that everything
/// else that a theorem asks is so of it changes nothing. What `check` says of its release holds no
/// more.
#[test]
fn a_verifier_that_no_theorem_is_about_is_run() {
    let files = files("carried");
    let accept = || compute(empty(), tuple(&[]));
    let made = |statements| {
        let mut code = program(Ty::Bytes, 0, statements);
        code.code.signature.parameters = vec![Ty::Bytes, Ty::Bool, Ty::Bytes];
        code.code.signature.result = empty();
        code
    };
    // The empty tuple is no Boolean, and a line carries no verifier that hashes nothing.
    let wrong = made(vec![compute(Ty::Bool, tuple(&[])), accept()]);
    for code in [wrong, made(vec![accept()]), accepting()] {
        let mut items = Items::default();
        let record = instance(&[], items.program(&code, vec![]));
        let digest = items.instance(&record).to_string();
        let theorem = format!("sound a {digest}\n");
        let release = files.release("release", &items.text(), &theorem);
        let whole = format!("{WHOLE}\n{NAMED}\n{theorem}");
        assert_eq!(erat(&["check", "--release", &release]), (0, whole));
        let of = Of {
            release: &release,
            instance: &digest,
            claim: &files.with("claim", &[1]),
            proof: &files.with("proof", b"anything"),
        };
        let accepted = format!("accepted\ninstance {digest}\n");
        assert_eq!(erat(&of.verify()), (0, accepted));
    }
}

/// A theorem of a release leads to an instance that is served, whichever of them it is.
#[test]
fn a_release_names_instances_that_are_served() {
    let files = files("served");
    let mut items = Items::default();
    let mut code = program(Ty::Bytes, 0, vec![compute(empty(), tuple(&[]))]);
    code.code.signature.parameters = vec![Ty::Bytes; 3];
    code.code.signature.result = empty();
    let served = instance(&[], items.program(&code, vec![]));
    let language = 1_u8.into();
    let other = InstanceRecord {
        language,
        ..served.clone()
    };
    let [served, other] = [served, other].map(|record| items.instance(&record));
    let text = format!("sound a {served}\nsound b {other}\nsound c {served}\n");
    let folder = files.release("release", &items.text(), &text);
    let (code, said) = erat(&["check", "--release", &folder]);
    assert!(
        code == 2 && said.starts_with("refused: another language"),
        "{said}"
    );
}

/// The text of an instance has all that its digest is over, the type of a claim, and the theorems
/// that the release names for it.
#[test]
fn an_instance_is_shown() {
    let prime = (BigUint::from(1_u8) << 255_u8) - 19_u8;
    let arithmetic = format!(r#"unit "arithmetic": "arithmetic" 1 at ({prime}, 32) with ()"#);
    let row = r#"["field", "field"]"#;
    let claim_of_sums = format!(r#"claim ([{}], "field")"#, [row; 8].join(", "));
    for (case, purpose, uses, coins, naturals, claim) in [
        (
            one_of("OpenedEntry"),
            "03",
            &[
                r#"transport "line": "transport" 1 at (32) with ("sha2-256.mgf1")"#,
                r#"commitment "entries": "tree" 1 at (32) with ("sha2-256.mgf1"), its kind not told"#,
            ][..],
            3,
            "naturals ",
            "claim bool",
        ),
        (
            one_of("Table"),
            "06",
            &[
                r#"transport "line": "transport" 1 at (64) with ("sha2-256.mgf1")"#,
                &arithmetic,
            ],
            1,
            "naturals 2, 3",
            &claim_of_sums,
        ),
    ] {
        let (release, digest) = (&case.release, &case.digest);
        let (code, said) = erat(&["show", "--release", release, "--instance", digest]);
        assert_eq!(code, 0, "{said}");
        let theorems = text(format!("{release}/theorems.txt"));
        let verifier = said.lines().find(|line| line.starts_with("verifier 0x"));
        let first = format!("instance {digest}");
        let line =
            format!("line {purpose}, not compared with the purpose that the verifier hashes");
        let named: Vec<_> = theorems
            .lines()
            .filter(|line| line.contains(digest))
            .collect();
        assert_eq!(named.len(), 2, "the theorems of the instance");
        let coins = format!(
            "coins {coins}, not compared with what the units declare, nor are their arguments"
        );
        let lines = [
            &[&*first, "language 0", "format 0", &line],
            uses,
            &[&coins, naturals, verifier.expect("a verifier"), claim],
            &[NAMED],
            &named,
        ];
        assert_eq!(said, lines.concat().join("\n") + "\n");
    }

    // The theorems are a part of what is said.
    let (files, case) = (files("shown"), one());
    let half = files.release("half", &text(format!("{}/items.txt", case.release)), "");
    let theorems = format!("{half}/theorems.txt");
    fs::remove_file(&theorems).expect("no theorems");
    let (code, said) = erat(&["show", "--release", &half, "--instance", &case.digest]);
    let failed = format!("failed: the file {theorems:?} is not read: ");
    assert!(code == 3 && said.starts_with(&failed), "{said}");
}

/// What `show` says of an instance of a verifier that takes some claim, in a release that names no
/// theorem, where the record of the instance is changed. The release has what the units of the
/// deployments in the cases declare.
fn shown(files: &Files, claim: Ty, change: impl Fn(&mut InstanceRecord)) -> String {
    let mut code = program(Ty::Bytes, 1, vec![compute(empty(), tuple(&[]))]);
    code.code.signature.parameters = vec![Ty::Bytes, claim, Ty::Bytes];
    code.code.signature.result = empty();
    let mut items = Items::default();
    let mut record = instance(&[0], items.program(&code, vec![]));
    change(&mut record);
    let digest = items.instance(&record).to_string();
    for item in file("declarations.txt").lines() {
        items.bytes(unhex(item));
    }
    let release = files.release("release", &items.text(), "");
    let (code, said) = erat(&["show", "--release", &release, "--instance", &digest]);
    assert!(code == 0 && !said.contains(NAMED), "{said}");
    said
}

/// Each commitment is told under the key of the kind that it serves, after the transport, with the
/// version of its unit, whichever that is. One that nothing here computes may have any.
#[test]
fn a_commitment_is_shown_under_the_key_of_its_kind() {
    let uses = |name: &str, version: u8| {
        let mut cases = records().into_iter();
        let case = cases.find(|case| case.name == name).expect("a deployment");
        let said = shown(&files("commitments"), Ty::Bool, |record| {
            record.deployment = decode(&case.bytes).expect("a deployment");
            let last = record.deployment.choices.commitments.last_mut();
            last.expect("a commitment").unit.version = version.into();
        });
        let told = said.lines().skip(4);
        told.take_while(|line| !line.starts_with("coins "))
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    let line = r#"transport "line": "transport" 1 at (32) with ("sha2-256.mgf1")"#;
    let two = [
        line,
        r#"commitment "entries": "flat" 1 at (32) with ("sha2-256.mgf1"), its kind not told"#,
        r#"commitment "entries_second": "tree" 1 at (32) with ("sha2-256.mgf1"), its kind not told"#,
    ];
    assert_eq!(uses("two-kinds", 1), two);
    let clear = r#"commitment "entries": "clear" 2 at () with (), its kind not told"#;
    assert_eq!(uses("clear", 2), [line, clear]);
}

/// The type of a claim in the text of an instance.
fn claim_of(said: &str) -> &str {
    let mut claims = said.lines().filter_map(|line| line.strip_prefix("claim "));
    let claim = claims.next().expect("a claim");
    assert_eq!(claims.next(), None, "{said}");
    claim
}

/// The type of a claim is shown at the naturals of the instance, with the first types of a long
/// sequence.
#[test]
fn the_type_of_a_claim_is_shown() {
    let files = files("types");
    let below = |bound| Ty::Bounded { bound };
    let bools = |count| Ty::Tuple {
        items: vec![Ty::Bool; count],
    };
    // Each item is below one more than the number of the items before it.
    let place = size(vec![
        (1, vec![Atom::Index { depth: 0_u8.into() }], size(vec![])),
        (1, vec![], size(vec![])),
    ]);
    let power = |exponent| size(vec![(1, vec![], literal(exponent))]);
    let either = Ty::Variant {
        cases: vec![empty(), Ty::Nat],
    };
    let [eight, sixty_four] = [8, 64].map(|count| vec!["bool"; count].join(", "));
    for (ty, text) in [
        (Ty::Bool, "bool".into()),
        (Ty::Nat, "nat".into()),
        (Ty::Bytes, "bytes".into()),
        (below(literal(5)), "below 5".into()),
        (below(power(64)), "below 18446744073709551616".into()),
        (below(power(4096)), "below (a natural of 4097 bits)".into()),
        (either, "one of ((), nat)".into()),
        (rows(Ty::Nat, 0), "[]".into()),
        (rows(below(place), 3), "[below 1, below 2, below 3]".into()),
        (rows(Ty::Bool, 8), format!("[{eight}]")),
        (rows(Ty::Bool, 9), format!("[{eight}, … 9 in all]")),
        (bools(64), format!("({sixty_four})")),
        (bools(65), format!("({sixty_four}, …)")),
    ] {
        let said = shown(&files, ty, |_| ());
        assert_eq!(claim_of(&said), text);
    }
}

/// A type that holds more types than are told is shown in part, those inside each other counted.
#[test]
fn a_large_type_is_shown_in_part() {
    let files = files("large");
    let deep = (0..5).fold(Ty::Bool, |item, _| rows(item, 9));
    let said = shown(&files, deep, |_| ());
    let claim = claim_of(&said);
    let inside = claim.matches("bool").count() + claim.matches('[').count() - 1;
    assert_eq!(inside, 64, "{claim}");
    assert!(claim.starts_with("[[[[[bool, "), "{claim}");
    assert!(claim.ends_with(&", … 9 in all]".repeat(5)), "{claim}");
}

/// A key is told in quotes with what is not seen in it written out, so that it poses as nothing
/// that is told beside it. The purpose of a line is the one of the record.
#[test]
fn a_key_and_a_purpose_are_told() {
    let files = files("told");
    for (key, told) in [
        (&b"\x1b[2J\xc2\x9b\nx"[..], r"\x1b[2J\xc2\x9b\nx"),
        (b"line\": \"other\" 7 at ()", r#"line\": \"other\" 7 at ()"#),
        (b"line\\", r"line\\"),
    ] {
        let said = shown(&files, Ty::Bool, |record| {
            let Carrier::Line { transport, purpose } = &mut record.deployment.choices.carrier
            else {
                panic!("an instance over a line");
            };
            transport.key = Key(Bytes(key.to_vec()));
            *purpose = Bytes(vec![7, 0, 255]);
        });
        let used = format!(r#"transport "{told}": "transport" 1 at (1) with ("sha2-256.mgf1")"#);
        let purpose = "line 0700ff, not compared with the purpose that the verifier hashes";
        for line in [&*used, purpose] {
            assert!(said.lines().any(|other| other == line), "{line} in {said}");
        }
    }
}

/// A natural is told in full up to a length.
#[test]
fn a_natural_is_told() {
    let files = files("natural");
    let none = shown(&files, Ty::Bool, |record| {
        record.naturals = vec![BigUint::default()];
    });
    assert!(none.lines().any(|line| line == "naturals 0"), "{none}");
    let said = shown(&files, Ty::Bool, |record| {
        record.naturals = vec![(BigUint::from(1_u8) << 4096) - 1_u8];
    });
    let natural = said.lines().find_map(|line| line.strip_prefix("naturals "));
    let natural = natural.expect("the naturals");
    assert_eq!(natural.len(), 1234);
    assert!(natural.bytes().all(|digit| digit.is_ascii_digit()));
    let long = shown(&files, Ty::Bool, |record| {
        record.naturals = vec![BigUint::from(1_u8) << 4096];
    });
    assert!(long.contains("naturals (a natural of 4097 bits)"), "{long}");
}
