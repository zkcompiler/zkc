//! What is written by hand gives the verdicts of Lean, and it and `erat` take the proofs of each
//! other.

use erat::{Goal, Instance, Release, System, theorems};
use erat_by_hand::{RANDOM, Scheme};
use erat_cases::release::Items;
use erat_cases::runs::LIMIT;
use erat_cases::{instances, of_releases, verdicts};
use erat_code::{Digest, InstanceRecord, ItemKind};
use erat_run::End;
use std::collections::BTreeSet;
use std::fmt::{self, Display, Formatter};

/// An instance on both sides.
struct Both {
    /// The name of its scheme.
    name: String,
    instance: Instance,
    prover: Digest,
    by_hand: Scheme,
}

/// The scheme with a name that is written by hand, at the naturals of an instance.
fn by_hand(name: &str, record: &InstanceRecord) -> Option<Scheme> {
    let naturals = record.naturals.iter();
    let naturals = naturals.map(|value| value.try_into().expect("a small natural"));
    Scheme::named(name, &naturals.collect::<Vec<_>>())
}

/// The items of all the releases as one release.
fn release() -> Release {
    Release::read(&of_releases("items.txt")).expect("a release")
}

/// Each instance that is tried and whose scheme is written by hand, by the name of the scheme and
/// the static naturals.
const INSTANCES: [&str; 11] = [
    "Circuit [0, 2]",
    "Circuit [1, 0]",
    "Circuit [1, 2]",
    "Circuit [2, 1]",
    "EqualLogarithm []",
    "RepeatedRound [2, 255]",
    "RepeatedRound [24, 255]",
    "RepeatedRound [4, 15]",
    "Table [2, 3]",
    "Table [3, 2]",
    "Tree [3]",
];

/// These instances. The name of a scheme is a part of the names of its theorems.
fn both() -> Vec<Both> {
    let release = release();
    let mut found = vec![];
    for theorem in theorems(&of_releases("theorems.txt")).expect("the theorems") {
        let Goal::Complete(prover) = theorem.goal else {
            continue;
        };
        let instance = Instance::open(&release, theorem.instance, LIMIT).expect("an instance");
        let mut parts = theorem.name.split('.');
        let scheme = parts.find_map(|name| Some((name, by_hand(name, instance.record())?)));
        if let Some((name, by_hand)) = scheme {
            found.push(Both {
                name: name.into(),
                instance,
                prover,
                by_hand,
            });
        }
    }
    let mut named: Vec<_> = found.iter().map(ToString::to_string).collect();
    named.sort();
    assert_eq!(named, INSTANCES);
    found
}

impl Display for Both {
    fn fmt(&self, to: &mut Formatter<'_>) -> fmt::Result {
        let naturals = &self.instance.record().naturals;
        let naturals: Vec<_> = naturals.iter().map(ToString::to_string).collect();
        write!(to, "{} [{}]", self.name, naturals.join(", "))
    }
}

impl Both {
    /// The verdict of what is written by hand, with each arithmetic that it has.
    fn by_hand(&self, claim: &[u8], proof: &[u8]) -> Option<bool> {
        let digest = self.instance.digest();
        let verdict = self.by_hand.verify(&digest.0, claim, proof);
        if let Some(words) = self.by_hand.in_words() {
            assert_eq!(words.verify(&digest.0, claim, proof), verdict);
        }
        verdict
    }

    /// The verdict of `erat` on a claim that is a value.
    fn by_erat(&self, claim: &[u8], proof: &[u8]) -> Option<bool> {
        match self.instance.verify(claim, proof) {
            Ok(()) => Some(true),
            Err(End::Reject) => Some(false),
            Err(other) => panic!("{self}: {other:?}"),
        }
    }

    /// The proof of what is written by hand, with each arithmetic that it has.
    fn made(&self, claim: &[u8], witness: &[u8]) -> Option<Vec<u8>> {
        let digest = self.instance.digest();
        let made = |form: Scheme| form.prove(&digest.0, claim, witness, &[7; RANDOM]);
        let proof = made(self.by_hand);
        if let Some(words) = self.by_hand.in_words() {
            assert_eq!(made(words), proof);
        }
        proof
    }
}

/// Of each claim and proof that the cases have at the instances: at each of them a proof that is
/// accepted, one that is rejected and a claim that is no value are among them.
#[test]
fn each_verdict_is_that_of_lean() {
    for both in both() {
        let digest = both.instance.digest().to_string();
        let mut found = BTreeSet::new();
        for (place, case) in verdicts().iter().enumerate() {
            if case.digest == digest {
                let verdict = both.by_hand(&case.claim, &case.proof);
                assert_eq!(verdict, case.accepted, "{both}: verdict {place}");
                found.insert(verdict);
            }
        }
        assert_eq!(found.len(), 3, "{both}: {found:?}");
    }
}

/// At each claim and witness that the cases have, each side takes the proof of the other where Lean
/// takes its own: at each instance that of one claim, and not that of another one. The proofs are
/// the same where the prover samples nothing. With a byte after the witness there is no proof.
#[test]
fn each_takes_the_proofs_of_the_other() {
    let release = release();
    for both in both() {
        let digest = both.instance.digest().to_string();
        let mut tried = BTreeSet::new();
        let prover = both.instance.prover(&release, &both.prover);
        let prover = prover.expect("the prover of the instance");
        for case in instances().iter().filter(|case| case.digest == digest) {
            let given = [&case.claim[..], &case.witness[..]];
            let theirs = both.instance.prove(&prover, &mut System, given);
            let theirs = theirs.expect("a proof");
            let ours = both.made(&case.claim, &case.witness).expect("a proof");
            let verdict = Some(case.accepted);
            assert_eq!(both.by_hand(&case.claim, &theirs), verdict, "{both}");
            assert_eq!(both.by_erat(&case.claim, &ours), verdict, "{both}");
            assert_eq!(ours == theirs, !case.samples, "{both}");
            let longer = [&case.witness[..], &[0]].concat();
            assert_eq!(both.made(&case.claim, &longer), None, "{both}");
            tried.insert(case.accepted);
        }
        assert_eq!(tried.len(), 2, "{both}: {tried:?}");
    }
}

/// At more rounds than the cases have, so that many full pieces of the line are hashed before the
/// last coin. On the false claim, where the verdict rests on each coin, the two sides agree.
#[test]
fn the_verdicts_are_alike_where_the_line_is_long() {
    let mut both = both();
    both.retain(|both| both.name == "RepeatedRound");
    let mut both = both.pop().expect("an instance of the repeated round");
    let mut record = both.instance.record().clone();
    record.naturals = vec![300_u16.into(), 255_u8.into()];
    let mut items = Items::default();
    let digest = items.add(ItemKind::Instance, &record);
    let items = of_releases("items.txt") + &items.text();
    let release = Release::read(&items).expect("a release");
    both.instance = Instance::open(&release, digest, LIMIT).expect("an instance");
    both.by_hand = by_hand(&both.name, &record).expect("the repeated round");
    let verdict = |value| {
        let proof = both.made(&[0], &[value]).expect("a proof");
        let verdict = both.by_hand(&[0], &proof);
        assert_eq!(verdict, both.by_erat(&[0], &proof), "at {value}");
        verdict
    };
    let found: BTreeSet<_> = (0..16).map(verdict).collect();
    assert_eq!(found.len(), 2, "{found:?}");
}
