//! How a command ends for each end of a run and for each refusal, with what it says.

use erat::{Outcome, Refusal};
use erat_cases::runs::key;
use erat_code::{Bytes, Digest, Key, OperationKey, ReadError};
use erat_run::{End, Refused};

fn refused(why: &str) -> Outcome {
    Outcome::Refused(format!("refused: {why}"))
}

fn failed(why: &str) -> Outcome {
    Outcome::Failed(format!("failed: {why}"))
}

#[test]
fn no_two_outcomes_have_one_code() {
    let said = || String::from("said");
    let codes = [
        Outcome::Done,
        Outcome::Rejected(said()),
        Outcome::Refused(said()),
        Outcome::Failed(said()),
    ];
    assert_eq!(codes.map(|outcome| outcome.code()), [0, 1, 2, 3]);
}

/// Of the ends of a run that gives nothing, only a rejection is a verdict.
#[test]
fn only_a_rejection_is_a_verdict() {
    let note = || OperationKey::Declared { key: key("note") };
    for (end, outcome) in [
        (End::Reject, Outcome::Rejected("rejected".into())),
        (End::Stop, failed("the program stopped")),
        (End::Fault("why"), failed("the program faulted: why")),
        (End::NotRun("why"), refused("why")),
        (End::NoSample("why"), failed("why")),
        (
            Refused::Argument(1).into(),
            refused("the claim is no value of its type"),
        ),
        (
            Refused::Argument(2).into(),
            refused("the witness is no value of its type"),
        ),
        (
            Refused::Limit.into(),
            refused("a value above the limit of the run"),
        ),
        (
            Refused::Depth.into(),
            refused("bodies or types are nested too deep in each other"),
        ),
        (
            Refused::Operation(note()).into(),
            refused("nothing answers \"note\""),
        ),
        (
            Refused::NotBytes(note()).into(),
            refused("\"note\" takes or replies what is not bytes"),
        ),
    ] {
        assert_eq!(Outcome::of_run(end), outcome);
    }
}

/// A refusal says what is refused, each its own. A program that stops or faults where its types are
/// read fails, as one does that is run.
#[test]
fn a_refusal_says_what_is_refused() {
    // What is not seen in a key is written out, and so is a quote.
    let strange = || Key(Bytes(b"a\x1b[2J\" b".to_vec()));
    let named = r#""a\x1b[2J\" b""#;
    let digest = Digest([0xab; 32]);
    let hex = format!("0x{}", "ab".repeat(32));
    let line = |file, number| Refusal::Line { file, number };
    let unit = |version: u128| {
        let name = strange();
        Refusal::from(Refused::Unit {
            name,
            version: version.into(),
        })
    };
    let refusals = [
        (
            line("a.txt", 7),
            "the line 7 of a.txt is no such line".into(),
        ),
        (Refusal::Lines("a.txt"), "a.txt has too many lines".into()),
        (
            Refusal::NoItem(digest),
            format!("the release has nothing with the digest {hex}"),
        ),
        (
            Refusal::Item(digest, ReadError::Truncated),
            format!("the item {hex}: {}", ReadError::Truncated),
        ),
        (
            Refusal::Large(digest),
            format!("what stands at {hex} is too large"),
        ),
        (
            Refusal::Unused(digest),
            format!("no theorem of the release leads to {hex}"),
        ),
        (Refusal::NoTheorem, "the release names no theorem".into()),
        (
            Refusal::Language(1_u8.into()),
            "another language than the one that is run here".into(),
        ),
        (
            Refusal::Format(1_u8.into()),
            "another format of values than the one that is known".into(),
        ),
        (
            Refusal::Carrier,
            "the proofs of the instance are not carried by a line".into(),
        ),
        (
            Refusal::Order(strange()),
            format!("the use {named} is not in its order"),
        ),
        (
            Refusal::Use(strange()),
            format!("the use {named} does not fit its unit"),
        ),
        (
            Refusal::Pins,
            "the deployment has another number of pins than uses".into(),
        ),
        (
            Refusal::Meaning(strange()),
            format!("the unit of {named} means something else than its pin says"),
        ),
        (
            Refusal::Unanswered(strange()),
            format!("{named} names no hash that answers all that its unit declares"),
        ),
        (
            Refusal::Shape(digest),
            format!("the program at {hex} is no verifier or prover of the instance"),
        ),
        (
            unit(2),
            format!(
                "no unit {named} is known at this version, 2, with these arguments and \
                 declarations"
            ),
        ),
        (
            unit((1 << 64) - 1),
            format!(
                "no unit {named} is known at this version, 18446744073709551615, with these \
                 arguments and declarations"
            ),
        ),
        (
            unit(1 << 64),
            format!("no unit {named} is known at this version"),
        ),
        (
            Refused::Hash(strange()).into(),
            format!("no hash is known by the name {named}"),
        ),
        (
            Refused::Declaration(strange()).into(),
            format!("no unit in use declares {named} as the program does"),
        ),
        (
            Refused::Kind(strange()).into(),
            format!(
                "no commitment in use serves the kind {named} that the program or a unit is \
                 written over"
            ),
        ),
        (
            Refused::Twice(strange()).into(),
            format!("two uses declare {named}"),
        ),
        (
            Refused::Core(strange()).into(),
            format!("a use declares {named}, which is a name of the core"),
        ),
        (
            Refused::Naturals.into(),
            "another number of naturals than the program takes".into(),
        ),
        (
            Refused::Arguments.into(),
            "another number of arguments than the program takes".into(),
        ),
        (End::NotRun("why").into(), "why".into()),
    ];
    for (refusal, text) in refusals {
        assert_eq!(Outcome::from(refusal), refused(&text));
    }
    for (end, text) in [
        (End::Stop, "the program stopped"),
        (End::Fault("why"), "the program faulted: why"),
    ] {
        assert_eq!(Outcome::from(Refusal::from(end)), failed(text));
    }
}
