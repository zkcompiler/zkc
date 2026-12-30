//! Instances of programs that are made here: what an instance and a prover are refused for, and
//! what their programs are given.

use erat::{Goal, Instance, Random, Refusal, Release, Theorem, theorems};
use erat_cases::build::{
    compute, constant, empty, exit, literal, natural, program, sample, size, tuple,
};
use erat_cases::release::{Items, instance};
use erat_cases::runs::{self, LIMIT, key};
use erat_cases::{
    InterfaceCase, damaged, examples, file, hex, interfaces, of_releases, programs, records,
    verdicts,
};
use erat_code::{
    ClosedDeployment, Digest, Exit, FunctionDecl, InstanceRecord, ItemKind, OperationKey,
    ReadError, Resolved, Statement, StaticSignature, Ty, decode, encode, encode_item,
};
use erat_run::{End, Limit, Refused, Run};
use num_bigint::BigUint;
use sha2::{Digest as _, Sha256};
use std::collections::BTreeMap;

/// A source whose bytes are all one.
struct Ones;

impl Random for Ones {
    fn fill(&mut self, bytes: &mut [u8]) -> Run<()> {
        bytes.fill(0xff);
        Ok(())
    }
}

/// A program of some parameters. Its result is the value at a position after its statements, where
/// the last parameter is the nearest.
fn taking(parameters: Vec<Ty>, result: Ty, statements: Vec<Statement>, at: u8) -> Resolved {
    let mut code = program(Ty::Bool, 0, statements);
    code.code.signature.parameters = parameters;
    code.code.signature.result = result;
    code.code.body.result = at.into();
    code
}

/// A program that takes a tag, a claim and a proof and accepts.
fn verifier(claim: Ty) -> Resolved {
    taking(
        vec![Ty::Bytes, claim, Ty::Bytes],
        empty(),
        vec![compute(empty(), tuple(&[]))],
        0,
    )
}

/// A program that takes a tag, a claim and a witness and gives one of them as the proof.
fn prover(claim: Ty, witness: Ty, at: u8) -> Resolved {
    taking(vec![Ty::Bytes, claim, witness], Ty::Bytes, vec![], at)
}

fn released(items: &Items) -> Release {
    Release::read(&items.text()).expect("a release")
}

/// The instance of a verifier with no naturals, or why it is refused.
fn opened(verifier: &Resolved) -> Result<Instance, Refusal> {
    let mut items = Items::default();
    let code = items.program(verifier, vec![]);
    let digest = items.instance(&instance(&[], code));
    Instance::open(&released(&items), digest, LIMIT)
}

/// The digest of a program that nothing fills.
fn digest(code: &Resolved) -> Digest {
    Items::default().program(code, vec![])
}

/// A verifier takes a tag, a claim and a proof, and gives nothing.
#[test]
fn a_program_of_another_shape_is_no_verifier() {
    let claims = [Ty::Bool, Ty::Nat, Ty::Bytes, empty()];
    for claim in claims {
        opened(&verifier(claim)).expect("a verifier");
    }
    let nothing = || vec![compute(empty(), tuple(&[]))];
    let bytes = || Ty::Bytes;
    for other in [
        taking(vec![bytes(), bytes()], empty(), nothing(), 0),
        taking(vec![bytes(); 4], empty(), nothing(), 0),
        taking(vec![Ty::Bool, bytes(), bytes()], empty(), nothing(), 0),
        taking(vec![bytes(), bytes(), Ty::Bool], empty(), nothing(), 0),
        taking(vec![bytes(); 3], bytes(), vec![], 0),
        taking(
            vec![bytes(), bytes(), bytes()],
            Ty::Tuple {
                items: vec![bytes()],
            },
            vec![compute(
                Ty::Tuple {
                    items: vec![bytes()],
                },
                tuple(&[0]),
            )],
            0,
        ),
    ] {
        let refused = opened(&other).expect_err("no verifier");
        assert_eq!(refused, Refusal::Shape(digest(&other)));
    }
}

/// A prover takes a tag, a claim of the instance and a witness, and gives bytes.
#[test]
fn a_program_of_another_shape_is_no_prover() {
    let mut items = Items::default();
    let code = items.program(&verifier(Ty::Bool), vec![]);
    let whole = items.instance(&instance(&[], code));
    let some = [prover(Ty::Bool, Ty::Nat, 2), prover(Ty::Bool, Ty::Bytes, 0)];
    let some = some.map(|code| items.program(&code, vec![]));
    let others = [
        prover(Ty::Nat, Ty::Nat, 2),
        prover(Ty::Bytes, Ty::Nat, 2),
        taking(vec![Ty::Bytes, Ty::Bool, Ty::Bool], Ty::Bool, vec![], 0),
        taking(vec![Ty::Bytes, Ty::Bool], Ty::Bytes, vec![], 1),
        taking(vec![Ty::Bool, Ty::Bool, Ty::Bytes], Ty::Bytes, vec![], 0),
        verifier(Ty::Bool),
    ];
    let others = others.map(|code| items.program(&code, vec![]));
    let release = released(&items);
    let whole = Instance::open(&release, whole, LIMIT).expect("an instance");
    for digest in some {
        whole.prover(&release, &digest).expect("a prover");
    }
    for digest in others {
        let refused = whole.prover(&release, &digest).expect_err("no prover");
        assert_eq!(refused, Refusal::Shape(digest));
    }
}

/// A program is given the tag of the instance, then the claim, then a proof or a witness.
#[test]
fn a_program_is_given_the_tag_the_claim_and_the_witness() {
    let mut items = Items::default();
    let code = items.program(&verifier(Ty::Bytes), vec![]);
    let digest = items.instance(&instance(&[], code));
    let given = [2, 1, 0].map(|at| items.program(&prover(Ty::Bytes, Ty::Bytes, at), vec![]));
    let release = released(&items);
    let whole = Instance::open(&release, digest, LIMIT).expect("an instance");
    let tag = Sha256::digest([&[0, 6], &digest.0[..]].concat());
    assert_eq!(whole.tag().0[..], tag[..]);
    let expected: [&[u8]; 3] = [&tag, b"claim", b"witness"];
    for (prover, expected) in given.iter().zip(expected) {
        let prover = whole.prover(&release, prover).expect("a prover");
        let made = whole.prove(&prover, &mut Ones, [b"\x05claim", b"\x07witness"]);
        assert_eq!(made.as_deref(), Ok(expected));
    }
}

/// The instances that are tried, by the text of their digests, each with the tag that Lean
/// computes. The items of all the releases are one release.
fn tried() -> BTreeMap<String, (Instance, String)> {
    let release = Release::read(&of_releases("items.txt")).expect("a release");
    let open = |digest: &str| {
        let digest = Digest::named(digest).expect("a digest");
        Instance::open(&release, digest, LIMIT).expect("an instance")
    };
    let examples = examples().into_iter();
    let opened = examples.map(|at| (at.digest.clone(), (open(&at.digest), at.tag)));
    opened.collect()
}

/// The tag of a run of an instance that Lean closed is the one that Lean computes.
#[test]
fn the_tag_is_that_of_lean() {
    for (instance, tag) in tried().into_values() {
        assert_eq!(instance.tag().to_string(), tag);
    }
}

/// The verdict on bytes that are given as a claim and as a proof is the one in Lean. Where Lean has
/// none, the bytes are no claim, and they are refused as the second argument of the verifier.
#[test]
fn a_verdict_is_that_of_lean() {
    let tried = tried();
    for case in verdicts() {
        let (whole, digest) = (&tried[&case.digest].0, &case.digest);
        let expected = match case.accepted {
            Some(true) => Ok(()),
            Some(false) => Err(End::Reject),
            None => Err(Refused::Argument(1).into()),
        };
        let [claim, proof] = [&case.claim, &case.proof].map(|bytes| hex(bytes));
        let verdict = whole.verify(&case.claim, &case.proof);
        assert_eq!(
            verdict, expected,
            "claim {claim}, proof {proof} at {digest}"
        );
    }
}

/// What nothing answers of what a program may ask, by the name of its interface, with what Lean
/// says of the program: whether the check of code takes it, whether the model of the deployment
/// answers all that it may ask, and whether none of this is of an interaction. Of two programs of
/// one shape the one that may ask a sample in the place of a coin is not here. A program that may
/// ask something of a kind declares the kind, and is refused for the kind alone where no commitment
/// serves it: such a row has the kind.
///
/// The last two are so of two that are refused here. The model answers a query of a kind that a
/// commitment in use serves out of the messages that were sent, and a program that runs alone sends
/// none (`query-entries`). What a program is to hear and is no send is not among what it may ask as
/// Lean reads it, and the check does not take the program (`hears-a-receive`).
const UNANSWERED: [(&str, &str, [bool; 3]); 24] = [
    ("send", "send", [true, true, false]),
    ("receive", "receive", [true, false, false]),
    ("coin", "coin", [true, true, false]),
    ("get-coin", "getCoin", [true, false, false]),
    ("send-to", "sendTo", [true, false, false]),
    ("receive-from", "receiveFrom", [true, false, false]),
    ("send-kind", "kind flag", [false; 3]),
    ("receive-kind", "kind flag", [false; 3]),
    ("query-kind", "kind flag", [false, false, true]),
    ("query-sample", "kind sample", [false, false, true]),
    ("unknown", "unknown", [false, false, true]),
    ("samples", "samples", [false, false, true]),
    ("coin-first", "coin", [true, true, false]),
    ("coin-last", "coin", [true, true, false]),
    ("filled-by-coin", "coin", [true, true, false]),
    ("filled-by-more", "coin", [true, true, false]),
    ("second-filled", "coin", [true, true, false]),
    ("other-of-two", "coin", [true, true, false]),
    ("hears-a-send", "send", [true, false, false]),
    ("hears-a-kind", "kind flag", [false; 3]),
    ("hears-a-receive", "receive", [false, true, true]),
    (
        "send-entries",
        "Send of the kind entries",
        [true, true, false],
    ),
    (
        "receive-entries",
        "Receive of the kind entries",
        [true, false, false],
    ),
    ("query-entries", "Query of the kind entries", [true; 3]),
];

/// A program of the cases at a deployment with these declarations: a verifier as that of an
/// instance, and a prover beside a verifier that accepts. One that is opened runs to its end.
fn asked(case: &InterfaceCase, at: ClosedDeployment, declared: &str) -> Result<(), Refusal> {
    let code: Resolved = decode(&case.bytes).expect("a program of the cases");
    let mut items = Items::default();
    let one = items.program(&code, vec![]);
    let accepts = items.program(&verifier(Ty::Bool), vec![]);
    let verifies = case.name.starts_with("verifier.");
    let whole = items.add(
        ItemKind::Instance,
        &InstanceRecord {
            deployment: at,
            ..instance(&[], if verifies { one } else { accepts })
        },
    );
    let release = Release::read(&(items.text() + declared)).expect("a release");
    let whole = Instance::open(&release, whole, LIMIT);
    if verifies {
        let ended = whole?.verify(&[1], b"");
        assert_eq!(ended, Ok(()), "{}", case.name);
    } else {
        let whole = whole.expect("an instance");
        let prover = whole.prover(&release, &one)?;
        let made = whole.prove(&prover, &mut Ones, [&[1], &[1]]);
        assert_eq!(made, Ok(vec![]), "{}", case.name);
    }
    Ok(())
}

/// A verifier and a prover that Lean's check takes are opened where the model of the deployment
/// answers all that they may ask and none of it is of an interaction, but for a query of a kind.
/// Whether the check takes them is not asked: one that has a parameter which nothing fills is
/// opened.
#[test]
fn a_program_that_may_ask_what_nothing_answers_is_refused() {
    let (records, declared) = (records(), file("declarations.txt"));
    let (mut refused, mut unchecked) = (0, vec![]);
    for case in interfaces() {
        let at = records.iter().find(|one| one.name == case.deployment);
        let at = decode(&at.expect("a deployment").bytes).expect("a record");
        let leans = [case.checked, case.covered, case.alone];
        match asked(&case, at, &declared) {
            Ok(()) => {
                assert_eq!(leans[1..], [true; 2], "{}", case.name);
                if !case.checked {
                    unchecked.push(case.name);
                }
            }
            Err(why) => {
                let (_, interface) = case.name.split_once('.').expect("a name of two parts");
                let known = UNANSWERED.iter().find(|(name, ..)| *name == interface);
                let (_, asked, says) = known.unwrap_or_else(|| panic!("{}: {why}", case.name));
                let refusal = if asked.starts_with("kind ") {
                    let whose = "that the program or a unit is written over";
                    format!("no commitment in use serves the {asked} {whose}")
                } else {
                    format!("nothing answers {asked}")
                };
                let said = why.to_string().replace('"', "");
                assert_eq!(said, refusal, "{}", case.name);
                assert_eq!(leans, *says, "{}", case.name);
                refused += 1;
            }
        }
    }
    assert_eq!(refused, 2 * UNANSWERED.len());
    assert_eq!(
        unchecked,
        ["verifier.filled-by-none", "prover.filled-by-none"]
    );
}

/// A kind may have the name of the operation that draws a sample. A query of it is no sample, and
/// nothing answers it.
#[test]
fn a_query_of_a_kind_with_the_name_of_a_sample_is_refused() {
    let mut records = records().into_iter();
    let clear = records.find(|one| one.name == "clear");
    let mut at: ClosedDeployment =
        decode(&clear.expect("a deployment").bytes).expect("a record with a commitment");
    at.choices.commitments[0].kind.key = key("sample");
    let mut refused = 0;
    let queries = interfaces().into_iter();
    for case in queries.filter(|case| case.name.ends_with(".query-entries")) {
        refused += 1;
        let mut code: Resolved = decode(&case.bytes).expect("a program of the cases");
        code.code.header.vocabulary.kinds[0].key = key("sample");
        let query = &mut code.code.signature.interface.keys[0];
        let OperationKey::OfKind { kind, .. } = query else {
            panic!("a query of a kind");
        };
        *kind = key("sample");
        let bytes = encode(&code);
        let ended = asked(
            &InterfaceCase { bytes, ..case },
            at.clone(),
            &file("declarations.txt"),
        );
        let refusal = ended.expect_err("a query that nothing answers").to_string();
        assert_eq!(refusal, r#"nothing answers Query of the kind "sample""#);
    }
    assert_eq!(refused, 2, "a verifier and a prover");
}

/// A prover has random bytes and a verifier has none.
#[test]
fn a_verifier_samples_nothing() {
    let mut items = Items::default();
    let accepts = compute(empty(), tuple(&[]));
    let three = |last| vec![Ty::Bytes, Ty::Bool, last];
    let asks = taking(
        three(Ty::Bytes),
        empty(),
        vec![sample(Ty::Bool), accepts],
        0,
    );
    let code = items.program(&asks, vec![]);
    let whole = items.instance(&instance(&[], code));
    let asks = items.program(
        &taking(three(Ty::Bytes), Ty::Bytes, vec![sample(Ty::Bool)], 1),
        vec![],
    );
    let release = released(&items);
    let whole = Instance::open(&release, whole, LIMIT).expect("an instance");
    let prover = whole.prover(&release, &asks).expect("a prover");
    let made = whole.prove(&prover, &mut Ones, [&[1], b"\x02hi"]);
    assert_eq!(made.as_deref(), Ok(&b"hi"[..]));
    let refused = whole.verify(&[1], b"hi").expect_err("a sample");
    let sample = OperationKey::Declared { key: key("sample") };
    assert_eq!(refused, Refused::Operation(sample).into());
}

#[test]
fn a_verdict_is_the_end_of_the_verifier() {
    let accepted = opened(&verifier(Ty::Bool)).expect("an instance");
    assert_eq!(accepted.verify(&[1], b""), Ok(()));
    for (which, end) in [(Exit::Reject, End::Reject), (Exit::Stop, End::Stop)] {
        let mut code = verifier(Ty::Bool);
        code.code.body.statements.insert(0, exit(which));
        let instance = opened(&code).expect("an instance");
        assert_eq!(instance.verify(&[1], b""), Err(end));
    }
    let refused = accepted.verify(&[2], b"");
    assert_eq!(refused, Err(Refused::Argument(1).into()));
}

/// An instance is read in a language, at as many naturals as its verifier takes, and with a
/// verifier that declares nothing that no unit declares.
#[test]
fn an_instance_is_of_what_is_known_here() {
    let refused = |code: &Resolved, change: &dyn Fn(&mut InstanceRecord)| {
        let mut items = Items::default();
        let mut record = instance(&[], items.program(code, vec![]));
        change(&mut record);
        let digest = items.instance(&record);
        Instance::open(&released(&items), digest, LIMIT).expect_err("no instance that is served")
    };
    let good = verifier(Ty::Bool);
    let language = |record: &mut InstanceRecord| record.language = 1_u8.into();
    assert_eq!(refused(&good, &language), Refusal::Language(1_u8.into()));
    let naturals = |record: &mut InstanceRecord| record.naturals = vec![1_u8.into()];
    assert_eq!(refused(&good, &naturals), Refused::Naturals.into());
    let format = |record: &mut InstanceRecord| {
        record.deployment.choices.format = 1_u8.into();
    };
    assert_eq!(refused(&good, &format), Refusal::Format(1_u8.into()));

    let mut code = verifier(Ty::Bool);
    code.code.header.vocabulary.functions = vec![FunctionDecl {
        key: key("seed.other"),
        statics: StaticSignature {
            naturals: 0_u8.into(),
            families: vec![],
        },
        parameters: vec![],
        result: Ty::Bool,
        guarded: false,
        statement_only: false,
    }];
    let unknown = Refused::Declaration(key("seed.other"));
    assert_eq!(refused(&code, &|_| ()), unknown.into());
}

/// An instance is opened within the limit of its runs. The limit is asked of its naturals, of what
/// a type of its verifier is written with, and of the arguments of the units that it is deployed
/// with: here of the order of a group, of which the verifier takes nothing.
#[test]
fn an_instance_is_opened_within_the_limit_of_its_runs() {
    let group = records().into_iter().find(|one| one.name == "group");
    let group = decode(&group.expect("a deployment").bytes).expect("a record");
    let declared = file("declarations.txt");
    // A natural of so many bits and one more stands at a place of the instance.
    let at = |place: usize, bits: u64, limit| {
        let number = BigUint::from(1_u8) << bits;
        let mut code = verifier(Ty::Bool);
        let mut record = InstanceRecord {
            deployment: ClosedDeployment::clone(&group),
            ..instance(&[], digest(&code))
        };
        match place {
            0 => {
                let bound = size(vec![(1, vec![], literal(bits))]);
                code = verifier(Ty::Bounded { bound });
            }
            1 => {
                code.code.signature.naturals = 1_u8.into();
                record.naturals = vec![number];
            }
            _ => {
                // The greatest scalar is one below the order.
                let bytes = bits.div_ceil(8).into();
                let arguments = vec![23_u8.into(), number, 1_u8.into(), bytes];
                record.deployment.choices.uses[0].arguments = arguments;
            }
        }
        let mut items = Items::default();
        record.verifier = items.program(&code, vec![]);
        let digest = items.add(ItemKind::Instance, &record);
        let release = Release::read(&(items.text() + &declared)).expect("a release");
        Instance::open(&release, digest, Limit(limit)).map(|_| ())
    };
    for place in 0..3 {
        assert_eq!(at(place, 71, 9), Ok(()), "{place}");
        assert_eq!(at(place, 72, 9), Err(Refused::Limit.into()), "{place}");
        assert_eq!(at(place, 72, 10), Ok(()), "{place}");
    }
}

/// A line of `theorems.txt` is what a theorem says, its name and its digests, with one space
/// between two. A name has ASCII characters that are seen and no other.
#[test]
fn a_theorem_is_a_line() {
    let [one, two] = [1, 2].map(|byte| Digest([byte; 32]));
    let theorem = |name: &str, goal| Theorem {
        name: name.into(),
        instance: one,
        goal,
    };
    let long = "A".repeat(200);
    let text = format!("sound A.b_c' {one}\ncomplete !~ {one} {two}\nsound {long} {one}\n");
    let read = vec![
        theorem("A.b_c'", Goal::Sound),
        theorem("!~", Goal::Complete(two)),
        theorem(&long, Goal::Sound),
    ];
    assert_eq!(theorems(&text), Ok(read));
    assert_eq!(theorems(""), Ok(vec![]));
    let refused = Refusal::Line {
        file: "theorems.txt",
        number: 2,
    };
    for line in [
        format!("sound  {one}"),
        format!("complete  {one} {two}"),
        format!("sound a\u{1b}[2J {one}"),
        format!("sound a\tb {one}"),
        // Another escape, a word from the right, a line of its own, and spaces.
        format!("sound a\u{9b}2J {one}"),
        format!("sound a\u{202e}b {one}"),
        format!("sound a\u{2028}b {one}"),
        format!("sound a\u{200b}b {one}"),
        format!("sound a\u{a0}{two} {one}"),
        format!("sound \u{3b1} {one}"),
        format!("sound a {one} "),
        format!("sound  a {one}"),
        format!("Sound a {one}"),
        format!("complete a {one} {two} {two}"),
        format!("sound a {}", one.to_string().replace("0x", "0X")),
    ] {
        let text = format!("sound a {one}\n{line}\n");
        assert_eq!(theorems(&text), Err(refused.clone()), "{line:?}");
    }
}

/// A line of `items.txt` is the bytes of an item, two digits in lower case for each, and an item
/// stands there once.
#[test]
fn an_item_is_a_line() {
    let digest = |bytes: &[u8]| Digest(Sha256::digest(bytes).into());
    let release = Release::read("00\nabcdef0123456789\n").expect("a release");
    let left = [&[0][..], &[0xab, 0xcd, 0xef, 0x01, 0x23, 0x45, 0x67, 0x89]].map(digest);
    assert_eq!(release.unused(), left.into_iter().min());
    for line in [
        "", "0", "0a0", "0A", "g0", "0g", " 00", "00 ", "0x00", "é", "00",
    ] {
        let refused = Release::read(&format!("00\n{line}\n")).expect_err("another line");
        let file = "items.txt";
        assert_eq!(refused, Refusal::Line { file, number: 2 }, "{line:?}");
    }
}

/// A file of a release has 65,536 lines at the most.
#[test]
fn a_file_of_a_release_has_so_many_lines() {
    let one = Digest([1; 32]);
    let most = 1 << 16;
    let items = |count: u32| {
        let lines = (0..count).map(|number| hex(&number.to_be_bytes()) + "\n");
        Release::read(&lines.collect::<String>()).map(|release| release.unused().is_some())
    };
    let named = |count: u32| {
        let lines = (0..count).map(|number| format!("sound a{number} {one}\n"));
        theorems(&lines.collect::<String>()).map(|theorems| theorems.len())
    };
    assert_eq!(items(most), Ok(true));
    assert_eq!(items(most + 1), Err(Refusal::Lines("items.txt")));
    assert_eq!(named(most), Ok(1 << 16));
    assert_eq!(named(most + 1), Err(Refusal::Lines("theorems.txt")));
}

/// The bytes of an item are the canonical bytes of what its digest is named as, and no more.
#[test]
fn an_item_is_canonical() {
    let mut items = Items::default();
    let code = items.program(&verifier(Ty::Bool), vec![]);
    let record = instance(&[], code);
    let good = encode_item(ItemKind::Instance, &record);
    // The language in two bytes, a byte more, and a byte less.
    let long = [&good[..2], &[0x80, 0], &good[3..]].concat();
    let more = [&good[..], &[0]].concat();
    let less = good[..good.len() - 1].to_vec();
    for (bytes, why) in [
        (long, ReadError::LongNatural),
        (more, ReadError::Trailing(1)),
        (less, ReadError::Truncated),
    ] {
        let digest = items.bytes(bytes);
        let refused = Instance::open(&released(&items), digest, LIMIT).expect_err("another record");
        assert_eq!(refused, Refusal::Item(digest, why));
    }
    // The digests of a definition and of a node are those of no instance.
    let part = items.add(ItemKind::Definition, &verifier(Ty::Bool).code);
    for (digest, kind) in [
        (code, ItemKind::DefinitionNode),
        (part, ItemKind::Definition),
    ] {
        let refused = Instance::open(&released(&items), digest, LIMIT).expect_err("no record");
        let Refusal::Item(of, ReadError::UnknownTag { tag, .. }) = refused else {
            panic!("{refused}");
        };
        assert!(of == digest && tag == (kind as u8).into());
    }
}

/// Each program of the cases, and each damaged copy that is read as another program, is what its
/// digest leads to in a release of its parts, with all that fills it. Its digest is that of Lean,
/// of which the cases have eight bytes for a copy.
#[test]
fn a_program_is_what_its_digest_leads_to() {
    let read = programs().into_iter();
    let read = read.map(|program| (program.name, program.bytes, program.digest));
    let run = runs::FILES.into_iter().flat_map(runs::deployments);
    let run = run.flat_map(|deployment| deployment.programs);
    let run = run.map(|program| (program.name, program.bytes, program.digest));
    let copies = damaged().into_iter();
    let copies = copies.filter_map(|copy| Some((copy.name, copy.bytes, copy.answer.ok()?.digest)));
    let mut copied = 0;
    for (name, bytes, leans) in read.chain(run).chain(copies) {
        let code: Resolved = decode(&bytes).expect("a program of the cases");
        let mut items = Items::default();
        let digest = items.whole(&code);
        assert_eq!(hex(&digest.0[..leans.len() / 2]), leans, "{name}");
        copied += usize::from(leans.len() == 16);
        let release = released(&items);
        assert_eq!(release.program(&digest), Ok(code), "{name}");
        assert_eq!(release.unused(), None, "{name}");
    }
    assert!(copied > 1000, "only {copied} damaged copies are read");
}

/// A program shares its items and is written whole to be run. One that holds an item too often, or
/// that is nested too deep, is refused before it is.
#[test]
fn a_program_that_is_too_large_is_refused() {
    // Programs in each other, where each is filled some times by the one before it.
    let nested = |fillers: usize, depth: usize| {
        let (code, mut items) = (verifier(Ty::Bool), Items::default());
        let mut digest = items.program(&code, vec![]);
        for _ in 0..depth {
            digest = items.program(&code, vec![(digest, vec![]); fillers]);
        }
        (digest, released(&items).program(&digest))
    };
    for (fillers, depth) in [(2, 6), (1, 64)] {
        let (digest, built) = nested(fillers, depth);
        let built = built.expect("a program");
        assert_eq!(Items::default().whole(&built), digest);
    }
    for (fillers, depth) in [(2, 40), (1, 65)] {
        let refused = nested(fillers, depth).1.expect_err("a large program");
        assert!(matches!(refused, Refusal::Large(_)), "{refused}");
    }
}

/// The items of a program have 16 MiB at the most, each counted as often as the program holds it.
#[test]
fn a_program_has_so_many_bytes() {
    // A program whose two items have 64 KiB: a literal in it has what is left.
    let holding = |bytes: usize| {
        let literal = constant(BigUint::from(1_u8) << (7 * (bytes - 1)));
        let mut items = Items::default();
        let mut code = verifier(Ty::Bool);
        code.code.body.statements = vec![natural(*literal)];
        let digest = items.program(&code, vec![]);
        // Each byte of the text is two digits, and each item has the end of its line.
        ((items.text().len() - 2) / 2, items, digest)
    };
    let rest = holding(1 << 15).0 - (1 << 15);
    let (length, mut items, digest) = holding((1 << 16) - rest);
    assert_eq!(length, 1 << 16);
    let mut filled = |count: usize| {
        let root = items.program(&verifier(Ty::Bool), vec![(digest, vec![]); count]);
        released(&items).program(&root)
    };
    assert_eq!(filled(255).expect("a program").slots.len(), 255);
    let refused = filled(256).expect_err("a large program");
    assert!(matches!(refused, Refusal::Large(_)), "{refused}");
}
