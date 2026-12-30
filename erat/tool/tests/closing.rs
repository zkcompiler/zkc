//! What the record of a deployment is refused for, on the records that Lean writes and on some that
//! are made here, whose commitments serve kinds of messages.

use erat::{Deployment, Refusal, Release, Use, hash_named};
use erat_cases::build::{byte_string, empty, literal, no_statics, positions, program};
use erat_cases::release::{self, HASH, Items, Placed};
use erat_cases::runs::{LIMIT, key};
use erat_cases::{deployments, file};
use erat_code::{
    Carrier, ClosedDeployment, CommitmentUse, Digest, FunctionDecl, KindDecl, OperationDecl,
    OperationKey, OperationStatics, ReadError, Statement, StaticSignature, Ty, TypeDecl, UnitUse,
    Vocabulary, decode,
};
use erat_run::{
    Declared, End, LIBRARY, Operation, Part, Primitive, Refused, Run, TRANSPORT, Unit, Value,
    Values, World,
};

const MEANING: Digest = Digest([7; 32]);

/// A kind of messages, each a Boolean.
fn kind(name: &str) -> KindDecl {
    KindDecl {
        key: key(name),
        statics: OperationStatics {
            naturals: 0_u8.into(),
            types: vec![],
        },
        payload: Ty::Bool,
        index: empty(),
        answer: Ty::Bool,
        read: key("read"),
        read_args: no_statics(),
    }
}

/// The function that reads the messages of a kind.
fn reader(kind: &KindDecl) -> FunctionDecl {
    FunctionDecl {
        key: kind.read.clone(),
        statics: StaticSignature {
            naturals: 0_u8.into(),
            families: vec![],
        },
        parameters: vec![kind.payload.clone(), kind.index.clone()],
        result: kind.answer.clone(),
        guarded: false,
        statement_only: false,
    }
}

/// Some functions and kinds, and nothing else.
fn vocabulary(functions: Vec<FunctionDecl>, kinds: Vec<KindDecl>) -> Vocabulary {
    Vocabulary {
        types: vec![],
        functions,
        operations: vec![],
        kinds,
    }
}

/// The function that reads the kinds, and nothing else.
fn read() -> Vocabulary {
    vocabulary(vec![reader(&kind("left"))], vec![])
}

/// A type of coins and an operation on it that a hash answers.
fn point() -> Vocabulary {
    let point = key("point");
    Vocabulary {
        types: vec![TypeDecl {
            key: point.clone(),
            coin: true,
        }],
        operations: vec![OperationDecl {
            key: OperationKey::Declared { key: key("ask") },
            statics: kind("left").statics,
            parameters: vec![Ty::Primitive { key: point }],
            reply: byte_string(literal(32)),
        }],
        ..vocabulary(vec![], vec![])
    }
}

/// A unit of the protocol that has the function which reads the kinds.
static READING: Unit = Unit {
    name: "reading",
    version: 1,
    part: Part::Protocol,
    meaning: Some(MEANING),
    types: |_, _| Some(vec![]),
    function: |_, name| (name == b"read").then_some(|_| Err(End::Fault("no case reads a kind"))),
};

/// A unit that has the type of points, of which there are two.
static TYPED: Unit = Unit {
    name: "typed",
    types: |_, _| {
        Some(vec![Primitive {
            key: key("point"),
            width: 1,
            values: Values::Ranked(2_u8.into()),
        }])
    },
    ..READING
};

/// A transport that has the functions of the library's.
static CARRIER: Unit = Unit {
    name: "carrier",
    part: Part::Transport,
    function: |key, name| (TRANSPORT.function)(key, name),
    ..READING
};

/// What is computed here of the units of these tests. The others declare no function and no type.
static UNITS: [&Unit; 4] = [&TRANSPORT, &READING, &TYPED, &CARRIER];

/// A use of the first version of a unit, with the names of its hashes.
fn used(name: &str, unit: &str, hashes: &[&str], declared: Declared) -> Placed {
    Placed {
        record: release::used(name, unit, &[], hashes),
        declared,
        meaning: MEANING,
    }
}

/// The transport of the library at slots of one byte.
fn line() -> Placed {
    release::line()
}

/// The unit of the function that reads the kinds.
fn reading(name: &str) -> Placed {
    used(name, "reading", &[], Declared::alone(read()))
}

/// The commitment to a kind, which asks a hash.
fn locked(name: &str) -> Placed<CommitmentUse> {
    let asking = Vocabulary {
        types: vec![],
        operations: vec![OperationDecl {
            key: OperationKey::Declared {
                key: key(&format!("{name}/lock")),
            },
            parameters: vec![Ty::Bytes],
            ..point().operations.remove(0)
        }],
        ..vocabulary(vec![], vec![])
    };
    used(name, "locked", &[HASH], Declared::alone(asking)).serving(kind(name))
}

/// A unit that declares nothing.
fn loose(name: &str) -> Placed {
    used(
        name,
        "loose",
        &[],
        Declared::alone(vocabulary(vec![], vec![])),
    )
}

/// The commitment to a kind, which asks nothing.
fn clear(name: &str) -> Placed<CommitmentUse> {
    loose(name).serving(kind(name))
}

/// The unit of the type of points and the operation on it.
fn typed(name: &str) -> Placed {
    used(name, "typed", &[HASH], Declared::alone(point()))
}

/// A record of a deployment and the text of a release that has what its units declare.
#[derive(Clone)]
struct Made {
    items: String,
    record: ClosedDeployment,
}

impl Made {
    /// The deployment at some units, or why it is refused.
    fn at(&self, units: &[&'static Unit]) -> Result<Deployment, Refusal> {
        let release = Release::read(&self.items).expect("a release");
        Deployment::closed(units, &release, &self.record)
    }

    /// Why it is refused.
    fn refusal(&self) -> Refusal {
        self.at(&UNITS)
            .expect_err("a deployment that is not served")
    }

    /// A deployment that is served.
    fn served(&self) {
        self.at(&UNITS).expect("a deployment");
    }
}

fn beside(line: Placed, commitments: Vec<Placed<CommitmentUse>>, uses: Vec<Placed>) -> Made {
    let mut items = Items::default();
    let record = items.deployment(line, commitments, uses);
    let items = items.text();
    Made { items, record }
}

/// A deployment of every part: two kinds, each with its commitment, the unit of the function that
/// reads both, and another beside it.
fn whole() -> Made {
    let commitments = vec![locked("left"), locked("right")];
    beside(line(), commitments, vec![reading("both"), loose("other")])
}

/// The records that are served here and that Lean does not close, each with what is not asked. The
/// guide has a table of all that a theorem asks of an instance beside what is asked here
/// (`docs/development.md`).
const SERVED_AND_NOT_CLOSED: [&str; 17] = [
    // The pins are those of another number of coins.
    "capacity",
    // No unit declares the function that reads a kind; the kind gives it another static argument
    // than its types ask, a natural more than it takes, or a type more; or the kind has other
    // types than this function takes and gives there: what is sent, what is asked, the answer.
    "kind-reader",
    "kind-arguments",
    "kind-natural-more",
    "kind-type-more",
    "kind-payload",
    "kind-index",
    "kind-answer",
    // A kind has a type that nothing declares, one at a number that the kind has not, an answer
    // that has no value, and messages that hold a handle.
    "kind-type",
    "kind-scope",
    "kind-no-answer",
    "kind-handle",
    // The library has not the unit.
    "unit-unknown",
    // The unit is for another part of a deployment.
    "reader-commits",
    // The unit takes no argument.
    "clear-and-more",
    // The unit has another meaning than the pin names.
    "clear-meaning",
    // The unit declares what another one does.
    "reader-as-clear",
];

/// The records whose pins are the digests of nothing.
const UNNAMED: [&str; 2] = ["declarations", "pin-exchanged"];

/// A deployment is served at the units of the library where Lean closes it and the functions that
/// it names answer there, but where the format or the carrier is not known here. Beside these
/// seventeen records are served and no other. The release has what each pin names, so no record is
/// refused for an item that is not there, but where a pin names nothing.
#[test]
fn a_deployment_is_served_where_lean_closes_it() {
    let release = Release::read(&file("declarations.txt")).expect("a release");
    let (mut served, mut unknown, mut unanswered, mut refused) = (0, 0, 0, 0);
    let mut more = vec![];
    for case in deployments() {
        let record: ClosedDeployment = decode(&case.bytes).expect("a deployment");
        let ours = Deployment::closed(&LIBRARY, &release, &record);
        let absent = matches!(ours, Err(Refusal::NoItem(_)));
        assert_eq!(absent, UNNAMED.contains(&&*case.name), "{}", case.name);
        let count = match ours {
            Ok(_) if !case.closed => {
                more.push(case.name);
                continue;
            }
            Err(_) if !case.closed => &mut refused,
            Err(Refusal::Format(_) | Refusal::Carrier) => &mut unknown,
            Err(Refusal::Unanswered(_) | Refusal::Run(End::Refused(Refused::Hash(_))))
                if !case.answered =>
            {
                &mut unanswered
            }
            Ok(_) if case.answered => &mut served,
            Ok(_) => panic!("{}: served, and a hash does not answer", case.name),
            Err(why) => panic!("{}: {why}", case.name),
        };
        *count += 1;
    }
    println!("{served} served, {unknown} not known, {unanswered} unanswered, {refused} not closed");
    assert_eq!(more, SERVED_AND_NOT_CLOSED);
    assert!(served > 5 && unknown > 1 && unanswered > 2 && refused > 10);
}

#[test]
fn a_deployment_with_its_pins_is_served() {
    whole().served();
    beside(line(), vec![], vec![loose("other")]).served();
}

#[test]
fn the_format_and_the_carrier_are_known() {
    let mut other = whole();
    other.record.choices.format = 1_u8.into();
    assert_eq!(other.refusal(), Refusal::Format(1_u8.into()));
    for carrier in [Carrier::Transcript, Carrier::Channel] {
        let mut other = whole();
        other.record.choices.carrier = carrier;
        assert_eq!(other.refusal(), Refusal::Carrier);
    }
}

/// The keys of each list are in increasing order, a shorter one before a longer one, no key is used
/// twice in a deployment, and no use has the empty key.
#[test]
fn a_key_names_one_use_and_the_keys_are_in_order() {
    let pair = || vec![locked("left"), locked("right")];
    let empty = Placed {
        record: UnitUse {
            key: key(""),
            ..line().record
        },
        ..line()
    };
    let wrong = [
        ("", beside(line(), vec![], vec![loose("")])),
        ("", beside(empty, vec![], vec![])),
        (
            "left",
            beside(line(), vec![locked("right"), locked("left")], vec![]),
        ),
        (
            "left",
            beside(line(), vec![locked("left"), locked("left")], vec![]),
        ),
        ("a", beside(line(), vec![], vec![loose("b"), loose("a")])),
        ("b", beside(line(), vec![], vec![loose("aa"), loose("b")])),
        ("a", beside(line(), vec![], vec![loose("a"), loose("a")])),
        ("line", beside(line(), vec![], vec![loose("line")])),
        ("left", beside(line(), pair(), vec![reading("left")])),
        ("line", beside(line(), vec![locked("line")], vec![])),
    ];
    for (name, made) in wrong {
        assert_eq!(made.refusal(), Refusal::Order(key(name)));
    }
    let ordered = vec![loose("b"), loose("aa"), loose("ab")];
    beside(line(), vec![], ordered).served();
}

/// A unit that is computed here stands in the part that it is for.
#[test]
fn a_unit_stands_in_its_part() {
    let named = |one: Placed, name: &str| Placed {
        record: UnitUse {
            key: key(name),
            ..one.record
        },
        ..one
    };
    let commitment = |one: Placed| beside(line(), vec![one.serving(kind("left"))], vec![]);
    let wrong = [
        ("line", beside(reading("line"), vec![], vec![])),
        ("left", commitment(reading("left"))),
        ("left", commitment(line())),
        ("more", beside(line(), vec![], vec![named(line(), "more")])),
    ];
    for (name, made) in wrong {
        assert_eq!(made.refusal(), Refusal::Use(key(name)));
    }
}

/// A use names one hash that is known, where its unit asks one, and none where it asks nothing.
#[test]
fn a_use_names_the_hash_that_its_unit_asks() {
    let hashes = |one: Placed, names: &[&str]| {
        let name = String::from_utf8(one.record.key.0.0.clone()).expect("a name");
        let record = UnitUse {
            implementations: release::used(&name, "", &[], names).implementations,
            ..one.record
        };
        Placed { record, ..one }
    };
    let (none, two): (&[&str], _) = (&[], &[HASH; 2]);
    let line = |names| {
        beside(hashes(line(), names), vec![], vec![])
            .at(&UNITS)
            .err()
    };
    let other = |names| {
        let uses = vec![hashes(loose("other"), names)];
        beside(self::line(), vec![], uses).at(&UNITS).err()
    };
    let refused = |name| Some(Refusal::Use(key(name)));
    assert_eq!([line(&[HASH]), other(none)], [None, None]);
    assert_eq!(line(none), Some(Refusal::Unanswered(key("line"))));
    assert_eq!(line(two), refused("line"));
    assert_eq!(
        [other(&[HASH]), other(two)],
        [refused("other"), refused("other")]
    );
    let unknown = |name| Some(Refused::Hash(key(name)).into());
    assert_eq!(line(&["sha3"]), unknown("sha3"));
    assert_eq!(other(&["sha3"]), unknown("sha3"));
    // The names of a commitment stand in its own record.
    let commitment = |names: &[&str]| {
        let mut one = locked("left");
        one.record.implementations = release::used("left", "", &[], names).implementations;
        beside(self::line(), vec![one], vec![]).at(&UNITS).err()
    };
    let answers = [&[HASH][..], none, two, &["sha3"]].map(commitment);
    let unanswered = Some(Refusal::Unanswered(key("left")));
    assert_eq!(
        answers,
        [None, unanswered, refused("left"), unknown("sha3")]
    );
}

/// A unit that nothing computes here is refused by its name and its version where it declares a
/// function, and so is one that does not take its arguments.
#[test]
fn a_unit_with_functions_is_known_here() {
    let changed = |change: &dyn Fn(&mut UnitUse)| {
        let mut one = line();
        change(&mut one.record);
        beside(one, vec![], vec![]).refusal()
    };
    let unit = |name: &str, version: u8| {
        let (name, version) = (key(name), version.into());
        Refusal::from(Refused::Unit { name, version })
    };
    let version = |one: &mut UnitUse| one.unit.version = 2_u8.into();
    assert_eq!(changed(&version), unit("transport", 2));
    let name = |one: &mut UnitUse| one.unit.key = key("nothing");
    assert_eq!(changed(&name), unit("nothing", 1));
    for arguments in [&[][..], &[0], &[1, 1]] {
        let arguments: Vec<_> = arguments.iter().map(|one: &u8| (*one).into()).collect();
        let arguments = |one: &mut UnitUse| one.arguments.clone_from(&arguments);
        assert_eq!(changed(&arguments), unit("transport", 1));
    }
}

/// A kind is declared by the commitment that serves it, and by no unit in any part.
#[test]
fn no_unit_declares_a_kind() {
    fn declaring<R>(one: Placed<R>) -> Placed<R> {
        let mut vocabulary = one.declared.vocabulary;
        vocabulary.kinds.push(kind("left"));
        let declared = Declared::alone(vocabulary);
        Placed { declared, ..one }
    }
    let pair = |one| vec![one, locked("right")];
    let made = [
        (
            "transport",
            beside(declaring(line()), pair(locked("left")), vec![]),
        ),
        (
            "locked",
            beside(line(), pair(declaring(locked("left"))), vec![]),
        ),
        (
            "loose",
            beside(
                line(),
                pair(locked("left")),
                vec![declaring(loose("other"))],
            ),
        ),
        (
            "loose",
            beside(line(), vec![], vec![declaring(loose("other"))]),
        ),
    ];
    for (name, made) in made {
        let (name, version) = (key(name), 1_u8.into());
        assert_eq!(made.refusal(), Refused::Unit { name, version }.into());
    }
}

/// A unit of operations alone, one for each number. The reply to one has as many bytes as two to
/// the power of the number.
fn asking(name: &str, powers: &[u32], hashes: &[&str]) -> Placed {
    let operation = |(place, power): (usize, &u32)| OperationDecl {
        key: OperationKey::Declared {
            key: key(&format!("ask.{place}")),
        },
        parameters: vec![Ty::Bytes],
        reply: byte_string(literal(1 << power)),
        ..point().operations.remove(0)
    };
    let vocabulary = Vocabulary {
        operations: powers.iter().enumerate().map(operation).collect(),
        ..vocabulary(vec![], vec![])
    };
    used(name, "asking", hashes, Declared::alone(vocabulary))
}

/// The hash of a use answers each operation that its unit declares, whichever place it has, and a
/// unit that names no hash declares no operation.
#[test]
fn a_hash_answers_all_that_its_unit_declares() {
    let refused = |powers: &[u32], hashes: &[&str]| {
        let one = asking("one", powers, hashes);
        beside(line(), vec![], vec![one]).at(&UNITS).err()
    };
    for answered in [&[0][..], &[37], &[37, 5], &[5, 37, 0]] {
        assert_eq!(refused(answered, &[HASH]), None);
    }
    let unanswered = Some(Refusal::Unanswered(key("one")));
    for powers in [&[38][..], &[38, 5], &[5, 38], &[5, 38, 0], &[63]] {
        assert_eq!(refused(powers, &[HASH]), unanswered);
    }
    assert_eq!(refused(&[], &[]), None);
    assert_eq!(refused(&[5], &[]), unanswered);
}

/// There is a pin for each use. The first of its digests is that of an item, which says what the
/// unit declares, and the second that of the meaning of what is computed here.
#[test]
fn a_unit_is_what_its_pin_says() {
    for place in 0..=whole().record.pins.len() {
        let mut more = whole();
        let pin = more.record.pins[0].clone();
        more.record.pins.insert(place, pin);
        assert_eq!(more.refusal(), Refusal::Pins);
    }
    let keys = ["line", "left", "right", "both", "other"].map(key);
    for (place, name) in keys.into_iter().enumerate() {
        let mut fewer = whole();
        fewer.record.pins.remove(place);
        assert_eq!(fewer.refusal(), Refusal::Pins);
        // Each byte of a digest is looked at. Nothing here says what a unit means of which nothing
        // is computed.
        for byte in 0..32 {
            let mut other = whole();
            let digest = &mut other.record.pins[place].declarations;
            digest.0[byte] ^= 1;
            let digest = *digest;
            assert_eq!(other.refusal(), Refusal::NoItem(digest));
            let mut other = whole();
            other.record.pins[place].meaning.0[byte] ^= 1;
            let computed = [0, 3].contains(&place);
            let refused = computed.then(|| Refusal::Meaning(name.clone()));
            assert_eq!(other.at(&UNITS).err(), refused);
        }
    }
    // What is computed and has no meaning in Lean is served under no pin.
    static UNMEANT: Unit = Unit {
        meaning: None,
        ..READING
    };
    let refused = whole().at(&[&TRANSPORT, &UNMEANT]).err();
    assert_eq!(refused, Some(Refusal::Meaning(key("both"))));
}

/// A deployment, and the bytes that its program had hashed last.
struct Asked<'a>(&'a Deployment, Vec<u8>);

impl World for Asked<'_> {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        let (_, asked, _) = self.0.asked(operation)?;
        self.1.clear();
        asked.strings(&mut |string| self.1.extend_from_slice(string));
        erat::World::new(self.0).answer(operation)
    }
}

/// What a deployment hashes where a program asks the operation of a commitment.
fn hashed(deployment: &Deployment, one: &Placed<CommitmentUse>) -> Vec<u8> {
    let vocabulary = one.declared.vocabulary.clone();
    let operation = vocabulary.operations[0].clone();
    let asked = Statement::Op {
        r#type: operation.reply.clone(),
        key: operation.key,
        statics: no_statics(),
        arguments: positions(&[0]),
    };
    let mut code = program(Ty::Bytes, 0, vec![asked]);
    code.code.signature.result = operation.reply;
    code.code.header.vocabulary = vocabulary;
    let code = deployment.program(&code);
    let code = code.expect("a program of the deployment");
    let mut world = Asked(deployment, vec![]);
    code.run(&mut world, &[], &[&[0]], LIMIT).expect("a hash");
    world.1
}

/// Each use declares what its own pin names. So what a commitment asks is hashed under the key of
/// that commitment, whether another stands beside it or not.
#[test]
fn a_use_declares_what_its_own_pin_names() {
    let hashed = |made: &Made, one: &Placed<CommitmentUse>| {
        hashed(&made.at(&UNITS).expect("a deployment"), one)
    };
    let [left, right] = ["left", "right"].map(|name| {
        let alone = hashed(&beside(line(), vec![locked(name)], vec![]), &locked(name));
        assert_eq!(hashed(&whole(), &locked(name)), alone, "{name}");
        alone
    });
    assert_ne!(left, right);
}

/// What a unit that nothing here computes asks is hashed as its use in the record says: under the
/// key, with the name, the version and the arguments of the unit.
#[test]
fn a_unit_without_a_row_is_asked_as_its_use_says() {
    let mut one = locked("left");
    one.record.unit.version = 3_u8.into();
    one.record.arguments = positions(&[200, 7]);
    let made = beside(line(), vec![one.clone()], vec![]);
    let by_record = made.at(&UNITS).expect("a deployment");
    let CommitmentUse {
        unit, arguments, ..
    } = one.record.clone();
    let unit = erat_run::Use::new(&[], key("left"), unit, arguments, one.declared.clone());
    let own = Use {
        unit: unit.expect("a unit that computes nothing"),
        hash: Some(hash_named(&key(HASH)).expect("a known hash")),
    };
    let by_hand = Deployment::new(vec![kind("left")], vec![own]).expect("a deployment");
    assert_eq!(hashed(&by_record, &one), hashed(&by_hand, &one));
}

/// The item of a pin is one of its kind, read to its end.
#[test]
fn a_pin_names_what_a_unit_declares() {
    let refused = |kind: u8, bytes: &[u8]| {
        let mut made = whole();
        let mut items = Items::default();
        let digest = items.bytes([&[0, kind], bytes].concat());
        made.items += &items.text();
        made.record.pins[4].declarations = digest;
        (made.at(&UNITS).err(), digest)
    };
    // The unit declares nothing, and is written over nothing.
    let nothing = [0; 8];
    let item = [&[0, 5], &nothing[..]].concat();
    let digest = Items::default().bytes(item);
    assert_eq!(whole().record.pins[4].declarations, digest);
    for kind in [0, 1, 2, 3, 4, 6] {
        let (why, digest) = refused(kind, &nothing);
        let other = matches!(&why, Some(Refusal::Item(of, ReadError::UnknownTag { tag, .. }))
            if *of == digest && *tag == kind.into());
        assert!(other, "{why:?}");
    }
    let (why, digest) = refused(5, &nothing[1..]);
    assert_eq!(why, Some(Refusal::Item(digest, ReadError::Truncated)));
    let (why, digest) = refused(5, &[0; 9]);
    assert_eq!(why, Some(Refusal::Item(digest, ReadError::Trailing(1))));
}

/// What the units of a deployment declare has 16 MiB at the most, each item counted as often as a
/// pin names it.
#[test]
fn the_units_of_a_deployment_declare_so_much() {
    // A unit that is written over a kind with a long name, and the bytes of its item.
    let over = |length: usize| {
        let one = loose("one");
        let fragment = vocabulary(vec![], vec![kind(&"k".repeat(length))]);
        let vocabulary = one.declared.vocabulary;
        let declared = Declared {
            vocabulary,
            fragment,
        };
        let mut items = Items::default();
        let (ours, theirs) = (declared.vocabulary.clone(), declared.fragment.clone());
        items.add(5, &(ours, theirs));
        (items.text().len() / 2, Placed { declared, ..one })
    };
    let rest = over(1 << 15).0 - (1 << 15);
    let (length, one) = over((1 << 16) - rest);
    assert_eq!(length, 1 << 16);
    let many = |count: usize| {
        let mut made = beside(line(), vec![], vec![one.clone()]);
        let record = &mut made.record;
        let (first, pin) = (record.choices.uses.remove(0), record.pins.remove(1));
        let named = |place: usize| UnitUse {
            key: key(&format!("{place:03}")),
            ..first.clone()
        };
        record.choices.uses = (0..count).map(named).collect();
        record.pins.extend(vec![pin; count]);
        made.refusal()
    };
    let read = many(255);
    assert!(
        matches!(&read, Refusal::Run(End::Refused(Refused::Kind(_)))),
        "{read}"
    );
    let large = many(256);
    assert!(matches!(large, Refusal::Large(_)), "{large}");
}

/// Two uses that declare one name are refused, since a program does not say which it means.
#[test]
fn a_name_is_declared_once() {
    static AGAIN: Unit = Unit {
        name: "again",
        part: Part::Protocol,
        ..CARRIER
    };
    let again = used("second", "again", &[HASH], line().declared);
    let made = beside(line(), vec![], vec![again]);
    let refused = made.at(&[&TRANSPORT, &AGAIN]).err();
    let twice = Refused::Twice(key("seed.slot"));
    assert_eq!(refused, Some(twice.into()));
}

/// What a unit is written over beside its own declarations: a kind with the function that reads it,
/// or a type with an operation on it. At 0 and at 4 each is said as the deployment has it, and at
/// each other number one thing is said in other words.
fn over(number: u8) -> Vocabulary {
    let (mut read, mut point) = (read(), point());
    read.kinds.push(kind("right"));
    match number {
        1 => read.functions[0].guarded = true,
        2 => read.kinds[0].payload = empty(),
        3 => read.kinds[0].answer = empty(),
        5 => point.types[0].coin = false,
        6 => point.operations[0].reply = Ty::Nat,
        _ => (),
    }
    if number < 4 { read } else { point }
}

/// A use whose unit is written over what stands beside it too.
fn written_over<R>(one: Placed<R>, number: u8) -> Placed<R> {
    let (mut fragment, more) = (one.declared.vocabulary.clone(), over(number));
    fragment.types.extend(more.types);
    fragment.functions.extend(more.functions);
    fragment.operations.extend(more.operations);
    fragment.kinds.extend(more.kinds);
    let declared = Declared {
        fragment,
        ..one.declared
    };
    Placed { declared, ..one }
}

/// What a unit is written over is declared by a unit of the deployment in the same words, or is a
/// kind in the words of its commitment, whichever of the two stands first and whatever the part of
/// the deployment is.
#[test]
fn a_unit_says_of_another_what_that_one_declares() {
    // A kind is served by a commitment, and all else is declared by a unit.
    let words = |name: &str| match name {
        "right" => Refusal::from(Refused::Kind(key(name))),
        _ => Refusal::from(Refused::Over(key(name))),
    };
    let others = || vec![reading("m"), typed("n")];
    let pair = || vec![locked("left"), locked("right")];
    // The unit that is written over the others stands before them, after them, as a commitment, and
    // as the transport, which is the first use of all.
    let placed = |number| {
        let over = |name| vec![written_over(loose(name), number)];
        let commitment = written_over(locked("left"), number);
        let carrier = used("line", "carrier", &[HASH], line().declared);
        [
            beside(line(), pair(), [over("a"), others()].concat()),
            beside(line(), pair(), [others(), over("z")].concat()),
            beside(line(), vec![commitment, locked("right")], others()),
            beside(written_over(carrier, number), pair(), others()),
        ]
    };
    for made in [placed(0), placed(4)].concat() {
        made.served();
    }
    let wrong = [
        (1, "read"),
        (2, "right"),
        (3, "right"),
        (5, "point"),
        (6, "ask"),
    ];
    for (number, name) in wrong {
        for made in placed(number) {
            assert_eq!(made.refusal(), words(name));
        }
    }
    // Each commitment serves its kind, whether or not it asks a hash.
    for pair in [
        vec![clear("left"), locked("right")],
        vec![locked("left"), clear("right")],
        vec![clear("left"), clear("right")],
    ] {
        beside(
            line(),
            pair,
            vec![written_over(loose("a"), 0), reading("m")],
        )
        .served();
    }
    // With no other unit nothing declares it, and a kind is not there without its commitment.
    for (number, name) in [(0, "read"), (4, "point")] {
        let alone = beside(line(), pair(), vec![written_over(loose("a"), number)]);
        assert_eq!(alone.refusal(), words(name));
    }
    let uses = vec![written_over(loose("a"), 0), reading("m")];
    let other = beside(line(), vec![locked("left")], uses);
    assert_eq!(other.refusal(), words("right"));
}
