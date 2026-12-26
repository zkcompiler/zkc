//! What the record of a deployment is refused for, at the units of the library and at units of the
//! tests that declare kinds of messages and commit to them.

use erat::{Deployment, Refusal};
use erat_cases::build::{empty, literal, no_statics};
use erat_cases::deployments;
use erat_cases::release::{self, HASH, line, used};
use erat_cases::runs::key;
use erat_code::{
    Carrier, ClosedDeployment, Digest, FunctionDecl, Key, KindDecl, OperationDecl, OperationKey,
    OperationStatics, StaticSignature, Ty, TypeDecl, UnitUse, Vocabulary, decode,
};
use erat_run::{Declared, End, LIBRARY, Part, Primitive, Refused, TRANSPORT, TREE, Unit};
use num_bigint::BigUint;

const MEANING: Option<Digest> = Some(Digest([7; 32]));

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

/// What a unit declares under a name that has nothing but kinds and the function that reads them
/// all.
fn declared(name: &Key, kinds: Vec<KindDecl>) -> Option<Declared> {
    let read = kinds.first().map(reader).into_iter().collect();
    let vocabulary = vocabulary(read, kinds);
    Some(Declared::alone(name.clone(), vocabulary, vec![]))
}

/// A unit of the protocol that declares two kinds.
static KINDS: Unit = Unit {
    name: "kinds",
    version: 1,
    part: Part::Protocol,
    opens: 0,
    meaning: MEANING,
    declares: |_, arguments, _| match arguments {
        [] => declared(&key("kinds"), vec![kind("left"), kind("right")]),
        _ => None,
    },
    function: |_| None,
};

/// A unit of the protocol that takes one argument and declares nothing, under the key of the use.
static LOOSE: Unit = Unit {
    name: "loose",
    version: 1,
    part: Part::Protocol,
    opens: 0,
    meaning: MEANING,
    declares: |of, arguments, _| match arguments {
        [_] => declared(of, vec![]),
        _ => None,
    },
    function: |_| None,
};

/// A unit that declares nothing, under one name at every use.
static FIXED: Unit = Unit {
    name: "fixed",
    declares: |_, arguments, _| match arguments {
        [] => declared(&key("fixed"), vec![]),
        _ => None,
    },
    ..LOOSE
};

/// Another unit that declares nothing under that name.
static SAME: Unit = Unit {
    name: "same",
    ..FIXED
};

/// As many bytes as a number.
fn slot(count: u64) -> Ty {
    Ty::Sequence {
        item: Box::new(Ty::Bounded {
            bound: literal(256),
        }),
        length: literal(count),
    }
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
            reply: slot(32),
        }],
        ..vocabulary(vec![], vec![])
    }
}

/// The type of points, of which there are two.
fn points() -> Primitive {
    Primitive {
        key: key("point"),
        size: 2_u8.into(),
        width: 1,
    }
}

/// A unit that declares a type and an operation on it, and leaves the hash of the operation open.
static TYPED: Unit = Unit {
    name: "typed",
    opens: 1,
    declares: |of, arguments, _| match arguments {
        [] => Some(Declared::alone(of.clone(), point(), vec![points()])),
        _ => None,
    },
    ..LOOSE
};

/// What declares nothing and is written over what another unit declares. At 0 and at 4 it is said
/// as that unit says it, and at each other number one thing of it in other words.
fn over(of: &Key, number: &BigUint) -> Option<Declared> {
    let (mut left, mut read) = (kind("left"), reader(&kind("left")));
    let mut point = point();
    let number = u8::try_from(number).ok()?;
    match number {
        0 | 4 => (),
        1 => read.guarded = true,
        2 => left.payload = empty(),
        3 => left.answer = empty(),
        5 => point.types[0].coin = false,
        6 => point.operations[0].reply = Ty::Nat,
        _ => return None,
    }
    Some(Declared {
        name: of.clone(),
        vocabulary: vocabulary(vec![], vec![]),
        fragment: if number < 4 {
            vocabulary(vec![read], vec![left])
        } else {
            point
        },
        primitives: vec![],
    })
}

/// A unit that declares nothing and is written over what another declares.
static OVER: Unit = Unit {
    name: "over",
    declares: |of, arguments, _| match arguments {
        [number] => over(of, number),
        _ => None,
    },
    ..LOOSE
};

/// A transport at slots of one byte that is written over what another unit declares, beside its own
/// declarations.
static CARRIER: Unit = Unit {
    name: "carrier",
    part: Part::Transport,
    opens: 1,
    declares: |of, arguments, capacity| {
        let [number] = arguments else {
            return None;
        };
        let line = (TRANSPORT.declares)(of, &[BigUint::from(1_u8)], capacity)?;
        let (own, others) = (&line.vocabulary, over(of, number)?.fragment);
        Some(Declared {
            fragment: Vocabulary {
                functions: [own.functions.clone(), others.functions].concat(),
                operations: [own.operations.clone(), others.operations].concat(),
                ..others
            },
            ..line
        })
    },
    ..LOOSE
};

/// A unit that leaves two functions open.
static PAIRED: Unit = Unit {
    name: "paired",
    opens: 2,
    ..LOOSE
};

/// A unit that declares nothing and is written over what the transport declares at slots of one
/// byte, as the unit of this name in the cases (`QuodSchemesTests.Support.ReleaseCases.overLine`).
static OVER_LINE: Unit = Unit {
    name: "over-line",
    meaning: Some(Digest([0; 32])),
    declares: |of, arguments, capacity| match arguments {
        [] => Some(Declared {
            name: of.clone(),
            vocabulary: vocabulary(vec![], vec![]),
            fragment: (TRANSPORT.declares)(of, &[BigUint::from(1_u8)], capacity)?.vocabulary,
            primitives: vec![],
        }),
        _ => None,
    },
    ..LOOSE
};

/// A unit that declares a type, two functions, an operation and a kind, and leaves the hash of the
/// operation open. At 0 it is written over these. At each other number it is written over less: the
/// type, the functions, the operation or the kind is left out, or the two functions stand there in
/// the other order.
static EACH: Unit = Unit {
    name: "each",
    opens: 1,
    declares: |of, arguments, _| {
        let [number] = arguments else {
            return None;
        };
        let read = reader(&kind("left"));
        let sent = FunctionDecl {
            key: key("sent"),
            ..read.clone()
        };
        let whole = Vocabulary {
            functions: vec![read, sent],
            kinds: vec![kind("left")],
            ..point()
        };
        let mut fragment = whole.clone();
        match u8::try_from(number).ok()? {
            0 => (),
            1 => fragment.types.clear(),
            2 => fragment.functions.clear(),
            3 => fragment.operations.clear(),
            4 => fragment.kinds.clear(),
            5 => fragment.functions.reverse(),
            _ => return None,
        }
        Some(Declared {
            fragment,
            ..Declared::alone(of.clone(), whole, vec![points()])
        })
    },
    ..LOOSE
};

/// A commitment that leaves its hash open. At a number it is written over what another declares.
static LOCKED: Unit = Unit {
    name: "locked",
    version: 1,
    part: Part::Commitment,
    opens: 1,
    meaning: MEANING,
    declares: |of, arguments, _| match arguments {
        [] => declared(of, vec![]),
        [number] => over(of, number),
        _ => None,
    },
    function: |_| None,
};

/// A transport that declares a kind.
static CARRYING: Unit = Unit {
    name: "carrying",
    part: Part::Transport,
    declares: |of, arguments, _| match arguments {
        [] => declared(of, vec![kind("left")]),
        _ => None,
    },
    ..LOOSE
};

static UNITS: [&Unit; 13] = [
    &TRANSPORT, &TREE, &KINDS, &LOOSE, &FIXED, &SAME, &TYPED, &OVER, &EACH, &LOCKED, &CARRIER,
    &PAIRED, &CARRYING,
];

fn locked(name: &str) -> UnitUse {
    used(name, "locked", &[], &[HASH])
}

fn loose(name: &str) -> UnitUse {
    used(name, "loose", &[5], &[])
}

fn beside(line: UnitUse, commitments: Vec<UnitUse>, uses: Vec<UnitUse>) -> ClosedDeployment {
    release::beside(&UNITS, line, commitments, uses)
}

fn refusal(record: &ClosedDeployment) -> Refusal {
    Deployment::closed(&UNITS, record).expect_err("a deployment that is not served")
}

/// A deployment of every part: two kinds, each with its commitment, and a unit beside them.
fn whole() -> ClosedDeployment {
    let commitments = vec![locked("left"), locked("right")];
    beside(
        line(),
        commitments,
        vec![used("both", "kinds", &[], &[]), loose("other")],
    )
}

/// A deployment is served at the units of the library where Lean closes it at the records of its
/// library and the functions that it names answer there, but where the format or the carrier is not
/// known here.
#[test]
fn a_deployment_is_served_where_lean_closes_it() {
    let (mut served, mut unknown, mut unanswered, mut refused) = (0, 0, 0, 0);
    for case in deployments() {
        let record: ClosedDeployment = decode(&case.bytes).expect("a deployment");
        let ours = Deployment::closed(&LIBRARY, &record);
        let count = match ours {
            _ if !case.closed => {
                assert!(ours.is_err(), "{} is served", case.name);
                &mut refused
            }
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
    assert!(served > 5 && unknown > 1 && unanswered > 2 && refused > 10);
}

#[test]
fn a_deployment_with_its_pins_is_served() {
    for record in [whole(), beside(line(), vec![], vec![loose("other")])] {
        Deployment::closed(&UNITS, &record).expect("a deployment");
    }
}

#[test]
fn the_format_and_the_carrier_are_known() {
    let mut other = whole();
    other.choices.format = 1_u8.into();
    assert_eq!(refusal(&other), Refusal::Format(1_u8.into()));
    for carrier in [Carrier::Transcript, Carrier::Channel] {
        let mut other = whole();
        other.choices.carrier = carrier;
        assert_eq!(refusal(&other), Refusal::Carrier);
    }
}

/// The keys of each list are in increasing order, a shorter one before a longer one, no key is used
/// twice in a deployment, and no use has the empty key.
#[test]
fn a_key_names_one_use_and_the_keys_are_in_order() {
    let kinds = || used("both", "kinds", &[], &[]);
    let pair = || vec![locked("left"), locked("right")];
    let wrong: [(&str, ClosedDeployment); 9] = [
        ("", beside(line(), vec![], vec![loose("")])),
        (
            "",
            beside(used("", "transport", &[1], &[HASH]), vec![], vec![]),
        ),
        (
            "left",
            beside(line(), vec![locked("right"), locked("left")], vec![kinds()]),
        ),
        (
            "left",
            beside(line(), vec![locked("left"), locked("left")], vec![kinds()]),
        ),
        ("a", beside(line(), vec![], vec![loose("b"), loose("a")])),
        ("b", beside(line(), vec![], vec![loose("aa"), loose("b")])),
        ("a", beside(line(), vec![], vec![loose("a"), loose("a")])),
        ("line", beside(line(), vec![], vec![loose("line")])),
        (
            "left",
            beside(line(), pair(), vec![used("left", "kinds", &[], &[])]),
        ),
    ];
    for (name, record) in wrong {
        assert_eq!(refusal(&record), Refusal::Order(key(name)));
    }
    let ordered = beside(line(), vec![], vec![loose("b"), loose("aa"), loose("ab")]);
    Deployment::closed(&UNITS, &ordered).expect("a shorter key before a longer one");
}

/// A use names a unit that is known, of the part in which it stands, with what the unit takes and
/// a known hash for each function that it leaves open.
#[test]
fn a_use_fits_its_unit() {
    let refused_use = |name: &str, record| assert_eq!(refusal(&record), Refusal::Use(key(name)));
    refused_use("line", beside(locked("line"), vec![], vec![]));
    refused_use("line", beside(loose("line"), vec![], vec![]));
    refused_use("left", beside(line(), vec![loose("left")], vec![]));
    refused_use(
        "second",
        beside(
            line(),
            vec![],
            vec![used("second", "transport", &[1], &[HASH])],
        ),
    );
    refused_use("tree", beside(line(), vec![], vec![locked("tree")]));
    refused_use(
        "line",
        beside(used("line", "transport", &[1], &[]), vec![], vec![]),
    );
    refused_use(
        "line",
        beside(used("line", "transport", &[1], &[HASH; 2]), vec![], vec![]),
    );
    refused_use(
        "other",
        beside(line(), vec![], vec![used("other", "loose", &[5], &[HASH])]),
    );
    // A unit that leaves two functions open is served at no use. Lean closes the last of these.
    for count in 0..=2 {
        let paired = used("other", "paired", &[5], &[HASH; 2][..count]);
        refused_use("other", beside(line(), vec![], vec![paired]));
    }

    let unit = |name: &str, version: u8| Refused::Unit {
        name: key(name),
        version: version.into(),
    };
    for arguments in [&[][..], &[0], &[1, 1]] {
        let record = beside(
            used("line", "transport", arguments, &[HASH]),
            vec![],
            vec![],
        );
        assert_eq!(refusal(&record), unit("transport", 1).into());
    }
    let mut later = line();
    later.unit.version = 2_u8.into();
    assert_eq!(
        refusal(&beside(later, vec![], vec![])),
        unit("transport", 2).into()
    );
    let unknown = beside(line(), vec![], vec![used("other", "nothing", &[], &[])]);
    assert_eq!(refusal(&unknown), unit("nothing", 1).into());
    let other = beside(used("line", "transport", &[1], &["sha3"]), vec![], vec![]);
    assert_eq!(refusal(&other), Refused::Hash(key("sha3")).into());
}

#[test]
fn each_kind_has_a_commitment_and_each_commitment_a_kind() {
    let kinds = || vec![used("both", "kinds", &[], &[])];
    let twice = [kinds(), vec![used("more", "kinds", &[], &[])]].concat();
    let carrying = || used("line", "carrying", &[], &[]);
    let wrong: [(&str, ClosedDeployment); 6] = [
        ("left", beside(carrying(), vec![], vec![])),
        (
            "left",
            beside(line(), vec![locked("left"), locked("right")], twice),
        ),
        ("right", beside(line(), vec![locked("left")], kinds())),
        ("left", beside(line(), vec![locked("right")], kinds())),
        ("left", beside(line(), vec![locked("left")], vec![])),
        (
            "other",
            beside(
                line(),
                vec![locked("left"), locked("other"), locked("right")],
                kinds(),
            ),
        ),
    ];
    for (name, record) in wrong {
        assert_eq!(refusal(&record), Refusal::Kind(key(name)));
    }
    let carried = beside(carrying(), vec![locked("left")], vec![]);
    Deployment::closed(&UNITS, &carried).expect("a kind of the transport with its commitment");
}

/// What a unit declares under a name that has nothing but operations, one for each argument. The
/// reply to one has as many bytes as two to the power of the argument.
fn asking(name: &Key, arguments: &[BigUint]) -> Option<Declared> {
    let operation = |(place, argument): (usize, &BigUint)| {
        let count = 1_u64.checked_shl(argument.try_into().ok()?)?;
        Some(OperationDecl {
            key: OperationKey::Declared {
                key: key(&format!("ask.{place}")),
            },
            statics: OperationStatics {
                naturals: 0_u8.into(),
                types: vec![],
            },
            parameters: vec![Ty::Bytes],
            reply: slot(count),
        })
    };
    let operations = arguments.iter().enumerate().map(operation);
    let vocabulary = Vocabulary {
        operations: operations.collect::<Option<_>>()?,
        ..vocabulary(vec![], vec![])
    };
    Some(Declared::alone(name.clone(), vocabulary, vec![]))
}

/// The hash of a use answers each operation that its unit declares, whichever place it has, and a
/// unit that names no hash declares no operation.
#[test]
fn a_hash_answers_all_that_its_unit_declares() {
    const HASHED: Unit = Unit {
        name: "hashed",
        version: 1,
        part: Part::Protocol,
        opens: 1,
        meaning: MEANING,
        declares: |of, arguments, _| asking(of, arguments),
        function: |_| None,
    };
    const UNHASHED: Unit = Unit {
        name: "unhashed",
        opens: 0,
        ..HASHED
    };
    let units = [&TRANSPORT, &HASHED, &UNHASHED];
    let refused = |one: UnitUse| {
        let record = release::beside(&units, line(), vec![], vec![one]);
        Deployment::closed(&units, &record).err()
    };
    for answered in [&[][..], &[0], &[37], &[37, 5], &[5, 37, 0]] {
        assert_eq!(refused(used("one", "hashed", answered, &[HASH])), None);
    }
    for unanswered in [&[38][..], &[38, 5], &[5, 38], &[5, 38, 0], &[63]] {
        let refusal = refused(used("one", "hashed", unanswered, &[HASH]));
        assert_eq!(refusal, Some(Refusal::Unanswered(key("one"))));
    }
    assert_eq!(refused(used("one", "unhashed", &[], &[])), None);
    let refusal = refused(used("one", "unhashed", &[5], &[]));
    assert_eq!(refusal, Some(Refusal::Unanswered(key("one"))));
}

/// There is a pin for each use, and it has the digests of what the unit declares there and of what
/// the unit means.
#[test]
fn a_unit_is_what_its_pin_says() {
    for place in 0..=whole().pins.len() {
        let mut more = whole();
        more.pins.insert(place, more.pins[0].clone());
        assert_eq!(refusal(&more), Refusal::Pins);
    }
    let keys = ["line", "left", "right", "both", "other"].map(key);
    for (place, name) in keys.into_iter().enumerate() {
        let mut fewer = whole();
        fewer.pins.remove(place);
        assert_eq!(refusal(&fewer), Refusal::Pins);
        let mut other = whole();
        other.pins[place].declarations.0[31] ^= 1;
        assert_eq!(refusal(&other), Refusal::Declarations(name.clone()));
        let mut other = whole();
        other.pins[place].meaning.0[0] ^= 1;
        assert_eq!(refusal(&other), Refusal::Meaning(name));
    }
    // Each byte of a pin is compared.
    for byte in 0..32 {
        let mut other = whole();
        other.pins[0].declarations.0[byte] ^= 1;
        assert_eq!(refusal(&other), Refusal::Declarations(key("line")));
        let mut other = whole();
        other.pins[0].meaning.0[byte] ^= 1;
        assert_eq!(refusal(&other), Refusal::Meaning(key("line")));
    }
    // What the transport declares holds the capacity of a block, whatever its size is.
    for above in [1_u128, 1 << 32, 1 << 64] {
        let mut wider = whole();
        wider.capacity += above;
        assert_eq!(refusal(&wider), Refusal::Declarations(key("line")));
    }
}

/// A unit whose meaning has no digest here is served under no pin, in the part that it is for, and
/// the refusal says no more than that.
#[test]
fn a_unit_without_a_known_meaning_is_not_served() {
    let tree = used("one", "tree", &[2], &[HASH]);
    let field = used("one", "arithmetic", &[5, 1], &[]);
    let refused = |commitments, uses| {
        let record = release::beside(&LIBRARY, line(), commitments, uses);
        Deployment::closed(&LIBRARY, &record).expect_err("a meaning that is not known")
    };
    assert!(TREE.meaning.is_none());
    let unknown = refused(vec![tree.clone()], vec![]);
    assert_eq!(unknown, Refusal::Unserved(key("one")));
    for (commitments, uses) in [(vec![field], vec![]), (vec![], vec![tree])] {
        assert_eq!(refused(commitments, uses), Refusal::Use(key("one")));
    }
}

/// Two uses that declare one name are refused, since a program does not say which it means.
#[test]
fn a_name_is_declared_once() {
    static AGAIN: Unit = Unit {
        name: "again",
        version: 1,
        part: Part::Protocol,
        opens: 1,
        meaning: TRANSPORT.meaning,
        declares: |of, _, capacity| {
            let declared = (TRANSPORT.declares)(of, &[BigUint::from(1_u8)], capacity)?;
            let name = of.clone();
            Some(Declared { name, ..declared })
        },
        function: |_| None,
    };
    let mut record = beside(line(), vec![], vec![used("second", "again", &[], &[HASH])]);
    record.pins[1] = record.pins[0].clone();
    let refused = Deployment::closed(&[&TRANSPORT, &AGAIN], &record).expect_err("one name twice");
    let twice: Key = key("seed.slot");
    assert_eq!(refused, Refused::Twice(twice).into());
}

/// Two uses that declare under one name are refused, though they declare nothing: two of a unit
/// that has one name at every use, and one of it with one of another unit, where one comes right
/// after the other and where a use stands between them.
#[test]
fn a_deployment_declares_under_a_name_once() {
    let here = |name, unit| used(name, unit, &[], &[]);
    for unit in ["fixed", "same"] {
        let once = beside(line(), vec![], vec![here("a", unit)]);
        Deployment::closed(&UNITS, &once).expect("one use");
        for between in [vec![], vec![loose("b")]] {
            let twice = [vec![here("a", "fixed")], between, vec![here("c", unit)]].concat();
            let twice = beside(line(), vec![], twice);
            assert_eq!(refusal(&twice), Refused::Under(key("fixed")).into());
        }
    }
}

/// What a unit is written over is declared by a unit of the deployment in the same words, whichever
/// of the two stands first and whatever the part of the deployment is.
#[test]
fn a_unit_says_of_another_what_that_one_declares() {
    let words = |name: &str| Refusal::from(Refused::Over(key(name)));
    let others = || {
        vec![
            used("m", "kinds", &[], &[]),
            used("n", "typed", &[], &[HASH]),
        ]
    };
    let pair = || vec![locked("left"), locked("right")];
    // The unit that is written over the others stands before them, after them, as a commitment, and
    // as the transport, which is the first use of all.
    let placed = |number| {
        let over = |name| vec![used(name, "over", &[number], &[])];
        let commitment = used("left", "locked", &[number], &[HASH]);
        let carrier = used("line", "carrier", &[number], &[HASH]);
        [
            beside(line(), pair(), [over("a"), others()].concat()),
            beside(line(), pair(), [others(), over("z")].concat()),
            beside(line(), vec![commitment, locked("right")], others()),
            beside(carrier, pair(), others()),
        ]
    };
    for record in [placed(0), placed(4)].concat() {
        Deployment::closed(&UNITS, &record).expect("what the others declare");
    }
    let wrong = [
        (1, "read"),
        (2, "left"),
        (3, "left"),
        (5, "point"),
        (6, "ask"),
    ];
    for (number, name) in wrong {
        for record in placed(number) {
            assert_eq!(refusal(&record), words(name));
        }
    }
    // With no other unit nothing declares it.
    for (number, name) in [(0, "read"), (4, "point")] {
        let alone = beside(line(), vec![], vec![used("a", "over", &[number], &[])]);
        assert_eq!(refusal(&alone), words(name));
    }
}

/// The first digest of a pin is taken over what a unit declares, and then over all that this is
/// written over: a pin that Lean writes of a unit whose two are not the same is that of the unit
/// here.
#[test]
fn a_pin_of_lean_is_of_what_a_unit_declares_and_is_written_over() {
    let mut cases = deployments().into_iter();
    let case = cases.find(|case| case.name == "over-line");
    let case = case.expect("the line beside the unit that is written over it");
    let record: ClosedDeployment = decode(&case.bytes).expect("a deployment");
    Deployment::closed(&[&TRANSPORT, &OVER_LINE], &record).expect("the pins of Lean");
}

/// What a unit declares stands in what it is written over, in the order there.
#[test]
fn a_unit_is_written_over_what_it_declares() {
    let at = |number| {
        let each = used("one", "each", &[number], &[HASH]);
        beside(line(), vec![locked("left")], vec![each])
    };
    Deployment::closed(&UNITS, &at(0)).expect("all that it declares");
    let refused = Refused::Unit {
        name: key("each"),
        version: 1_u8.into(),
    };
    for number in 1..=5 {
        assert_eq!(refusal(&at(number)), refused.clone().into());
    }
}
