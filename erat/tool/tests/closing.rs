//! What the record of a deployment is refused for, at the units of the library and at units of the
//! tests that declare kinds of messages and commit to them.

use erat::{Deployment, Refusal};
use erat_cases::build::{empty, literal, no_statics};
use erat_cases::deployments;
use erat_cases::release::{self, HASH, line, used};
use erat_cases::runs::key;
use erat_code::{
    Carrier, ClosedDeployment, Digest, FunctionDecl, Key, KindDecl, OperationDecl, OperationKey,
    OperationStatics, StaticSignature, Ty, UnitUse, Vocabulary, decode,
};
use erat_run::{Declared, End, LIBRARY, Part, Refused, TRANSPORT, TREE, Unit};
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

/// What a unit declares that has nothing but kinds and the function that reads them all.
fn declared(kinds: Vec<KindDecl>) -> Option<Declared> {
    let read = kinds.first().map(|kind| FunctionDecl {
        key: kind.read.clone(),
        statics: StaticSignature {
            naturals: 0_u8.into(),
            families: vec![],
        },
        parameters: vec![kind.payload.clone(), kind.index.clone()],
        result: kind.answer.clone(),
        guarded: false,
        statement_only: false,
    });
    let vocabulary = Vocabulary {
        types: vec![],
        functions: read.into_iter().collect(),
        operations: vec![],
        kinds,
    };
    Some(Declared {
        vocabulary,
        primitives: vec![],
    })
}

/// A unit of the protocol that declares two kinds.
static KINDS: Unit = Unit {
    name: "kinds",
    version: 1,
    part: Part::Protocol,
    opens: 0,
    meaning: MEANING,
    declares: |_, arguments, _| match arguments {
        [] => declared(vec![kind("left"), kind("right")]),
        _ => None,
    },
    function: |_| None,
};

/// A unit of the protocol that takes one argument and declares nothing.
static LOOSE: Unit = Unit {
    name: "loose",
    version: 1,
    part: Part::Protocol,
    opens: 0,
    meaning: MEANING,
    declares: |_, arguments, _| match arguments {
        [_] => declared(vec![]),
        _ => None,
    },
    function: |_| None,
};

/// A commitment that leaves its hash open.
static LOCKED: Unit = Unit {
    name: "locked",
    version: 1,
    part: Part::Commitment,
    opens: 1,
    meaning: MEANING,
    declares: |_, arguments, _| match arguments {
        [] => declared(vec![]),
        _ => None,
    },
    function: |_| None,
};

/// A transport that declares a kind.
static CARRYING: Unit = Unit {
    name: "carrying",
    version: 1,
    part: Part::Transport,
    opens: 0,
    meaning: MEANING,
    declares: |_, arguments, _| match arguments {
        [] => declared(vec![kind("left")]),
        _ => None,
    },
    function: |_| None,
};

static UNITS: [&Unit; 6] = [&TRANSPORT, &TREE, &KINDS, &LOOSE, &LOCKED, &CARRYING];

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

/// What a unit declares that has nothing but operations, one for each argument. The reply to one
/// has as many bytes as two to the power of the argument.
fn asking(arguments: &[BigUint]) -> Option<Declared> {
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
            reply: Ty::Sequence {
                item: Box::new(Ty::Bounded {
                    bound: literal(256),
                }),
                length: literal(count),
            },
        })
    };
    let operations = arguments.iter().enumerate().map(operation);
    let mut declared = declared(vec![])?;
    declared.vocabulary.operations = operations.collect::<Option<_>>()?;
    Some(declared)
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
        declares: |_, arguments, _| asking(arguments),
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
        declares: |key, _, capacity| (TRANSPORT.declares)(key, &[BigUint::from(1_u8)], capacity),
        function: |_| None,
    };
    let mut record = beside(line(), vec![], vec![used("second", "again", &[], &[HASH])]);
    record.pins[1] = record.pins[0].clone();
    let refused = Deployment::closed(&[&TRANSPORT, &AGAIN], &record).expect_err("one name twice");
    let twice: Key = key("seed.slot");
    assert_eq!(refused, Refused::Twice(twice).into());
}
