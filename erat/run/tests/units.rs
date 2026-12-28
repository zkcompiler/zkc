//! Uses of units: which rows compute them, at which arguments, and with which declarations.

use erat_cases::runs::{UseLine, deployments, key};
use erat_code::{Key, KindDecl, OperationKey, UnitName, Vocabulary};
use erat_run::{Declared, End, LIBRARY, Part, Refused, Unit, Units, Use};
use num_bigint::BigUint;

/// A use of a unit at its version 1 in the cases.
fn case(unit: &str) -> UseLine {
    case_at(unit, 1)
}

/// A use of a unit at a version in the cases.
fn case_at(unit: &str, version: u32) -> UseLine {
    let file = match unit {
        "arithmetic" => "fields.txt",
        "prime_group" => "groups.txt",
        "tests" => "runs.txt",
        _ => "schemes.txt",
    };
    UseLine::first_at(file, unit, version)
}

/// A use of the cases at the units of the library, where the unit declares some things.
fn declaring(one: UseLine, declared: Declared) -> Result<Use, Refused> {
    let name = UnitName {
        key: one.unit,
        version: one.version,
    };
    Use::new(&LIBRARY, one.key, name, one.arguments, declared)
}

/// The kinds of messages of the first deployment in the cases that has some.
fn kinds() -> Vec<KindDecl> {
    let mut kinds = deployments("runs.txt").into_iter().map(|one| one.kinds);
    kinds
        .find(|kinds| kinds.len() > 1)
        .expect("a deployment with two kinds")
}

fn refusal(name: Key, version: impl Into<BigUint>) -> Refused {
    let version = version.into();
    Refused::Unit { name, version }
}

/// What computes a unit is found by the name and the version of the unit. One that declares a
/// function or a type is refused where nothing computes it, and one that declares neither is not.
#[test]
fn a_unit_is_computed_by_its_name_and_its_version() {
    let rows = |one: UseLine| {
        let computed = one.supplied().map(|one| one.computed());
        computed.map(|row| row.map(|row| (row.name, row.version)))
    };
    for (unit, version) in LIBRARY.map(|unit| (unit.name, unit.version)) {
        assert_eq!(rows(case_at(unit, version)), Ok(Some((unit, version))));
        for name in ["", &unit[1..], &format!("{unit}s"), &unit.to_uppercase()] {
            let mut one = case_at(unit, version);
            one.unit = key(name);
            assert_eq!(rows(one), Err(refusal(key(name), version)));
        }
        // Versions that no row has: the least, the one after the last, and numbers that a machine's
        // word of some bits would cut to the version of the row.
        let same = LIBRARY.iter().filter(|row| row.name == unit);
        let last = same.map(|row| row.version).max().expect("a row");
        let longer = [8, 32, 64].map(|bits| (1_u128 << bits) + u128::from(version));
        for other in [0, u128::from(last) + 1].into_iter().chain(longer) {
            let mut one = case_at(unit, version);
            one.version = other.into();
            assert_eq!(rows(one), Err(refusal(key(unit), other)));
        }
    }
    for (unit, version) in [("clear", 1_u8), ("clear", 2), ("clears", 1)] {
        let (unit, version) = (key(unit), version.into());
        let one = UseLine {
            unit,
            version,
            ..case("clear")
        };
        assert_eq!(rows(one), Ok(None));
    }
}

/// The line takes one argument, which is not zero.
#[test]
fn a_unit_takes_its_arguments() {
    let line = |arguments: &[u32]| {
        let arguments = arguments.iter().map(|one| (*one).into()).collect();
        let one = case("transport");
        UseLine { arguments, ..one }.supplied().map(drop)
    };
    for arguments in [[1], [256], [u32::MAX]] {
        assert_eq!(line(&arguments), Ok(()));
    }
    for arguments in [&[][..], &[0], &[1, 1], &[0, 1]] {
        assert_eq!(line(arguments), Err(refusal(key("transport"), 1_u8)));
    }
}

/// Each function that a unit declares is computed here, and its types are those that are computed
/// at its arguments, in their order. A unit may declare less than the functions that there are. It
/// declares no kind of messages.
#[test]
fn a_unit_declares_what_is_computed() {
    type Change = fn(&mut Vocabulary);
    let with_at = |unit: &str, version, change: Change| {
        let mut declared = case_at(unit, version).declared;
        change(&mut declared);
        declaring(case_at(unit, version), Declared::alone(declared)).map(drop)
    };
    let with = |unit: &str, change: Change| with_at(unit, 1, change);
    let refused: [(&str, Change); 19] = [
        ("arithmetic", |own| own.types.clear()),
        ("arithmetic", |own| own.types[0].coin = false),
        ("arithmetic", |own| own.types[0].key = key("elements")),
        ("arithmetic", |own| own.types.push(own.types[0].clone())),
        ("arithmetic", |own| own.functions[0].key = key("field.sub")),
        ("arithmetic", |own| {
            own.functions[1].key = key("frames.valid")
        }),
        ("prime_group", |own| own.types[0].coin = false),
        ("prime_group", |own| own.types[1].coin = true),
        ("prime_group", |own| own.types.reverse()),
        ("prime_group", |own| own.types.truncate(1)),
        ("transport", |own| own.functions[0].key = key("field.add")),
        ("transport", |own| {
            own.types = case("arithmetic").declared.types;
        }),
        ("tree", |own| own.types.clear()),
        ("tree", |own| own.types[0].coin = true),
        ("tree", |own| own.functions[0].key = key("tree.pack")),
        ("clear", |own| {
            own.functions = case("transport").declared.functions;
        }),
        ("clear", |own| {
            own.types = case("arithmetic").declared.types;
        }),
        ("clear", |own| own.kinds = kinds()),
        ("transport", |own| own.kinds = kinds()),
    ];
    for (unit, change) in refused {
        assert_eq!(with(unit, change), Err(refusal(key(unit), 1_u8)));
    }
    let taken: [(&str, Change); 5] = [
        ("arithmetic", |own| own.functions.truncate(1)),
        ("arithmetic", |own| own.functions.clear()),
        ("transport", |own| own.functions.reverse()),
        ("tree", |own| own.operations.clear()),
        ("clear", |own| {
            own.operations = case("tree").declared.operations;
        }),
    ];
    for (unit, change) in taken {
        assert_eq!(with(unit, change), Ok(()), "{unit}");
    }

    // What the first version of the arithmetic declares is computed at the second, and not the
    // other way.
    let first: Change = |own| *own = case("arithmetic").declared;
    let second: Change = |own| *own = case_at("arithmetic", 2).declared;
    let refused = |version: u32| Err(refusal(key("arithmetic"), version));
    assert_eq!(with_at("arithmetic", 2, first), Ok(()));
    assert_eq!(with_at("arithmetic", 1, second), refused(1));
    let inverse: Change = |own| own.functions[0].key = key("field.inv");
    assert_eq!(with_at("arithmetic", 2, inverse), refused(2));
}

/// What a unit declares stands in what it is written over, in the order there: each type, each
/// function and each operation. Other things may stand there before it and after it, and kinds of
/// messages.
#[test]
fn what_is_declared_stands_in_what_it_is_written_over() {
    // A type, two functions and an operation, and the same of other names.
    let (tests, tree) = (case("tests").declared, case("tree").declared);
    let own = Vocabulary {
        operations: tests.operations,
        ..case("arithmetic").declared
    };
    let other = Vocabulary {
        types: vec![],
        functions: case("transport").declared.functions,
        operations: tree.operations,
        kinds: vec![],
    };
    let over = |change: &dyn Fn(&mut Vocabulary)| {
        let mut fragment = own.clone();
        change(&mut fragment);
        let vocabulary = own.clone();
        let declared = Declared {
            vocabulary,
            fragment,
        };
        declaring(case("arithmetic"), declared).map(drop)
    };
    let taken: [&dyn Fn(&mut Vocabulary); 4] = [
        &|_| (),
        &|all| all.kinds = kinds(),
        &|all| {
            all.functions.extend(other.functions.clone());
            all.operations.extend(other.operations.clone());
        },
        &|all| {
            all.functions.insert(1, other.functions[0].clone());
            all.functions.insert(0, other.functions[1].clone());
            all.operations.insert(0, other.operations[0].clone());
        },
    ];
    for change in taken {
        assert_eq!(over(change), Ok(()));
    }
    let refused: [&dyn Fn(&mut Vocabulary); 7] = [
        &|all| all.types.clear(),
        &|all| all.functions.truncate(1),
        &|all| all.functions.reverse(),
        &|all| all.functions.push(own.functions[0].clone()),
        &|all| all.functions[1].guarded = true,
        &|all| all.operations.clear(),
        &|all| all.operations = other.operations.clone(),
    ];
    for (place, change) in refused.into_iter().enumerate() {
        let refused = Err(refusal(key("arithmetic"), 1_u8));
        assert_eq!(over(change), refused, "the change at {place}");
    }
}

/// A unit that computes a function of any name.
static ANY: Unit = Unit {
    name: "any",
    version: 1,
    part: Part::Protocol,
    meaning: None,
    types: |_, _| Some(vec![]),
    function: |_, _| Some(|_| Err(End::Reject)),
};

/// No unit declares a function or an operation under the name of one of the core, which a program
/// that names it would take. An operation may have the name of a function of the core, and a
/// function that of an operation.
#[test]
fn a_name_of_the_core_is_declared_by_no_unit() {
    let declaring = |function: &str, operation: &str| {
        let mut own = case("transport").declared;
        own.functions.truncate(1);
        own.functions[0].key = key(function);
        let operation = key(operation);
        own.operations[0].key = OperationKey::Declared { key: operation };
        let name = UnitName {
            key: key("any"),
            version: 1_u8.into(),
        };
        let one = Use::new(&[&ANY], key("any"), name, vec![], Declared::alone(own));
        Units::new(vec![], vec![one.expect("a use")]).map(drop)
    };
    let refused = |name: &str| Err(Refused::Core(key(name)));
    for name in ["nat.lt", "data.eq", "bounded.of", "sequence.update"] {
        assert_eq!(declaring(name, "ask"), refused(name));
        assert_eq!(declaring("compute", name), Ok(()));
    }
    for name in [
        "coin",
        "send",
        "sample",
        "sendTo",
        "getCoin",
        "receive",
        "receiveFrom",
    ] {
        assert_eq!(declaring("compute", name), refused(name));
        assert_eq!(declaring(name, "ask"), Ok(()));
    }
}

/// No two units declare one type, one function or one operation, and the first that two declare is
/// told. Things of two sorts may have one name, and so may a kind of messages beside the units.
#[test]
fn a_name_is_declared_by_one_unit() {
    type Change = fn(&mut Vocabulary);
    let whole: Change = |_| ();
    let one = |(unit, change): (&str, Change)| {
        let mut declared = case(unit).declared;
        change(&mut declared);
        declaring(case(unit), Declared::alone(declared)).expect("a use")
    };
    let beside =
        |kinds, uses: [(&str, Change); 2]| Units::new(kinds, uses.map(one).into()).map(drop);
    let both = |uses| beside(vec![], uses);
    let twice = |unit, change, name| {
        let refused = Err(Refused::Twice(key(name)));
        assert_eq!(both([(unit, whole), (unit, change)]), refused);
        assert_eq!(both([(unit, change), (unit, whole)]), refused);
    };
    twice("arithmetic", |own| own.functions.clear(), "field");
    let fields = both([("arithmetic", whole), ("prime_group", whole)]);
    assert_eq!(fields, Err(Refused::Twice(key("field"))));
    let versions = [1, 2].map(|version| case_at("arithmetic", version).supplied());
    let versions = versions.into_iter().collect::<Result<_, _>>();
    let versions = Units::new(vec![], versions.expect("two uses")).map(drop);
    assert_eq!(versions, Err(Refused::Twice(key("field"))));
    twice("transport", |own| own.operations.clear(), "seed.slot");
    twice("transport", |own| own.functions.clear(), "line.hash");
    twice(
        "transport",
        |own| drop(own.functions.remove(0)),
        "frames.valid",
    );
    let of_the_name = |own: &mut Vocabulary| {
        own.operations[0].key = OperationKey::Declared {
            key: key("seed.slot"),
        };
        own.operations.truncate(1);
    };
    let mut named = kinds();
    named[0].key = key("seed.slot");
    for kinds in [vec![], named] {
        let uses = [("transport", whole), ("tree", of_the_name)];
        assert_eq!(beside(kinds, uses), Ok(()));
    }
}
