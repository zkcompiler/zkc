//! The digests of a commitment: the values of a type that its unit declares under the key of a use,
//! each a string of so many bytes, and the two functions between a digest and its bytes.

use erat_cases::build::{
    byte_string, called, compute, doing, empty, literal, program, run_with, tuple,
};
use erat_cases::runs::{LIMIT, key};
use erat_code::{
    Canonical, FunctionDecl, Resolved, StaticSignature, Ty, TypeDecl, UnitName, Vocabulary,
};
use erat_run::{Declared, End, FLAT, Limit, Refused, Run, TREE, Unit, Units, Use, Value};
use num_bigint::BigUint;
use std::rc::Rc;

/// The type of the digests of a use of a unit.
fn digest(of: &Unit, at: &str) -> Ty {
    let key = key(&format!("{at}/{}.digest", of.name));
    Ty::Primitive { key }
}

/// What a unit declares of digests of so many bytes under the key of a use: their type, and the
/// functions between a digest and its bytes.
fn declared(unit: &Unit, at: &str, width: u64) -> Vocabulary {
    let function = |name: &str, parameter: Ty, result: Ty| FunctionDecl {
        key: key(&format!("{at}/{}.{name}", unit.name)),
        statics: StaticSignature {
            naturals: 0_u8.into(),
            families: vec![],
        },
        parameters: vec![parameter],
        result,
        guarded: false,
        statement_only: false,
    };
    let (bytes, digest) = (byte_string(literal(width)), digest(unit, at));
    let Ty::Primitive { key } = digest.clone() else {
        panic!("a primitive type");
    };
    Vocabulary {
        types: vec![TypeDecl { key, coin: false }],
        functions: vec![
            function("pack", bytes.clone(), digest.clone()),
            function("unpack", digest, bytes),
        ],
        operations: vec![],
        kinds: vec![],
    }
}

/// A use of a unit under a key, with what it declares there.
fn used(unit: &'static Unit, at: &str, width: BigUint, own: Vocabulary) -> Result<Use, Refused> {
    let name = UnitName {
        key: key(unit.name),
        version: unit.version.into(),
    };
    let declared = Declared::alone(own);
    Use::new(&[unit], key(at), name, vec![width], declared)
}

/// The units of some uses under their keys, each of a unit at digests of so many bytes.
fn units(uses: &[(&'static Unit, &str, u64)]) -> Units {
    let one = |(unit, at, width): &(&'static Unit, &str, u64)| {
        let own = declared(unit, at, *width);
        used(unit, at, (*width).into(), own).expect("a use that the unit takes")
    };
    Units::new(vec![], uses.iter().map(one).collect()).expect("units that stand together")
}

/// The program that gives a function of a use of its one argument.
fn applied(own: Vocabulary, name: &str) -> Resolved {
    let function = own.functions.iter().find(|one| one.key == key(name));
    let function = function.expect("a function of the unit").clone();
    let [parameter] = &function.parameters[..] else {
        panic!("one parameter");
    };
    let value = called(name, vec![], vec![], &[0]);
    let given = compute(function.result.clone(), value);
    let mut code = program(parameter.clone(), 0, vec![given]);
    code.code.signature.result = function.result;
    code.code.header.vocabulary = own;
    code
}

/// The end of a run that gives its argument, a digest, back.
fn echoed(unit: &'static Unit, width: u64, argument: &[u8], limit: Limit) -> Run<Vec<u8>> {
    let mut code = program(digest(unit, "at"), 0, vec![]);
    code.code.header.vocabulary = declared(unit, "at", width);
    run_with(
        &units(&[(unit, "at", width)]),
        &code,
        &[],
        &[argument],
        limit,
    )
}

/// The format of the sequence of some bytes, each a natural.
fn naturals(bytes: &[u8]) -> Vec<u8> {
    let mut out = vec![];
    bytes
        .iter()
        .for_each(|byte| BigUint::from(*byte).write(&mut out));
    out
}

/// Some strings of so many bytes: the least, the greatest, and two whose ends are not alike.
fn strings(width: u8) -> [Vec<u8>; 4] {
    let length = width.into();
    [
        vec![0; length],
        vec![255; length],
        (0..width).collect(),
        (0..width).rev().collect(),
    ]
}

/// A digest is written as its bytes, in their order, and has them again.
#[test]
fn a_digest_is_its_bytes() {
    for unit in [&TREE, &FLAT] {
        for width in [1, 2, 32] {
            let units = units(&[(unit, "at", width.into())]);
            let at = |name: &str, argument: &[u8]| {
                let name = format!("at/{}.{name}", unit.name);
                let code = applied(declared(unit, "at", width.into()), &name);
                run_with(&units, &code, &[], &[argument], LIMIT)
            };
            for bytes in strings(width) {
                let long = naturals(&bytes);
                assert_eq!(at("pack", &long).as_ref(), Ok(&bytes));
                assert_eq!(at("unpack", &bytes), Ok(long));
            }
        }
    }
}

/// A string of another length is not packed, though a zero more or one less at its end is the same
/// natural. Lean's check refuses code that packs one, and a run of it ends in a fault.
#[test]
fn a_string_of_another_length_is_not_packed() {
    for unit in [&TREE, &FLAT] {
        let (units, name) = (units(&[(unit, "at", 2)]), format!("at/{}.pack", unit.name));
        let packed = |bytes: &[u8]| {
            let mut code = applied(declared(unit, "at", 2), &name);
            let length = literal(bytes.len().try_into().expect("a short string"));
            code.code.signature.parameters = vec![byte_string(length)];
            run_with(&units, &code, &[], &[&naturals(bytes)], LIMIT)
        };
        assert_eq!(packed(&[7, 0]), Ok(vec![7, 0]));
        for bytes in [&[7][..], &[7, 0, 0]] {
            let end = packed(bytes);
            assert!(matches!(end, Err(End::Fault(_))), "{bytes:?}: {end:?}");
        }
    }
}

/// Each string of the bytes of a digest is one, and no shorter or longer string is.
#[test]
fn a_digest_has_so_many_bytes() {
    let none = Err(End::Refused(Refused::Argument(0)));
    for unit in [&TREE, &FLAT] {
        for bytes in strings(32) {
            let echoed = |bytes: &[u8]| echoed(unit, 32, bytes, LIMIT);
            assert_eq!(echoed(&bytes), Ok(bytes.clone()));
            assert_eq!(echoed(&bytes[1..]), none);
            assert_eq!(echoed(&[&bytes[..], &[0]].concat()), none);
        }
    }
}

/// A natural that the bytes of a digest do not hold is none. No function of the units has one, so it
/// is asked of what makes a value.
#[test]
fn a_natural_of_more_bytes_is_no_digest() {
    let types = (TREE.types)(&key("at"), &[2_u8.into()]).expect("a use that the unit takes");
    let [ty] = &types[..] else {
        panic!("one type");
    };
    let made = |natural: u32| Value::primitive(&Rc::new(ty.clone()), natural, LIMIT);
    assert!(made(65_535).is_ok());
    for natural in [65_536, 1 << 24] {
        assert!(matches!(made(natural), Err(End::Fault(_))));
    }
}

/// No coin of a digest is drawn, from however many bytes.
#[test]
fn a_digest_has_no_coin() {
    let (one, digest) = (units(&[(&TREE, "at", 2)]), digest(&TREE, "at"));
    let coin = Ty::Variant {
        cases: vec![empty(), digest.clone()],
    };
    let decoded = called("coin.decode", vec![], vec![digest], &[0]);
    let mut code = program(Ty::Bytes, 0, vec![compute(coin.clone(), decoded)]);
    code.code.signature.result = coin;
    code.code.header.vocabulary = declared(&TREE, "at", 2);
    for length in 0..64 {
        let argument = [vec![length], vec![1; length.into()]].concat();
        let drawn = run_with(&one, &code, &[], &[&argument], LIMIT);
        assert_eq!(drawn, Ok(vec![0]), "{length}");
    }
}

/// A commitment takes one argument, a number of bytes that is not zero and that a `usize` holds.
#[test]
fn a_commitment_takes_the_bytes_of_a_digest() {
    let own = || declared(&TREE, "at", 32);
    let taken = |arguments: Vec<BigUint>| {
        [&TREE, &FLAT].map(|unit| {
            let types = (unit.types)(&key("at"), &arguments);
            types.map(|types| types.iter().map(|ty| ty.width).collect())
        })
    };
    for width in [1, 32, 4097, usize::MAX] {
        assert_eq!(
            taken(vec![width.into()]),
            [(); 2].map(|()| Some(vec![width]))
        );
        assert!(used(&TREE, "at", width.into(), own()).is_ok());
    }
    let far = BigUint::from(usize::MAX) + 1_u8;
    for width in [0_u8.into(), far.clone(), far + 32_u8] {
        assert_eq!(taken(vec![width.clone()]), [None, None]);
        let refused = used(&TREE, "at", width, own());
        assert!(matches!(refused, Err(Refused::Unit { .. })));
    }
    for arguments in [vec![], vec![32_u8.into(), 1_u8.into()]] {
        assert_eq!(taken(arguments), [None, None]);
    }
}

/// A number of bytes that no memory holds is refused by the limit of the run, before a digest is
/// looked at. Without a limit a shorter string is no digest, as any is.
#[test]
fn a_digest_longer_than_any_memory_is_not_made() {
    let echoed = |argument: &[u8], limit| echoed(&TREE, u64::MAX, argument, limit);
    assert_eq!(echoed(&[1; 32], LIMIT), Err(End::Refused(Refused::Limit)));
    let none = Err(End::Refused(Refused::Argument(0)));
    assert_eq!(echoed(&[1; 32], Limit(usize::MAX)), none);
}

/// The names of a use stand under its key. So two uses of one unit have two types, each with its own
/// bytes, and the functions of a use give its own.
#[test]
fn two_uses_have_digests_of_their_own() {
    let both = units(&[(&TREE, "left", 1), (&TREE, "right", 2), (&FLAT, "third", 3)]);
    for (unit, name, width) in [(&TREE, "left", 1), (&TREE, "right", 2), (&FLAT, "third", 3)] {
        let own = declared(unit, name, width);
        let bytes = &[200, 0, 7][..usize::try_from(width).expect("a short digest")];
        let pack = format!("{name}/{}.pack", unit.name);
        let packed = run_with(&both, &applied(own, &pack), &[], &[&naturals(bytes)], LIMIT);
        assert_eq!(packed.as_deref(), Ok(bytes));
    }
    let of_another = |name: &str| used(&TREE, "left", 1_u8.into(), declared(&TREE, name, 1));
    assert!(of_another("left").is_ok());
    for name in ["right", "", "lef", "leftt", "left/left"] {
        let refused = of_another(name);
        assert!(matches!(refused, Err(Refused::Unit { .. })), "{name}");
    }
    // The names of no function of this use, one of them that of a use with a key as long.
    for name in [
        &b"next/tree.pack"[..],
        b"tree.pack",
        b"left",
        b"left/",
        b"left.tree.pack",
        b"left/flat.pack",
    ] {
        assert!((TREE.function)(&key("left"), name).is_none());
    }
    assert!((TREE.function)(&key("left"), b"left/tree.pack").is_some());
}

/// The limit is asked of the bytes of a digest, so each is refused where one is: by a program that
/// writes nothing, whose result no limit refuses. One that packs or unpacks a digest holds it as a
/// sequence too, which has as many items.
#[test]
fn a_digest_above_the_limit_is_refused() {
    let units = units(&[(&TREE, "at", 32)]);
    for bytes in strings(32) {
        // The result is left out, since the format of a sequence of bytes is longer than they are.
        let at = |name: &str, argument: &[u8], limit| {
            let mut code = applied(declared(&TREE, "at", 32), name);
            code.code.body.statements.push(compute(empty(), tuple(&[])));
            code.code.signature.result = empty();
            run_with(&units, &code, &[], &[argument], Limit(limit))
        };
        let packed = |limit| at("at/tree.pack", &naturals(&bytes), limit);
        let unpacked = |limit| at("at/tree.unpack", &bytes, limit);
        let read = |limit| {
            let mut code = doing(digest(&TREE, "at"), 0, vec![]);
            code.code.header.vocabulary = declared(&TREE, "at", 32);
            run_with(&units, &code, &[], &[&bytes], Limit(limit))
        };
        assert_eq!(
            [read(32), packed(32), unpacked(32)],
            [(); 3].map(|()| Ok(vec![]))
        );
        for refused in [read(31), packed(31), unpacked(31)] {
            assert_eq!(refused, Err(End::Refused(Refused::Limit)));
        }
    }
}
