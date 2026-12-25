//! What a deployment and a deployed run are refused for, and the hash on its own.

use erat::{Deployment, Hash, Use, World, hash_named};
use erat_cases::runs::{HASHES, LIMIT, hex, key};
use erat_code::{
    Body, Bytes, Def, Expression, Header, Interface, Key, KindDecl, KindOperation, OperationDecl,
    OperationKey, OperationStatics, Resolved, Signature, Size, Statement, StaticArgs, Ty,
    TypeClass, Vocabulary,
};
use erat_run::{End, LIBRARY, Refused, TRANSPORT, TREE, Unit, byte_string, unit_named};
use num_bigint::BigUint;

fn literal(value: u32) -> Size {
    Size {
        terms: vec![erat_code::Term {
            coefficient: value.into(),
            atoms: vec![],
            exponent: Size { terms: vec![] },
        }],
    }
}

fn sha256() -> Option<&'static Hash> {
    Some(hash_named(&key("sha2-256.mgf1")).expect("a known hash"))
}

/// A use of a unit of the library with arguments that are each one.
fn used(name: &str, unit: &'static Unit, arguments: usize) -> Result<erat_run::Use, Refused> {
    let one = BigUint::from(1_u8);
    unit.used(key(name), vec![one.clone(); arguments], &one)
}

fn library(name: &str, unit: &'static Unit, arguments: usize) -> Use {
    Use {
        unit: used(name, unit, arguments).expect("a use that the unit takes"),
        hash: sha256(),
    }
}

/// A unit of one operation.
fn hashing(statics: Vec<TypeClass>, parameters: Vec<Ty>, reply: Ty) -> Use {
    let declared = Vocabulary {
        types: vec![],
        functions: vec![],
        operations: vec![OperationDecl {
            key: OperationKey::Declared { key: key("note") },
            statics: OperationStatics {
                naturals: 0_u8.into(),
                types: statics,
            },
            parameters,
            reply,
        }],
        kinds: vec![],
    };
    Use {
        unit: erat_run::Use {
            key: key("notes"),
            unit: &HASHES,
            arguments: vec![],
            declared,
        },
        hash: sha256(),
    }
}

fn handle() -> Ty {
    Ty::Handle {
        kind: key("flag"),
        naturals: vec![],
        types: vec![],
    }
}

fn not_bytes() -> Refused {
    Refused::NotBytes(OperationKey::Declared { key: key("note") })
}

#[test]
fn the_hash_is_mgf1_with_sha256() {
    let hash = sha256().expect("a hash");
    let whole = "382576a7841021cc28fc4c0948753fb8312090cea942ea4c4e735d10dc724b15\
                 5f9f6069f289d61daca0cb814502ef04eae1";
    assert_eq!(hex(&(hash.expand)(b"bar", 50)), whole);
    for count in [0, 1, 31, 32, 33] {
        let start = &whole[..2 * count];
        let start = if start.is_empty() { "-" } else { start };
        assert_eq!(hex(&(hash.expand)(b"bar", count)), start);
    }
}

#[test]
fn names_that_are_not_known_are_refused() {
    let other = key("sha2-256.other");
    let unknown = hash_named(&other).expect_err("no such hash");
    assert_eq!(unknown, Refused::Hash(other));
    for (name, version) in [
        ("transport", 2_u8),
        ("transport", 0),
        ("transports", 1),
        ("line", 1),
    ] {
        let refused = unit_named(&LIBRARY, &key(name), &version.into()).expect_err("no such unit");
        let (name, version) = (key(name), version.into());
        assert_eq!(refused, Refused::Unit { name, version });
    }
    // A unit takes a number of arguments.
    for (unit, arguments) in [(&TRANSPORT, 0), (&TRANSPORT, 2), (&TREE, 3), (&TREE, 5)] {
        let refused = used("use", unit, arguments).expect_err("another number of arguments");
        assert!(matches!(refused, Refused::Unit { .. }));
    }
}

#[test]
fn two_uses_of_one_declaration_are_refused() {
    let line = |name| library(name, &TRANSPORT, 1);
    let refused = Deployment::new(vec![line("first"), line("second")]).expect_err("two lines");
    assert_eq!(refused, Refused::Twice(key("seed.slot")));
    let both = vec![line("line"), library("tree", &TREE, 4)];
    assert!(Deployment::new(both).is_ok());
}

/// A hash is of data alone, and gives bytes.
#[test]
fn a_hash_of_what_is_not_bytes_is_refused() {
    let digest = || byte_string(literal(32));
    let first = || Ty::Parameter {
        position: 0_u8.into(),
        arguments: vec![],
    };
    let within = Ty::Tuple {
        items: vec![Ty::Nat, handle()],
    };
    let below = |bound| Ty::Bounded {
        bound: literal(bound),
    };
    for (one, accepted) in [
        (hashing(vec![], vec![Ty::Bytes], digest()), true),
        (hashing(vec![], vec![handle()], digest()), false),
        (hashing(vec![], vec![within], digest()), false),
        (
            hashing(vec![TypeClass::Data], vec![first()], digest()),
            true,
        ),
        (
            hashing(vec![TypeClass::Any], vec![first()], digest()),
            false,
        ),
        (hashing(vec![], vec![first()], digest()), false),
        (hashing(vec![], vec![], below(256)), true),
        (hashing(vec![], vec![], below(255)), false),
        (hashing(vec![], vec![], Ty::Bytes), false),
    ] {
        let deployment = Deployment::new(vec![one]);
        assert_eq!(deployment.err(), (!accepted).then(not_bytes));
    }
    // With no hash the unit is one like others.
    let mut one = hashing(vec![], vec![handle()], digest());
    one.hash = None;
    assert!(Deployment::new(vec![one]).is_ok());
}

/// A reply is of no more bytes than the limit of the run, and of no more items, those of no bytes
/// among them.
#[test]
fn a_reply_above_the_limit_is_refused() {
    let rows = |count, width| Ty::Sequence {
        item: Box::new(byte_string(literal(width))),
        length: literal(count),
    };
    for (reply, items) in [
        (byte_string(literal(100)), 100),
        (rows(100, 0), 100),
        (rows(10, 9), 100),
    ] {
        let one = hashing(vec![], vec![], reply.clone());
        let code = performing(
            OperationKey::Declared { key: key("note") },
            reply,
            one.unit.declared.clone(),
        );
        let deployment = Deployment::new(vec![one]).expect("a hash that gives bytes");
        let program = deployment
            .program(&code)
            .expect("a program of a known unit");
        let at = |limit| program.run(&mut World(&deployment), &[], &[], limit);
        assert_eq!(at(items), Ok(vec![]));
        assert_eq!(at(items - 1), Err(End::Refused(Refused::Limit)));
    }
}

/// A program of one operation at no argument.
fn performing(operation: OperationKey, reply: Ty, vocabulary: Vocabulary) -> Resolved {
    Resolved {
        code: Def {
            header: Header {
                vocabulary,
                families: vec![],
                interfaces: vec![],
                slots: vec![],
                packages: vec![],
            },
            signature: Signature {
                naturals: 0_u8.into(),
                parameters: vec![],
                result: Ty::Tuple { items: vec![] },
                interface: Interface {
                    keys: vec![operation.clone()],
                    parameters: vec![],
                },
            },
            body: Body {
                statements: vec![
                    Statement::Op {
                        r#type: reply,
                        key: operation,
                        statics: StaticArgs {
                            naturals: vec![],
                            families: vec![Ty::Bool],
                        },
                        arguments: vec![],
                    },
                    Statement::Compute {
                        r#type: Ty::Tuple { items: vec![] },
                        value: Expression::Tuple { items: vec![] },
                    },
                ],
                result: 0_u8.into(),
            },
        },
        naturals: 0_u8.into(),
        families: vec![],
        interfaces: vec![],
        slots: vec![],
        packages: vec![],
    }
}

/// A coin of the core and a message of a kind are answered by a package or by nothing: the world
/// of a deployment has hashes alone.
#[test]
fn an_operation_that_is_no_hash_is_refused() {
    let empty = || Vocabulary {
        types: vec![],
        functions: vec![],
        operations: vec![],
        kinds: vec![],
    };
    let flag = Vocabulary {
        kinds: vec![KindDecl {
            key: key("flag"),
            statics: OperationStatics {
                naturals: 0_u8.into(),
                types: vec![],
            },
            payload: Ty::Bool,
            index: Ty::Tuple { items: vec![] },
            answer: Ty::Bool,
            read: key("flag.read"),
            read_args: StaticArgs {
                naturals: vec![],
                families: vec![],
            },
        }],
        ..empty()
    };
    let received = OperationKey::OfKind {
        kind: key("flag"),
        operation: KindOperation::Receive,
    };
    let coin = OperationKey::Declared {
        key: Key(Bytes(b"coin".to_vec())),
    };
    let deployment = Deployment::new(vec![library("line", &TRANSPORT, 1)]).expect("a line");
    for (operation, reply, vocabulary) in [(coin, Ty::Bool, empty()), (received, handle(), flag)] {
        let code = performing(operation.clone(), reply, vocabulary);
        let program = deployment.program(&code).expect("a program of known units");
        let result = program.run(&mut World(&deployment), &[], &[], LIMIT);
        assert_eq!(result, Err(End::Refused(Refused::Operation(operation))));
    }
}
