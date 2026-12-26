//! What a deployment and a deployed run are refused for, and the hash on its own.

use erat::{Deployment, Hash, Use, World, hash_named};
use erat_cases::runs::{HASHES, LIMIT, hex, key};
use erat_code::{
    Body, Bytes, Def, Expression, Header, Interface, Key, KindDecl, KindOperation, NatExpr,
    OperationDecl, OperationKey, OperationStatics, Resolved, Signature, Size, Statement,
    StaticArgs, Ty, TypeClass, Vocabulary,
};
use erat_run::{
    Declared, End, LIBRARY, Limit, Refused, TRANSPORT, TREE, Unit, byte_string, unit_named,
};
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
    let vocabulary = Vocabulary {
        types: vec![],
        functions: vec![],
        operations: vec![OperationDecl {
            key: note(),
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
            declared: Declared::alone(key("notes"), vocabulary, vec![]),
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

fn note() -> OperationKey {
    OperationKey::Declared { key: key("note") }
}

fn empty() -> Ty {
    Ty::Tuple { items: vec![] }
}

fn nothing_at_all() -> Expression {
    Expression::Tuple { items: vec![] }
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
    for name in [
        "sha2-256.other",
        "sha2-256.mgf1x",
        "sha2-256.mgf",
        "SHA2-256.MGF1",
        "",
    ] {
        let unknown = hash_named(&key(name)).expect_err("no such hash");
        assert_eq!(unknown, Refused::Hash(key(name)));
    }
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
    for (unit, arguments) in [(&TRANSPORT, 0), (&TRANSPORT, 2), (&TREE, 0), (&TREE, 2)] {
        let refused = used("use", unit, arguments).expect_err("another number of arguments");
        assert!(matches!(refused, Refused::Unit { .. }));
    }
}

/// No two uses declare under one name, and no two declare one name.
#[test]
fn two_uses_of_one_declaration_are_refused() {
    let refused = |uses| Deployment::new(uses).expect_err("uses that do not stand together");
    let line = |name| library(name, &TRANSPORT, 1);
    let two = refused(vec![line("first"), line("second")]);
    assert_eq!(two, Refused::Under(key("transport")));
    let mut other = line("second");
    other.unit.declared.name = key("other");
    let two = refused(vec![line("first"), other]);
    assert_eq!(two, Refused::Twice(key("seed.slot")));
    let both = vec![line("line"), library("tree", &TREE, 1)];
    assert!(Deployment::new(both).is_ok());
    // A tree declares its hashes under the key of its use, and so does its name stand there: two
    // uses of it are two trees.
    let tree = |name| library(name, &TREE, 1);
    assert!(Deployment::new(vec![tree("first"), tree("second")]).is_ok());
    let two = refused(vec![tree("first"), tree("first")]);
    assert_eq!(two, Refused::Under(key("first/tree")));
}

/// An operation has an input where it takes data and its reply is bytes, at the types that it is
/// asked at: one that is declared at any type has an input at a type of data and none at a type
/// that may hold a handle.
#[test]
fn a_hash_of_what_is_not_bytes_is_refused() {
    let digest = || byte_string(literal(32));
    let below = |bound| Ty::Bounded {
        bound: literal(bound),
    };
    let row = |item, length| Ty::Sequence {
        item: Box::new(item),
        length: literal(length),
    };
    let either = |ty| Ty::Variant {
        cases: vec![empty(), ty],
    };
    // Values made of the nearest one, which is the empty tuple; the next one is a natural.
    let nothing = || Expression::Sequence { items: vec![] };
    let first = || Expression::Inject {
        position: 0_u8.into(),
        payload: 0_u8.into(),
    };
    let named = || Expression::NamedHandle {
        kind: key("flag"),
        statics: StaticArgs {
            naturals: vec![],
            families: vec![],
        },
        name: 1_u8.into(),
    };
    for (at, value, reply, accepted) in [
        (row(Ty::Bool, 0), nothing(), digest(), true),
        (row(handle(), 0), nothing(), digest(), true),
        (either(Ty::Bool), first(), digest(), true),
        (either(handle()), first(), digest(), false),
        (handle(), named(), digest(), false),
        (empty(), nothing_at_all(), below(256), true),
        (empty(), nothing_at_all(), below(255), false),
        (empty(), nothing_at_all(), Ty::Bytes, false),
        (empty(), nothing_at_all(), row(Ty::Bool, 0), true),
        (empty(), nothing_at_all(), row(Ty::Bool, 1), false),
        (empty(), nothing_at_all(), either(below(256)), false),
    ] {
        let parameter = Ty::Parameter {
            position: 0_u8.into(),
            arguments: vec![],
        };
        let one = hashing(vec![TypeClass::Any], vec![parameter], reply.clone());
        let code = performing(
            note(),
            &at,
            Some(value),
            reply.clone(),
            &one.unit.declared.vocabulary,
        );
        let deployment = Deployment::new(vec![one]).expect("one unit");
        let program = deployment.program(&code).expect("a program of the unit");
        let result = program.run(&mut World(&deployment), &[], &[], LIMIT);
        let refused = Err(End::Refused(Refused::NotBytes(note())));
        let expected = if accepted { Ok(vec![]) } else { refused };
        assert_eq!(result, expected, "{at:?} to {reply:?}");
    }
}

/// A reply is of no more bytes than the limit of the run, and of no more items, those of no bytes
/// among them.
#[test]
fn a_reply_above_the_limit_is_refused() {
    let repeated = |count, item| Ty::Sequence {
        item: Box::new(item),
        length: literal(count),
    };
    let rows = |count, width| repeated(count, byte_string(literal(width)));
    for (reply, items) in [
        (byte_string(literal(100)), 100),
        (rows(100, 0), 100),
        (rows(10, 9), 100),
        (repeated(10, rows(9, 0)), 100),
    ] {
        let one = hashing(vec![], vec![], reply.clone());
        let code = performing(
            note(),
            &Ty::Bool,
            None,
            reply,
            &one.unit.declared.vocabulary,
        );
        let deployment = Deployment::new(vec![one]).expect("a hash that gives bytes");
        let program = deployment
            .program(&code)
            .expect("a program of a known unit");
        let at = |limit| program.run(&mut World(&deployment), &[], &[], Limit(limit));
        assert_eq!(at(items), Ok(vec![]));
        assert_eq!(at(items - 1), Err(End::Refused(Refused::Limit)));
    }
}

/// A program that performs an operation at a type, on a value if one is given. In the scope of the
/// value are the empty tuple, which is the nearest, and a natural.
fn performing(
    operation: OperationKey,
    at: &Ty,
    value: Option<Expression>,
    reply: Ty,
    vocabulary: &Vocabulary,
) -> Resolved {
    let compute = |ty: &Ty, value| Statement::Compute {
        r#type: ty.clone(),
        value,
    };
    let zero = Expression::Natural {
        value: NatExpr::Literal { value: 0_u8.into() },
    };
    let arguments = value.iter().map(|_| 0_u8.into()).collect();
    let mut statements = vec![compute(&Ty::Nat, zero), compute(&empty(), nothing_at_all())];
    statements.extend(value.map(|value| compute(at, value)));
    statements.extend([
        Statement::Op {
            r#type: reply,
            key: operation.clone(),
            statics: StaticArgs {
                naturals: vec![],
                families: vec![at.clone()],
            },
            arguments,
        },
        compute(&empty(), nothing_at_all()),
    ]);
    Resolved {
        code: Def {
            header: Header {
                vocabulary: vocabulary.clone(),
                families: vec![],
                interfaces: vec![],
                slots: vec![],
                packages: vec![],
            },
            signature: Signature {
                naturals: 0_u8.into(),
                parameters: vec![],
                result: empty(),
                interface: Interface {
                    keys: vec![operation],
                    parameters: vec![],
                },
            },
            body: Body {
                statements,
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
    let core = Vocabulary {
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
            index: empty(),
            answer: Ty::Bool,
            read: key("flag.read"),
            read_args: StaticArgs {
                naturals: vec![],
                families: vec![],
            },
        }],
        ..core.clone()
    };
    let received = OperationKey::OfKind {
        kind: key("flag"),
        operation: KindOperation::Receive,
    };
    let coin = OperationKey::Declared {
        key: Key(Bytes(b"coin".to_vec())),
    };
    let deployment = Deployment::new(vec![library("line", &TRANSPORT, 1)]).expect("a line");
    for (operation, reply, vocabulary) in [(coin, Ty::Bool, core), (received, handle(), flag)] {
        let code = performing(operation.clone(), &Ty::Bool, None, reply, &vocabulary);
        let program = deployment.program(&code).expect("a program of known units");
        let result = program.run(&mut World(&deployment), &[], &[], LIMIT);
        assert_eq!(result, Err(End::Refused(Refused::Operation(operation))));
    }
}
