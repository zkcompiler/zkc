//! What a deployment and a deployed run are refused for, and the hash on its own.

use erat::{Deployment, Hash, Hashing, Use, World, hash_named};
use erat_cases::build::{byte_string, literal, rows, size};
use erat_cases::runs::{LIMIT, UseLine, hex, key};
use erat_code::{
    Atom, Body, Bytes, Def, Expression, Header, Interface, Key, KindDecl, KindOperation, NatExpr,
    OperationDecl, OperationKey, OperationStatics, Resolved, Signature, Statement, StaticArgs, Ty,
    TypeClass, UnitName, Vocabulary,
};
use erat_run::{Declared, End, Limit, Refused};

fn sha256() -> Option<&'static Hash> {
    Some(hash_named(&key("sha2-256.mgf1")).expect("a known hash"))
}

/// A use of a unit in the cases of the schemes, under a key.
fn library(name: &str, unit: &str) -> Use {
    let mut one = UseLine::first("schemes.txt", unit);
    one.key = key(name);
    Use {
        unit: one.supplied().expect("a use of the library"),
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
    let unit = UnitName {
        key: key("notes"),
        version: 1_u8.into(),
    };
    let declared = Declared::alone(vocabulary);
    let unit = erat_run::Use::new(&[], key("notes"), unit, vec![], declared);
    Use {
        unit: unit.expect("a unit that computes nothing"),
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
    let given = |strings: &[&[u8]], count| {
        let mut state = (hash.start)();
        strings.iter().for_each(|string| state.take(string));
        hex(&state.give(count))
    };
    // However an input is cut, its strings are hashed one after the other.
    for strings in [&[&b"bar"[..]][..], &[b"b", b"ar"], &[b"", b"ba", b"", b"r"]] {
        assert_eq!(given(strings, 50), whole);
    }
    for count in [0, 1, 31, 32, 33] {
        let start = &whole[..2 * count];
        let start = if start.is_empty() { "-" } else { start };
        assert_eq!(given(&[b"bar"], count), start);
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
}

/// No two uses declare one name: the first that both have is told, a function of the line, the type
/// of the digests of a hash tree and an operation.
#[test]
fn two_uses_of_one_declaration_are_refused() {
    let twice = |uses, name| {
        let refused = Deployment::new(vec![], uses).expect_err("uses that do not stand together");
        assert_eq!(refused, Refused::Twice(key(name)));
    };
    let line = |name| library(name, "transport");
    let tree = || library("entries", "tree");
    let notes = || hashing(vec![], vec![Ty::Bytes], byte_string(literal(32)));
    twice(vec![line("first"), line("second")], "seed.slot");
    twice(vec![tree(), tree()], "entries/tree.digest");
    twice(vec![notes(), notes()], "note");
    let both = vec![line("line"), tree(), notes()];
    assert!(Deployment::new(vec![], both).is_ok());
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
        (empty(), nothing_at_all(), below(257), false),
        (empty(), nothing_at_all(), row(below(256), 2), true),
        (empty(), nothing_at_all(), row(below(255), 2), false),
        (empty(), nothing_at_all(), row(below(257), 2), false),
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
        let deployment = Deployment::new(vec![], vec![one]).expect("one unit");
        let program = deployment.program(&code).expect("a program of the unit");
        let result = program.run(&mut World::new(&deployment), &[], &[], LIMIT);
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
        let deployment = Deployment::new(vec![], vec![one]).expect("a hash that gives bytes");
        let program = deployment
            .program(&code)
            .expect("a program of a known unit");
        let at = |limit| program.run(&mut World::new(&deployment), &[], &[], Limit(limit));
        assert_eq!(at(items), Ok(vec![]));
        assert_eq!(at(items - 1), Err(End::Refused(Refused::Limit)));
    }
}

/// A hash that gives fewer bytes than a reply has answers nothing, wherever the last of them
/// stands: in a sequence of bytes, in the last of some such, and in one whose written type speaks
/// of the position of a byte.
#[test]
fn a_hash_that_gives_too_few_bytes_is_refused() {
    #[derive(Debug)]
    struct Short;
    impl Hashing for Short {
        fn take(&mut self, _: &[u8]) {}
        fn give(&self, count: usize) -> Vec<u8> {
            vec![7; count.min(3)]
        }
        fn copied(&self) -> Box<dyn Hashing> {
            Box::new(Self)
        }
    }
    static SHORT: Hash = Hash {
        name: "short",
        most: 3,
        start: || Box::new(Short),
    };
    let index = |depth: u8| Atom::Index {
        depth: depth.into(),
    };
    // The items before an item and those after it are one less than all.
    let by_place = |length| {
        let one = |atom| (1, vec![atom], literal(0));
        let mut bound = size(vec![one(index(0)), one(index(1))]);
        bound.terms.extend(literal(257 - length).terms);
        rows(Ty::Bounded { bound }, length)
    };
    let bytes = |count| byte_string(literal(count));
    for (reply, accepted) in [
        (bytes(3), true),
        (bytes(4), false),
        (rows(bytes(1), 3), true),
        (rows(bytes(2), 2), false),
        (by_place(3), true),
        (by_place(4), false),
    ] {
        let mut one = hashing(vec![], vec![], reply.clone());
        one.hash = Some(&SHORT);
        let declared = &one.unit.declared.vocabulary;
        let code = performing(note(), &Ty::Bool, None, reply.clone(), declared);
        let deployment = Deployment::new(vec![], vec![one]).expect("a hash that gives bytes");
        let program = deployment.program(&code).expect("a program of the unit");
        let result = program.run(&mut World::new(&deployment), &[], &[], LIMIT);
        let refused = Err(End::Refused(Refused::NotBytes(note())));
        let expected = if accepted { Ok(vec![]) } else { refused };
        assert_eq!(result, expected, "{reply:?}");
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
/// of a deployment has hashes alone. A program takes a kind that the deployment has, in its words.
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
    let beside =
        |kinds| Deployment::new(kinds, vec![library("line", "transport")]).expect("a line");
    let deployment = beside(flag.kinds.clone());
    let asking = |operation: &OperationKey, reply, vocabulary: &Vocabulary| {
        performing(operation.clone(), &Ty::Bool, None, reply, vocabulary)
    };
    for (operation, reply, vocabulary) in
        [(coin, Ty::Bool, &core), (received.clone(), handle(), &flag)]
    {
        let code = asking(&operation, reply, vocabulary);
        let program = deployment
            .program(&code)
            .expect("a program of the deployment");
        let result = program.run(&mut World::new(&deployment), &[], &[], LIMIT);
        assert_eq!(result, Err(End::Refused(Refused::Operation(operation))));
    }
}

/// A program is run beside the kinds that it declares, whichever of them it is and whatever is said
/// of it in other words. Other kinds may stand beside them, in any order.
#[test]
fn a_kind_is_the_one_that_a_commitment_serves() {
    let named = |name: &str| KindDecl {
        key: key(name),
        statics: OperationStatics {
            naturals: 0_u8.into(),
            types: vec![],
        },
        payload: Ty::Bool,
        index: empty(),
        answer: Ty::Bool,
        read: key("read"),
        read_args: StaticArgs {
            naturals: vec![],
            families: vec![],
        },
    };
    let kinds = ["flag", "mark", "note"].map(named).to_vec();
    let vocabulary = Vocabulary {
        types: vec![],
        functions: vec![],
        operations: vec![],
        kinds: kinds.clone(),
    };
    let sample = OperationKey::Declared { key: key("sample") };
    let code = performing(sample, &Ty::Bool, None, Ty::Bool, &vocabulary);
    let beside = |kinds| {
        let deployment = Deployment::new(kinds, vec![library("line", "transport")]);
        deployment.expect("a line").program(&code).map(drop)
    };
    let more = [vec![named("other")], kinds.clone(), vec![named("more")]].concat();
    let mut turned = more.clone();
    turned.reverse();
    for served in [kinds.clone(), more, turned] {
        assert_eq!(beside(served), Ok(()));
    }
    let changes: [fn(&mut KindDecl); 7] = [
        |kind| kind.key = key("other"),
        |kind| kind.statics.naturals = 1_u8.into(),
        |kind| kind.payload = Ty::Nat,
        |kind| kind.index = Ty::Nat,
        |kind| kind.answer = Ty::Nat,
        |kind| kind.read = key("other"),
        |kind| kind.read_args.naturals.push(literal(1)),
    ];
    for (place, name) in ["flag", "mark", "note"].into_iter().enumerate() {
        let refused = Err(Refused::Kind(key(name)));
        for change in changes {
            let mut other = kinds.clone();
            change(&mut other[place]);
            assert_eq!(beside(other), refused);
        }
        let mut fewer = kinds.clone();
        fewer.remove(place);
        assert_eq!(beside(fewer), refused);
    }
}
