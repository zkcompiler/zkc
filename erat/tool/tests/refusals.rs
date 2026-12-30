//! What a deployment and a deployed run are refused for, and the hash on its own.

mod uses;

use erat::{Deployment, Hash, Hashing, Refusal, Use, World, hash_named};
use erat_cases::build::{
    byte_string, compute, constant, empty, index, kind, literal, natural, no_statics,
    no_vocabulary, positions, program, rows, size, tuple, uncomputed,
};
use erat_cases::hex;
use erat_cases::release::HASH;
use erat_cases::runs::{LIMIT, UseLine, key};
use erat_code::{
    Expression, KindDecl, KindOperation, OperationDecl, OperationKey, OperationStatics, Resolved,
    Statement, StaticArgs, Ty, TypeClass, Vocabulary,
};
use erat_run::{End, Limit, Refused};
use uses::use_of;

fn sha256() -> &'static Hash {
    hash_named(&key(HASH)).expect("a known hash")
}

/// A use of a unit in the cases of the schemes, under a key.
fn library(name: &str, unit: &str) -> Use {
    let mut one = UseLine::first("schemes.txt", unit);
    one.key = key(name);
    use_of(&one)
}

/// A unit of one operation.
fn hashing(statics: Vec<TypeClass>, parameters: Vec<Ty>, reply: Ty) -> Use {
    let operation = OperationDecl {
        key: note(),
        statics: OperationStatics {
            naturals: 0_u8.into(),
            types: statics,
        },
        parameters,
        reply,
    };
    Use {
        unit: uncomputed("notes", vec![operation]),
        hash: Some(sha256()),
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

#[test]
fn the_hash_is_mgf1_with_sha256() {
    let hash = sha256();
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
        assert_eq!(unknown, Refusal::Hash(key(name)));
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
        statics: no_statics(),
        name: 1_u8.into(),
    };
    for (at, value, reply, accepted) in [
        (rows(Ty::Bool, 0), nothing(), digest(), true),
        (rows(handle(), 0), nothing(), digest(), true),
        (either(Ty::Bool), first(), digest(), true),
        (either(handle()), first(), digest(), false),
        (handle(), named(), digest(), false),
        (empty(), tuple(&[]), below(256), true),
        (empty(), tuple(&[]), below(255), false),
        (empty(), tuple(&[]), below(257), false),
        (empty(), tuple(&[]), rows(below(256), 2), true),
        (empty(), tuple(&[]), rows(below(255), 2), false),
        (empty(), tuple(&[]), rows(below(257), 2), false),
        (empty(), tuple(&[]), Ty::Bytes, false),
        (empty(), tuple(&[]), rows(Ty::Bool, 0), true),
        (empty(), tuple(&[]), rows(Ty::Bool, 1), false),
        (empty(), tuple(&[]), either(below(256)), false),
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
    let bytes = |count| byte_string(literal(count));
    for (reply, items) in [
        (bytes(100), 100),
        (rows(bytes(0), 100), 100),
        (rows(bytes(9), 10), 100),
        (rows(rows(bytes(0), 9), 10), 100),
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
    let nothing = || compute(empty(), tuple(&[]));
    let arguments = positions(if value.is_some() { &[0] } else { &[] });
    let mut statements = vec![natural(*constant(0_u8)), nothing()];
    statements.extend(value.map(|value| compute(at.clone(), value)));
    let asked = Statement::Op {
        r#type: reply,
        key: operation.clone(),
        statics: StaticArgs {
            naturals: vec![],
            families: vec![at.clone()],
        },
        arguments,
    };
    statements.extend([asked, nothing()]);
    let mut code = program(empty(), 0, statements);
    code.code.header.vocabulary = vocabulary.clone();
    code.code.signature.parameters.clear();
    code.code.signature.interface.keys = vec![operation];
    code
}

/// A coin of the core and a message of a kind are answered by a package or by nothing: the world
/// of a deployment has hashes alone. A program takes a kind that the deployment has, in its words.
#[test]
fn an_operation_that_is_no_hash_is_refused() {
    let core = no_vocabulary();
    let flag = Vocabulary {
        kinds: vec![kind("flag")],
        ..no_vocabulary()
    };
    let received = OperationKey::OfKind {
        kind: key("flag"),
        operation: KindOperation::Receive,
    };
    let coin = OperationKey::Declared { key: key("coin") };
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
    let kinds = ["flag", "mark", "note"].map(kind).to_vec();
    let vocabulary = Vocabulary {
        kinds: kinds.clone(),
        ..no_vocabulary()
    };
    let sample = OperationKey::Declared { key: key("sample") };
    let code = performing(sample, &Ty::Bool, None, Ty::Bool, &vocabulary);
    let beside = |kinds| {
        let deployment = Deployment::new(kinds, vec![library("line", "transport")]);
        deployment.expect("a line").program(&code).map(drop)
    };
    let more = [vec![kind("other")], kinds.clone(), vec![kind("more")]].concat();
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
