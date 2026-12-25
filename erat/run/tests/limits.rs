//! What a run is refused for and what this machine bounds, on programs that the cases do not hold.

mod support;

use erat_code::{
    Atom, Body, Bytes, Def, Expression, Header, Interface, Package, PackageSignature, Resolved,
    ResolvedPackage, Signature, Size, Statement, StaticArgs, Term, Ty, Vocabulary, decode,
};
use erat_run::{DEPTH, End, Operation, Program, Refused, Run, TRANSPORT, Value, World};
use num_bigint::BigUint;
use support::{LIMIT, deployments, key};

/// A world that is asked nothing.
struct Silent;

impl World for Silent {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        panic!("an operation is asked: {operation:?}")
    }
}

fn size(terms: Vec<(u64, Vec<Atom>, Size)>) -> Size {
    let term = |(coefficient, atoms, exponent): (u64, _, _)| Term {
        coefficient: coefficient.into(),
        atoms,
        exponent,
    };
    Size {
        terms: terms.into_iter().map(term).collect(),
    }
}

fn literal(value: u64) -> Size {
    size(vec![(value, vec![], size(vec![]))])
}

fn parameter(position: u8) -> Atom {
    Atom::Parameter {
        position: position.into(),
    }
}

fn positions(values: &[u8]) -> Vec<BigUint> {
    values.iter().map(|value| (*value).into()).collect()
}

fn none() -> StaticArgs {
    StaticArgs {
        naturals: vec![],
        families: vec![],
    }
}

fn header() -> Header {
    Header {
        vocabulary: Vocabulary {
            types: vec![],
            functions: vec![],
            operations: vec![],
            kinds: vec![],
        },
        families: vec![],
        interfaces: vec![],
        slots: vec![],
        packages: vec![],
    }
}

fn interface() -> Interface {
    Interface {
        keys: vec![],
        parameters: vec![],
    }
}

fn empty() -> Ty {
    Ty::Tuple { items: vec![] }
}

fn compute(r#type: Ty, value: Expression) -> Statement {
    Statement::Compute { r#type, value }
}

fn tuple(items: &[u8]) -> Expression {
    Expression::Tuple {
        items: positions(items),
    }
}

/// A program of one parameter whose result is of the same type.
fn program(ty: Ty, naturals: u8, statements: Vec<Statement>) -> Resolved {
    Resolved {
        code: Def {
            header: header(),
            signature: Signature {
                naturals: naturals.into(),
                parameters: vec![ty.clone()],
                result: ty,
                interface: interface(),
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

/// A value of a type in each round of a loop taken twice by a function of two arguments.
fn doubling(ty: Ty, function: &str, bound: Size, naturals: u8) -> Resolved {
    let pair = Ty::Tuple {
        items: vec![ty.clone(), empty()],
    };
    let body = Body {
        statements: vec![
            compute(
                ty.clone(),
                Expression::Function {
                    key: key(function),
                    statics: none(),
                    arguments: positions(&[0, 0]),
                },
            ),
            compute(empty(), tuple(&[])),
            compute(pair.clone(), tuple(&[1, 0])),
        ],
        result: 0_u8.into(),
    };
    let last = Expression::Project {
        tuple: 0_u8.into(),
        position: 0_u8.into(),
    };
    program(
        ty.clone(),
        naturals,
        vec![
            Statement::Loop {
                r#type: pair,
                bound,
                state: ty.clone(),
                initial: 0_u8.into(),
                over: vec![],
                item: empty(),
                body,
            },
            compute(ty, last),
        ],
    )
}

fn run(code: &Resolved, naturals: &[BigUint], arguments: &[&[u8]], limit: usize) -> Run<Vec<u8>> {
    let program = Program::new(code, vec![]).expect("a program of the core");
    program.run(&mut Silent, naturals, arguments, limit)
}

const OVER_LIMIT: Run<Vec<u8>> = Err(End::Refused(Refused::Limit));

/// A value that doubles in each round has a length that no machine holds after a few.
#[test]
fn a_value_above_the_limit_is_refused() {
    let square = doubling(Ty::Nat, "nat.mul", literal(64), 0);
    assert_eq!(run(&square, &[], &[&[3]], LIMIT), OVER_LIMIT);
    let twice = |rounds| doubling(Ty::Bytes, "bytes.concat", literal(rounds), 0);
    assert_eq!(run(&twice(64), &[], &[&[1, 7]], LIMIT), OVER_LIMIT);
    // Ten rounds make 1,024 bytes of one.
    let result = run(&twice(10), &[], &[&[1, 7]], 1024).expect("a value at the limit");
    assert_eq!(result.len(), 1026);
    assert_eq!(run(&twice(10), &[], &[&[1, 7]], 1023), OVER_LIMIT);
}

/// Zero times two to a power that no machine holds is zero, and another number is refused.
#[test]
fn a_power_is_computed_where_it_counts() {
    let exponent = size(vec![(1, vec![parameter(1)], size(vec![]))]);
    let bound = size(vec![(1, vec![parameter(0)], exponent)]);
    let code = doubling(Ty::Nat, "nat.mul", bound, 2);
    let naturals = |first: u8| [BigUint::from(first), BigUint::from(1_u8) << 40];
    assert_eq!(run(&code, &naturals(0), &[&[3]], LIMIT), Ok(vec![3]));
    assert_eq!(run(&code, &naturals(1), &[&[3]], LIMIT), OVER_LIMIT);
}

/// What a caller gives is refused by its place.
#[test]
fn wrong_naturals_and_arguments_are_refused() {
    let code = program(Ty::Bool, 1, vec![]);
    let one = [BigUint::from(1_u8)];
    let refused = |what| Err(End::Refused(what));
    assert_eq!(run(&code, &one, &[&[1]], LIMIT), Ok(vec![1]));
    for bytes in [&[][..], &[2], &[1, 0]] {
        let result = run(&code, &one, &[bytes], LIMIT);
        assert_eq!(result, refused(Refused::Argument(0)));
    }
    for arguments in [&[][..], &[&[1][..], &[1]]] {
        let result = run(&code, &one, arguments, LIMIT);
        assert_eq!(result, refused(Refused::Arguments));
    }
    for naturals in [&[][..], &[1_u8.into(), 1_u8.into()]] {
        let result = run(&code, naturals, &[&[1]], LIMIT);
        assert_eq!(result, refused(Refused::Naturals));
    }
}

/// A program that takes a function of a unit is run with the unit alone, and with the one that
/// declares the function as the program does.
#[test]
fn a_declaration_that_no_unit_has_is_refused() {
    let cases = deployments("hashes.txt");
    let framed = cases
        .iter()
        .flat_map(|one| &one.programs)
        .find(|program| program.name == "line-2-3.frames")
        .expect("the program of the frames");
    let mut code: Resolved = decode(&framed.bytes).expect("a program of the cases");
    let line = |width: u8, capacity: u8| {
        let arguments = [width.into(), capacity.into()];
        vec![TRANSPORT.at(&arguments).expect("the line's unit")]
    };
    assert!(Program::new(&code, line(2, 3)).is_ok());
    let refused = |code: &Resolved, uses, name| {
        let why = Program::new(code, uses).expect_err("a declaration of no unit");
        assert_eq!(why, Refused::Declaration(key(name)));
    };
    refused(&code, vec![], "seed.slot");
    // The reply of the line's hash is of the width and the capacity.
    refused(&code, line(2, 4), "line.hash");
    refused(&code, line(3, 3), "line.hash");
    code.code.header.vocabulary.functions[1].guarded = true;
    refused(&code, line(2, 3), "frames.valid");
    // So is one that stands in what fills a slot, and in a package there.
    let inner = ResolvedPackage {
        code: package(vec![]),
        naturals: 0_u8.into(),
        families: vec![],
        interfaces: vec![],
        slots: vec![(code, vec![])],
        packages: vec![],
    };
    let mut middle = program(Ty::Bool, 0, vec![]);
    middle.packages.push((inner, vec![]));
    let mut outer = program(Ty::Bool, 0, vec![]);
    outer.slots.push((middle, vec![]));
    refused(&outer, line(2, 3), "frames.valid");
}

/// A package with the empty tuple as its state that provides `send`.
fn package(statements: Vec<Statement>) -> Package {
    let reply = Ty::Tuple {
        items: vec![empty(), empty()],
    };
    let last = [compute(empty(), tuple(&[])), compute(reply, tuple(&[0, 0]))];
    Package {
        header: header(),
        naturals: 0_u8.into(),
        parameters: vec![],
        state: empty(),
        uses: interface(),
        operations: vec![(
            send(),
            Body {
                statements: statements.into_iter().chain(last).collect(),
                result: 0_u8.into(),
            },
        )],
        holds: vec![],
    }
}

fn send() -> erat_code::OperationKey {
    erat_code::OperationKey::Declared { key: key("send") }
}

fn sending() -> Statement {
    Statement::Op {
        r#type: empty(),
        key: send(),
        statics: StaticArgs {
            naturals: vec![],
            families: vec![Ty::Bool],
        },
        arguments: positions(&[]),
    }
}

/// Bodies under a package, one in the other, with a `send` in the inmost. The body of the package's
/// operation performs a `send` too, which the package around takes; so the run is about twice as
/// deep as the code.
fn relayed(levels: usize) -> Resolved {
    let ran = Ty::Tuple {
        items: vec![empty(), empty()],
    };
    let mut statements = vec![sending()];
    for level in 0..levels {
        let inner = Body {
            statements,
            result: 0_u8.into(),
        };
        let first = Expression::Project {
            tuple: 0_u8.into(),
            position: 0_u8.into(),
        };
        // The outermost package is the second, which performs nothing.
        let outermost = level + 1 == levels;
        statements = vec![
            compute(empty(), tuple(&[])),
            Statement::Run {
                r#type: ran.clone(),
                body: inner,
                package: u8::from(outermost).into(),
                naturals: vec![],
                arguments: vec![],
                state: 0_u8.into(),
            },
            compute(empty(), first),
        ];
    }
    statements.push(compute(
        Ty::Bytes,
        Expression::Bytes {
            value: Bytes(vec![]),
        },
    ));
    let mut code = program(Ty::Bytes, 0, statements);
    for one in [package(vec![sending()]), package(vec![])] {
        code.code.header.packages.push(PackageSignature {
            naturals: 0_u8.into(),
            parameters: vec![],
            state: empty(),
            provides: vec![send()],
            uses: interface(),
            holds: vec![],
        });
        code.packages.push((
            ResolvedPackage {
                code: one,
                naturals: 0_u8.into(),
                families: vec![],
                interfaces: vec![],
                slots: vec![],
                packages: vec![],
            },
            vec![],
        ));
    }
    code
}

/// The program, the bodies around the `send`, and then the body of each package's operation, one
/// in the other, count to the limit and no further. A thread of the usual size runs it.
#[test]
fn a_run_is_refused_where_it_is_too_deep() {
    let deepest = (DEPTH - 1) / 2;
    let ran = std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(move || {
            let at = |levels| run(&relayed(levels), &[], &[&[0]], LIMIT);
            assert_eq!(at(deepest), Ok(vec![0]));
            assert_eq!(at(deepest + 1), Err(End::Refused(Refused::Depth)));
        });
    ran.expect("a thread").join().expect("no panic");
}
