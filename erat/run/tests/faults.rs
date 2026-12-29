//! Code that Lean's check refuses. A run of it that comes to where its types do not hold ends in a
//! fault, and gives nothing.

use erat_cases::build::{
    body, called, compute, constant, doing, empty, interface, literal, natural, no_statics,
    package, positions, rows, send, sending, tuple,
};
use erat_cases::runs::{LIMIT, key};
use erat_code::{Expression, PackageSignature, Resolved, ResolvedPackage, Size, Statement, Ty};
use erat_run::{End, Operation, Program, Run, Units, Value, World};

/// A world that asks each operation for the bytes of its arguments, as a hash does.
struct Writing;

impl World for Writing {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        operation.argument_strings()?;
        Ok(Value::tuple(vec![]))
    }
}

/// The end of a run on a Boolean.
fn ended(code: &Resolved) -> Run<Vec<u8>> {
    let units = Units::new(vec![], vec![]).expect("no unit");
    let program = Program::new(code, &units).expect("a program of the core");
    program.run(&mut Writing, &[], &[&[1]], LIMIT)
}

/// The program that takes a Boolean and does something.
fn does(statements: Vec<Statement>) -> Resolved {
    doing(Ty::Bool, 0, statements)
}

/// Whether the nearest value is the one before it, as values of a type.
fn equal(ty: Ty) -> Statement {
    compute(Ty::Bool, called("data.eq", vec![], vec![ty], &[0, 1]))
}

/// Two handles of one name.
fn handles() -> (Ty, Vec<Statement>) {
    let ty = Ty::Handle {
        kind: key("flag"),
        naturals: vec![],
        types: vec![],
    };
    let named = |name: u8| Expression::NamedHandle {
        kind: key("flag"),
        statics: no_statics(),
        name: name.into(),
    };
    let statements = vec![
        natural(*constant(0_u8)),
        compute(ty.clone(), named(0)),
        compute(ty.clone(), named(1)),
    ];
    (ty, statements)
}

/// Four Booleans as rows of some length.
fn chunked(rows_of: u64, length: u64) -> Resolved {
    let four = Expression::Sequence {
        items: positions(&[0; 4]),
    };
    let numbers = vec![literal(rows_of), literal(length)];
    let chunks = called("sequence.chunks", numbers, vec![Ty::Bool], &[0]);
    let result = rows(rows(Ty::Bool, length), rows_of);
    does(vec![
        compute(rows(Ty::Bool, 4), four),
        compute(result, chunks),
    ])
}

/// A call, with some naturals and arguments, of a definition that takes one natural and a Boolean.
fn calling(naturals: Vec<Size>, arguments: &[u8]) -> Resolved {
    let mut code = does(vec![Statement::Call {
        r#type: empty(),
        slot: 0_u8.into(),
        naturals,
        arguments: positions(arguments),
    }]);
    code.slots.push((doing(Ty::Bool, 1, vec![]), vec![]));
    code
}

/// A run under a package, with some naturals and arguments, that takes one natural and a Boolean.
fn under(naturals: Vec<Size>, arguments: &[u8]) -> Resolved {
    let nothing = || compute(empty(), tuple(&[]));
    let run = Statement::Run {
        r#type: Ty::Tuple {
            items: vec![empty(), empty()],
        },
        body: body(vec![nothing()]),
        package: 0_u8.into(),
        naturals,
        arguments: positions(arguments),
        state: 0_u8.into(),
    };
    let mut code = does(vec![nothing(), run]);
    let mut filler = package(vec![]);
    filler.naturals = 1_u8.into();
    filler.parameters = vec![Ty::Bool];
    code.code.header.packages.push(PackageSignature {
        naturals: 1_u8.into(),
        parameters: vec![Ty::Bool],
        state: empty(),
        provides: vec![send()],
        uses: interface(),
        holds: vec![],
    });
    let filler = ResolvedPackage {
        code: filler,
        naturals: 0_u8.into(),
        families: vec![],
        interfaces: vec![],
        slots: vec![],
        packages: vec![],
    };
    code.packages.push((filler, vec![]));
    code
}

/// The Boolean sent, so many times over.
fn sent(arguments: &[u8]) -> Resolved {
    let mut sending = sending(Ty::Bool);
    if let Statement::Op { arguments: of, .. } = &mut sending {
        *of = positions(arguments);
    }
    does(vec![sending])
}

/// The program that gives a natural as one below five.
fn below_five(value: u8) -> Resolved {
    let mut code = does(vec![]);
    code.code.body.statements = vec![natural(*constant(value))];
    code.code.signature.result = Ty::Bounded { bound: literal(5) };
    code
}

/// Each program runs, and ends in a fault where one thing in it is other than the types say.
#[test]
fn a_run_ends_where_the_types_do_not_hold() {
    let two = || vec![natural(*constant(3_u8)), natural(*constant(3_u8))];
    let of_two = |ty| does([two(), vec![equal(ty)]].concat());
    let (handle, mut named) = handles();
    named.push(equal(handle));
    let mixed = vec![natural(*constant(1_u8)), equal(Ty::Nat)];
    let five = || literal(5);
    for (name, right, wrong) in [
        ("a comparison of handles", of_two(Ty::Nat), does(named)),
        ("a comparison of two forms", of_two(Ty::Nat), does(mixed)),
        ("rows of other lengths", chunked(2, 2), chunked(2, 3)),
        (
            "the naturals of a call",
            calling(vec![five()], &[0]),
            calling(vec![five(), five()], &[0]),
        ),
        (
            "the arguments of a call",
            calling(vec![five()], &[0]),
            calling(vec![five()], &[0, 0]),
        ),
        (
            "the naturals of a package",
            under(vec![five()], &[1]),
            under(vec![], &[1]),
        ),
        (
            "the arguments of a package",
            under(vec![five()], &[1]),
            under(vec![five()], &[1, 1]),
        ),
        ("the arguments of an operation", sent(&[0]), sent(&[0, 0])),
        ("a natural at its bound", below_five(4), below_five(5)),
    ] {
        assert!(ended(&right).is_ok(), "{name}: {:?}", ended(&right));
        let end = ended(&wrong);
        assert!(matches!(end, Err(End::Fault(_))), "{name}: {end:?}");
    }
}
