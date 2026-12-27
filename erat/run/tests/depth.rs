//! How deep a run may go, and the stack that holds it there.

use erat_cases::build::{
    body, called, compute, empty, interface, literal, looped, package, positions, program, row,
    run, searched, send, sending, size, tuple,
};
use erat_cases::runs::{LIMIT, key};
use erat_code::{
    Atom, Body, BranchForm, Bytes, Expression, NatExpr, PackageSignature, Resolved,
    ResolvedPackage, Statement, Ty, decode, encode,
};
use erat_run::{DEPTH, End, Refused, TYPE_DEPTH};

/// The nearest value put into values that hold one, one in the other and of each form in turn, with
/// the type that it has at last.
fn wrapped(mut ty: Ty, wraps: usize) -> (Ty, Vec<Statement>) {
    let mut statements = vec![];
    for wrap in 0..wraps {
        let items = positions(&[0]);
        let first = Expression::Inject {
            position: 0_u8.into(),
            payload: 0_u8.into(),
        };
        let value;
        (ty, value) = match wrap % 3 {
            0 => (Ty::Tuple { items: vec![ty] }, Expression::Tuple { items }),
            1 => (row(ty), Expression::Sequence { items }),
            _ => (Ty::Variant { cases: vec![ty] }, first),
        };
        statements.push(compute(ty.clone(), value));
    }
    (ty, statements)
}

/// The type at which an operation is asked, in the body of a package's operation.
fn asked() -> Ty {
    Ty::Parameter {
        position: 0_u8.into(),
        arguments: vec![],
    }
}

/// The empty tuple wrapped some times and sent.
fn sent(wraps: usize) -> Vec<Statement> {
    let (ty, wrapping) = wrapped(empty(), wraps);
    [least(), wrapping, vec![sending(ty)]].concat()
}

/// Bodies under a package, one in the other, with a `send` in what the inmost does. The body of the
/// package's operation does something with the value and sends what is nearest then at some type,
/// which the package around takes; so the run is about twice as deep as the code. The operation of
/// the outermost package only does something with the value.
fn relayed(
    levels: usize,
    mut statements: Vec<Statement>,
    relay: (Ty, Vec<Statement>),
    last: Vec<Statement>,
) -> Resolved {
    let ran = Ty::Tuple {
        items: vec![empty(), empty()],
    };
    for level in 0..levels {
        let inner = Body {
            statements,
            result: 0_u8.into(),
        };
        let first = Expression::Project {
            tuple: 0_u8.into(),
            position: 0_u8.into(),
        };
        // The outermost package is the second.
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
    let (ty, mut relay) = relay;
    relay.push(sending(ty));
    for one in [package(relay), package(last)] {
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

/// Some statements in the arm of a branch.
fn branched(inner: Vec<Statement>) -> Vec<Statement> {
    vec![
        compute(Ty::Bool, Expression::Boolean { value: false }),
        Statement::Branch {
            r#type: empty(),
            form: BranchForm::Boolean,
            subject: 0_u8.into(),
            arms: vec![body(inner)],
        },
    ]
}

/// Bodies in each other, in one form of the language, around some statements.
fn nested(
    levels: usize,
    form: fn(Vec<Statement>) -> Vec<Statement>,
    mut statements: Vec<Statement>,
) -> Resolved {
    for _ in 0..levels {
        statements = form(statements);
    }
    statements.push(compute(empty(), tuple(&[])));
    program(empty(), 0, statements)
}

/// Some statements in a loop, after another loop that has ended.
fn after_another(inner: Vec<Statement>) -> Vec<Statement> {
    [looped(vec![]), looped(inner)].concat()
}

/// A chain of definitions, each of which calls the next.
fn chained(levels: usize) -> Resolved {
    let mut code = program(empty(), 0, vec![]);
    for _ in 0..levels {
        let call = Statement::Call {
            r#type: empty(),
            slot: 0_u8.into(),
            naturals: vec![],
            arguments: positions(&[0]),
        };
        let mut caller = program(empty(), 0, vec![call]);
        caller.slots.push((code, vec![]));
        code = caller;
    }
    code
}

/// The least statements that give a value.
fn least() -> Vec<Statement> {
    vec![compute(empty(), tuple(&[]))]
}

/// Do something on a thread of three quarters of the stack that is said to hold every run. The
/// last quarter is for what the world needs, and for a compiler that makes the frames larger.
fn on_a_thread(run: impl FnOnce() + Send + 'static) {
    let thread = std::thread::Builder::new().stack_size(3 << 19);
    let ran = thread.spawn(run).expect("a thread");
    ran.join().expect("no panic");
}

/// The format of the nearest value, and the value that is read from it.
fn formatted(ty: &Ty) -> [Statement; 2] {
    let function = |name| called(name, vec![literal(0)], vec![ty.clone()], &[0]);
    let found = Ty::Variant {
        cases: vec![empty(), empty()],
    };
    [
        compute(Ty::Bytes, function("format.write")),
        compute(found, function("format.read")),
    ]
}

/// Statements that compute with an expression, a size and a type as deep as the reader gives any,
/// and with a value of the type, which holds the nearest one.
fn deep(nearest: Ty) -> Vec<Statement> {
    let zero = || NatExpr::Literal { value: 0_u8.into() };
    let (mut expression, mut exponent, mut sum) = (zero(), size(vec![]), literal(1));
    for _ in 0..erat_code::DEPTH {
        expression = NatExpr::Add {
            left: Box::new(expression),
            right: Box::new(zero()),
        };
        // Zero times a power of two, whose exponent is such a size again.
        exponent = size(vec![(0, vec![], exponent)]);
        let atom = Atom::Sum {
            body: sum,
            count: literal(1),
        };
        sum = size(vec![(1, vec![atom], size(vec![]))]);
    }
    let (ty, mut statements) = wrapped(nearest, erat_code::DEPTH);
    let found = Ty::Variant {
        cases: vec![empty(), empty()],
    };
    statements.extend(formatted(&ty));
    statements.extend([
        compute(Ty::Bool, called("data.eq", vec![], vec![ty], &[2, 2])),
        compute(Ty::Nat, Expression::Natural { value: expression }),
        compute(
            found.clone(),
            called("bounded.of", vec![exponent], vec![], &[0]),
        ),
        compute(found, called("bounded.of", vec![sum], vec![], &[1])),
    ]);
    statements
}

/// The deepest body has the stack that the deepest code in it needs, also where the type that a
/// package is asked at is as deep as it may be.
#[test]
fn the_deepest_body_computes_with_the_deepest_code() {
    let mut statements = least();
    statements.extend(deep(empty()));
    let code = nested(DEPTH - 1, looped, statements);
    on_a_thread(move || assert_eq!(run(&code, &[], &[&[]], LIMIT), Ok(vec![])));

    // Each package but the outermost wraps the value once more.
    let levels = (DEPTH - 1) / 2;
    let wraps = TYPE_DEPTH - levels;
    on_a_thread(move || {
        let at = |wraps| {
            let code = relayed(levels, sent(wraps), wrapped(asked(), 1), deep(asked()));
            run(&code, &[], &[&[0]], LIMIT)
        };
        assert_eq!(at(wraps), Ok(vec![0]));
        assert_eq!(at(wraps + 1), Err(End::Refused(Refused::Depth)));
    });
}

/// The nearest value put into rows of one item, one in the other, with the type that it has then.
fn in_rows(mut ty: Ty, levels: usize) -> (Ty, Vec<Statement>) {
    let mut statements = vec![];
    for _ in 0..levels {
        ty = row(ty);
        let items = positions(&[0]);
        statements.push(compute(ty.clone(), Expression::Sequence { items }));
    }
    (ty, statements)
}

/// A program as deep as a run may be, in the forms that take the most stack: of the bodies that is
/// a loop, and of the walks over a type the reading of a value in rows. So as many bodies as may be
/// are loops: all but the program's, three under packages and those of their operations. The loops
/// stand in three definitions that call each other, since the reader reads no more than some sixty
/// bodies in each other. Under them all a value of the deepest type that an operation is asked at,
/// which two packages give it, is written and read in some rows more.
fn largest(rows: usize) -> Resolved {
    let loops = (DEPTH - 8) / 3 - 1;
    let call = || {
        let call = Statement::Call {
            r#type: empty(),
            slot: 0_u8.into(),
            naturals: vec![],
            arguments: positions(&[0]),
        };
        [least(), vec![call]].concat()
    };
    let mut code = nested(loops, looped, sent(1));
    for _ in 0..2 {
        let mut caller = nested(loops, looped, call());
        caller.slots.push((code, vec![]));
        code = caller;
    }
    let (ty, mut last) = in_rows(asked(), rows);
    last.extend(formatted(&ty));
    let given = in_rows(asked(), (TYPE_DEPTH - 2) / 2);
    let mut whole = relayed(3, looped(call()), given, last);
    whole.slots.push((code, vec![]));
    whole
}

/// The rows are as many as the reader reads.
#[test]
fn the_largest_run_has_a_place_on_the_stack() {
    let mut fewer = (0..=erat_code::DEPTH).rev().map(largest);
    let read = |code: &Resolved| decode::<Resolved>(&encode(code)).is_ok();
    let code = fewer.find(read).expect("a program that the reader reads");
    on_a_thread(move || assert_eq!(run(&code, &[], &[&[0]], LIMIT), Ok(vec![0])));
}

/// Bodies count to the limit and no further, in whatever form one stands in the other. A body that
/// has ended counts no more, and takes no other with it.
#[test]
fn a_run_is_refused_where_it_is_too_deep() {
    type Form = (fn(usize) -> Resolved, usize, &'static [u8]);
    let forms: [Form; 6] = [
        (|levels| nested(levels, branched, least()), DEPTH - 1, &[]),
        (|levels| nested(levels, looped, least()), DEPTH - 1, &[]),
        (|levels| nested(levels, searched, least()), DEPTH - 1, &[]),
        (
            |levels| nested(levels, after_another, least()),
            DEPTH - 1,
            &[],
        ),
        (chained, DEPTH - 1, &[]),
        // The program, the bodies around the `send`, and then the body of each package's operation.
        (
            |levels| relayed(levels, sent(0), (asked(), vec![]), vec![]),
            (DEPTH - 1) / 2,
            &[0],
        ),
    ];
    on_a_thread(move || {
        for (code, deepest, bytes) in forms {
            let at = |levels| run(&code(levels), &[], &[bytes], LIMIT);
            assert_eq!(at(deepest), Ok(bytes.to_vec()));
            assert_eq!(at(deepest + 1), Err(End::Refused(Refused::Depth)));
        }
    });
}

/// A type that packages hand on may grow to the limit and no further, whatever form it grows by.
#[test]
fn an_operation_is_refused_at_a_type_that_is_too_deep() {
    let tuple: fn(Ty) -> Ty = |ty| Ty::Tuple { items: vec![ty] };
    let row: fn(Ty) -> Ty = row;
    let variant: fn(Ty) -> Ty = |ty| Ty::Variant { cases: vec![ty] };
    let handle: fn(Ty) -> Ty = |ty| Ty::Handle {
        kind: key("cell"),
        naturals: vec![],
        types: vec![Ty::Bool, ty],
    };
    let refused = Err(End::Refused(Refused::Depth));
    for form in [tuple, variant, row, handle] {
        for outermost in [form, row] {
            let at = |levels, wraps| {
                let ty = outermost((1..wraps).fold(asked(), |ty, _| form(ty)));
                let code = relayed(levels, sent(0), (ty, vec![]), vec![]);
                run(&code, &[], &[&[0]], LIMIT)
            };
            // The empty tuple is one level, and each package but the outermost adds its own.
            assert_eq!(at(2, TYPE_DEPTH - 1), Ok(vec![0]));
            assert_eq!(at(2, TYPE_DEPTH), refused);
            assert_eq!(at(4, (TYPE_DEPTH - 1) / 3), Ok(vec![0]));
            assert_eq!(at(5, (TYPE_DEPTH - 1) / 3), refused);
        }
    }
    // The type is a row of the type that the instance of the package binds.
    let bound = |wraps| {
        let mut code = relayed(2, sent(0), (row(asked()), vec![]), vec![]);
        let family = (0..wraps).fold(Ty::Bool, |ty, _| tuple(ty));
        code.packages[0].0.families.push(family);
        run(&code, &[], &[&[0]], LIMIT)
    };
    assert_eq!(bound(TYPE_DEPTH - 2), Ok(vec![0]));
    assert_eq!(bound(TYPE_DEPTH - 1), refused);
}
