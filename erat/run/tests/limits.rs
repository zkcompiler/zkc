//! What a run is refused for and what this machine bounds, on programs that the cases do not hold.

use erat_cases::runs::{LIMIT, deployments, key};
use erat_code::{
    Atom, Body, BranchForm, Bytes, Def, Expression, Header, Interface, NatExpr, Package,
    PackageSignature, Resolved, ResolvedPackage, Signature, Size, Statement, StaticArgs, Term, Ty,
    TypeDecl, Vocabulary, decode,
};
use erat_run::{
    DEPTH, End, Limit, Operation, Program, Refused, Run, TRANSPORT, TYPE_DEPTH, Units, Value, World,
};
use num_bigint::BigUint;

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

/// A program of one parameter that does something and gives the empty tuple.
fn doing(ty: Ty, naturals: u8, mut statements: Vec<Statement>) -> Resolved {
    statements.push(compute(empty(), tuple(&[])));
    let mut code = program(ty, naturals, statements);
    code.code.signature.result = empty();
    code
}

/// A function at static values, on the values at positions.
fn called(name: &str, naturals: Vec<Size>, families: Vec<Ty>, arguments: &[u8]) -> Expression {
    Expression::Function {
        key: key(name),
        statics: StaticArgs { naturals, families },
        arguments: positions(arguments),
    }
}

fn natural(value: NatExpr) -> Statement {
    compute(Ty::Nat, Expression::Natural { value })
}

fn constant(value: impl Into<BigUint>) -> Box<NatExpr> {
    let value = value.into();
    Box::new(NatExpr::Literal { value })
}

/// The sequences of a type, of a length.
fn rows(item: Ty, length: u64) -> Ty {
    Ty::Sequence {
        item: Box::new(item),
        length: literal(length),
    }
}

/// Two to a power, as a size.
fn power(exponent: u64) -> Size {
    size(vec![(1, vec![], literal(exponent))])
}

fn run(code: &Resolved, naturals: &[BigUint], arguments: &[&[u8]], limit: Limit) -> Run<Vec<u8>> {
    let units = Units::new(vec![]).expect("no unit");
    let program = Program::new(code, &units).expect("a program of the core");
    program.run(&mut Silent, naturals, arguments, limit)
}

const OVER_LIMIT: Run<Vec<u8>> = Err(End::Refused(Refused::Limit));

/// A value that holds the nearest one twice in each of ten levels, with its type: its format is
/// that of the nearest value 1,024 times.
fn repeated(mut ty: Ty) -> (Ty, Vec<Statement>) {
    let items = positions(&[0, 0]);
    let mut statements = vec![];
    for _ in 0..10 {
        ty = rows(ty, 2);
        let items = items.clone();
        statements.push(compute(ty.clone(), Expression::Sequence { items }));
    }
    (ty, statements)
}

/// Two to the power of 1,024, which has 129 bytes.
fn long() -> BigUint {
    BigUint::from(1_u8) << 1024
}

/// The one natural that a program is given.
fn given() -> Box<NatExpr> {
    let position = 0_u8.into();
    Box::new(NatExpr::Parameter { position })
}

/// A way in which a run makes a longer value: its name, a program, the natural that the program is
/// given if it takes one, the argument, and the most bytes of a natural or a string or the most
/// items of a sequence that the run makes.
type Way = (&'static str, Resolved, Option<BigUint>, Vec<u8>, usize);

/// The functions of the core that make a longer value.
fn ways_of_functions() -> Vec<Way> {
    let ten = |ty: Ty, name: &str| {
        let value = called(name, vec![], vec![], &[0, 0]);
        doing(ty.clone(), 0, vec![compute(ty, value); 10])
    };
    let appended = (0..10).map(|step| {
        let lengths = vec![literal(1 << step); 2];
        let value = called("sequence.append", lengths, vec![Ty::Bool], &[0, 0]);
        compute(rows(Ty::Bool, 2 << step), value)
    });
    let one = |parameter, result, name, naturals, families| {
        let value = called(name, naturals, families, &[0]);
        doing(parameter, 0, vec![compute(result, value)])
    };
    let no_row = one(
        rows(Ty::Bool, 0),
        rows(rows(Ty::Bool, 0), 1024),
        "sequence.chunks",
        vec![literal(1024), literal(0)],
        vec![Ty::Bool],
    );
    let below = Ty::Bounded { bound: power(1024) };
    let bits = rows(Ty::Bool, 1024);
    let bits = one(below, bits, "bounded.bits", vec![literal(1024)], vec![]);
    let (many, mut repeating) = repeated(Ty::Bool);
    let format = called("format.write", vec![literal(0)], vec![many], &[0]);
    repeating.push(compute(Ty::Bytes, format));
    // Sixty-four rows of sixteen values of no byte.
    let none = rows(rows(empty(), 16), 64);
    let read = Ty::Tuple {
        items: vec![none.clone(), Ty::Bytes],
    };
    let read = Ty::Variant {
        cases: vec![empty(), read],
    };
    let read = one(Ty::Bytes, read, "format.read", vec![literal(0)], vec![none]);
    vec![
        ("a sum", ten(Ty::Nat, "nat.add"), None, vec![64], 3),
        ("a product", ten(Ty::Nat, "nat.mul"), None, vec![2], 129),
        (
            "a join",
            ten(Ty::Bytes, "bytes.concat"),
            None,
            vec![1, 7],
            1024,
        ),
        (
            "an append",
            doing(rows(Ty::Bool, 1), 0, appended.collect()),
            None,
            vec![1],
            1024,
        ),
        ("rows of no item", no_row, None, vec![], 1024),
        ("bits", bits, None, vec![0], 1024),
        (
            "a format",
            doing(Ty::Bool, 0, repeating),
            None,
            vec![0],
            1024,
        ),
        ("values of no byte", read, None, vec![0], 1088),
    ]
}

/// What code makes with no function, what the caller gives, and what it is given.
fn ways_of_code() -> Vec<Way> {
    let number = |value| doing(Ty::Bool, 0, vec![natural(value)]);
    let sum = NatExpr::Add {
        left: constant(255_u8),
        right: constant(1_u8),
    };
    let half = || constant(BigUint::from(1_u8) << 512);
    let product = NatExpr::Mul {
        left: half(),
        right: half(),
    };
    let power_of_three = NatExpr::Pow {
        base: constant(3_u8),
        exponent: constant(651_u16),
    };
    let of_given = |value| doing(Ty::Bool, 1, vec![natural(value)]);
    let length = of_given(NatExpr::BitLength { value: given() });
    let string = Expression::Bytes {
        value: Bytes(vec![7; 1024]),
    };
    let string = doing(Ty::Bool, 0, vec![compute(Ty::Bytes, string)]);
    let sequence = Expression::Sequence {
        items: positions(&[0; 1024]),
    };
    let sequence = vec![compute(rows(Ty::Bool, 1024), sequence)];
    let sequence = doing(Ty::Bool, 0, sequence);
    let mut rounds = looped(vec![]);
    let Some(Statement::Loop { bound, .. }) = rounds.last_mut() else {
        panic!("a loop");
    };
    *bound = literal(1024);
    let bound = Ty::Bounded { bound: power(1024) };
    let (many, repeating) = repeated(Ty::Bool);
    let mut result = program(Ty::Bool, 0, repeating);
    result.code.signature.result = many;
    let mut text = vec![0x80, 8];
    text.extend([7; 1024]);
    let shorter = Some(BigUint::from(1_u8) << 255);
    vec![
        ("a literal", number(*constant(long())), None, vec![0], 129),
        ("a static sum", number(sum), None, vec![0], 2),
        ("a static product", number(product), None, vec![0], 129),
        ("a power", number(power_of_three), None, vec![0], 129),
        ("a bit length", length, shorter, vec![0], 32),
        ("a string", string, None, vec![0], 1024),
        ("a sequence", sequence, None, vec![0], 1024),
        ("a loop", doing(Ty::Bool, 0, rounds), None, vec![0], 1024),
        ("a bound", doing(bound, 0, vec![]), None, vec![0], 129),
        ("a natural", of_given(*given()), Some(long()), vec![0], 129),
        ("one", of_given(*given()), Some(1_u8.into()), vec![0], 1),
        ("an argument", doing(Ty::Bytes, 0, vec![]), None, text, 1024),
        ("a result", result, None, vec![0], 1024),
    ]
}

/// A run ends at a limit that is as long as the longest value that it makes, and is refused at one
/// less.
#[test]
fn a_value_above_the_limit_is_refused() {
    for (name, code, natural, argument, longest) in
        ways_of_functions().iter().chain(&ways_of_code())
    {
        let at = |limit| run(code, natural.as_slice(), &[argument], Limit(limit));
        assert!(at(*longest).is_ok(), "{name}: {:?}", at(*longest));
        assert_eq!(at(longest - 1), OVER_LIMIT, "{name}");
    }
}

/// A world that asks an operation for its bytes, as a hash does, and holds the longest.
struct Measuring(usize);

impl World for Measuring {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        for bytes in [operation.static_bytes()?, operation.argument_bytes()?] {
            self.0 = self.0.max(bytes.len());
        }
        Ok(Value::tuple(vec![]))
    }
}

/// The bytes that an operation is asked at are within the limit too, those of its types and those
/// of its arguments.
#[test]
fn an_operation_of_more_bytes_than_the_limit_is_refused() {
    let units = Units::new(vec![]).expect("no unit");
    let (many, repeating) = repeated(Ty::Bool);
    let text = Expression::Bytes {
        value: Bytes(vec![7; 1024]),
    };
    // The one type is written with each of its 1,024 items, and the other in one byte.
    for (ty, mut statements) in [
        (many, repeating),
        (Ty::Bytes, vec![compute(Ty::Bytes, text)]),
    ] {
        statements.push(sending(ty));
        let code = doing(Ty::Bool, 0, statements);
        let program = Program::new(&code, &units).expect("a program of the core");
        let mut world = Measuring(0);
        let mut at = |limit| program.run(&mut world, &[], &[&[0]], Limit(limit));
        assert_eq!(at(LIMIT.0), Ok(vec![]));
        let longest = world.0;
        assert!(longest > 1024);
        let mut at = |limit| program.run(&mut world, &[], &[&[0]], Limit(limit));
        assert_eq!(at(longest), Ok(vec![]));
        assert_eq!(at(longest - 1), OVER_LIMIT);
    }
}

/// What is surely above the limit is refused before it is computed, and zero times two to a power
/// that no machine holds is zero.
#[test]
fn a_power_is_computed_where_it_counts() {
    let exponent = size(vec![(1, vec![parameter(1)], size(vec![]))]);
    let bound = size(vec![(1, vec![parameter(0)], exponent)]);
    let code = program(Ty::Bounded { bound }, 2, vec![]);
    let at = |factor: u8, exponent: BigUint| {
        let naturals = [BigUint::from(factor), exponent];
        run(&code, &naturals, &[&[3]], LIMIT)
    };
    let two = BigUint::from(2_u8);
    let no_value = Err(End::Refused(Refused::Argument(0)));
    assert_eq!(at(1, 1_u8.into()), no_value);
    assert_eq!(at(1, 2_u8.into()), Ok(vec![3]));
    // A natural of as many bits as the limit has.
    assert_eq!(at(1, two.pow(23) - 1_u8), Ok(vec![3]));
    for power in [23, 40, 64, 70] {
        assert_eq!(at(0, two.pow(power)), no_value);
        assert_eq!(at(1, two.pow(power)), OVER_LIMIT);
    }

    let of = |position: u8| {
        Box::new(NatExpr::Parameter {
            position: position.into(),
        })
    };
    let code = |value| program(Ty::Nat, 2, vec![natural(value)]);
    let power = code(NatExpr::Pow {
        base: of(0),
        exponent: of(1),
    });
    let at = |base: u8, exponent: BigUint| {
        let naturals = [BigUint::from(base), exponent];
        run(&power, &naturals, &[&[0]], LIMIT)
    };
    for exponent in [40, 64, 70] {
        assert_eq!(at(0, two.pow(exponent)), Ok(vec![0]));
        assert_eq!(at(1, two.pow(exponent)), Ok(vec![1]));
        assert_eq!(at(2, two.pow(exponent)), OVER_LIMIT);
        assert_eq!(at(3, two.pow(exponent)), OVER_LIMIT);
    }
    for base in [0, 1, 2, 3] {
        assert_eq!(at(base, 0_u8.into()), Ok(vec![1]));
    }
}

/// A search that ends early may have more rounds than the limit of the run, but no more than this
/// machine counts; the places of a sum in a size are as many as it counts too. A loop has an item
/// for each round, so its rounds are within the limit.
#[test]
fn rounds_that_no_machine_counts_are_not_run() {
    let count = || size(vec![(1, vec![parameter(0)], size(vec![]))]);
    let [search, repeat] = [searched(vec![]), looped(vec![])].map(|mut statements| {
        let (Statement::Search { bound, .. } | Statement::Loop { bound, .. }) =
            statements.last_mut().expect("a statement")
        else {
            panic!("a search or a loop");
        };
        *bound = count();
        doing(Ty::Bool, 1, statements)
    });
    let atom = Atom::Sum {
        body: size(vec![]),
        count: count(),
    };
    let bound = size(vec![(1, vec![atom], size(vec![]))]);
    let value = called("bounded.of", vec![bound], vec![], &[0]);
    let sum = doing(Ty::Nat, 1, vec![compute(Ty::Nat, value)]);
    let at = |code, count: BigUint, limit| run(code, &[count], &[&[0]], Limit(limit));
    let machine = BigUint::from(usize::MAX);
    assert_eq!(at(&search, machine.clone(), 8), Ok(vec![]));
    assert_eq!(at(&sum, 9_u8.into(), 1), Ok(vec![]));
    assert_eq!(at(&repeat, 9_u8.into(), 9), Ok(vec![]));
    for count in [10_u8.into(), machine.clone(), &machine + 1_u8] {
        assert_eq!(at(&repeat, count, 9), OVER_LIMIT);
    }
    for code in [&search, &sum] {
        let result = at(code, &machine + 1_u8, 9);
        assert!(matches!(result, Err(End::NotRun(_))), "{result:?}");
    }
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
        let line = TRANSPORT.used(key("line"), vec![width.into()], &capacity.into());
        Units::new(vec![line.expect("a use of the line's unit")]).expect("one unit")
    };
    assert!(Program::new(&code, &line(2, 3)).is_ok());
    let refused = |code: &Resolved, units: Units, name| {
        let why = Program::new(code, &units).expect_err("a declaration of no unit");
        assert_eq!(why, Refused::Declaration(key(name)));
    };
    refused(&code, Units::new(vec![]).expect("no unit"), "seed.slot");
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
    // No unit declares a primitive type of the program's.
    let mut typed = program(Ty::Bool, 0, vec![]);
    typed.code.header.vocabulary.types.push(TypeDecl {
        key: key("point"),
        coin: true,
    });
    refused(&typed, line(2, 3), "point");
}

/// A world that writes the arguments of what it is asked, as a hash is asked, and replies nothing.
struct Writing;

impl World for Writing {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        operation.argument_bytes()?;
        Ok(Value::tuple(vec![]))
    }
}

/// An operation that takes what may hold a handle, wherever in it, has no bytes: its declaration
/// says so, and not the value. A row of no handle is data.
#[test]
fn an_argument_that_may_hold_a_handle_is_refused() {
    let handle = || Ty::Handle {
        kind: key("flag"),
        naturals: vec![],
        types: vec![],
    };
    let row = |length| rows(handle(), length);
    let beside = |ty| Ty::Tuple {
        items: vec![Ty::Bool, ty],
    };
    let named = |name: u8| Expression::NamedHandle {
        kind: key("flag"),
        statics: none(),
        name: name.into(),
    };
    let sequence = |items| Expression::Sequence {
        items: positions(items),
    };
    let either = Ty::Variant {
        cases: vec![empty(), handle()],
    };
    let first = Expression::Inject {
        position: 0_u8.into(),
        payload: 0_u8.into(),
    };
    let zero = NatExpr::Literal { value: 0_u8.into() };
    // In scope are an empty tuple, a handle, a natural and a Boolean, the first of them nearest.
    let around = [
        compute(Ty::Nat, Expression::Natural { value: zero }),
        compute(handle(), named(0)),
        compute(empty(), tuple(&[])),
    ];
    for (ty, value, accepted) in [
        (Ty::Bool, Expression::Boolean { value: true }, true),
        (beside(Ty::Bool), tuple(&[3, 3]), true),
        (row(0), sequence(&[]), true),
        (handle(), named(2), false),
        (row(1), sequence(&[1]), false),
        (beside(handle()), tuple(&[3, 1]), false),
        (either, first, false),
    ] {
        let mut statements = around.to_vec();
        statements.push(compute(ty.clone(), value));
        statements.push(Statement::Op {
            r#type: empty(),
            key: send(),
            statics: StaticArgs {
                naturals: vec![],
                families: vec![ty.clone()],
            },
            arguments: positions(&[0]),
        });
        let mut code = program(Ty::Bool, 0, statements);
        code.code.signature.result = empty();
        let units = Units::new(vec![]).expect("no unit");
        let program = Program::new(&code, &units).expect("a program of the core");
        let result = program.run(&mut Writing, &[], &[&[0]], LIMIT);
        let refused = Err(End::Refused(Refused::NotBytes(send())));
        let expected = if accepted { Ok(vec![]) } else { refused };
        assert_eq!(result, expected, "{ty:?}");
    }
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

/// The nearest value sent at a type.
fn sending(ty: Ty) -> Statement {
    Statement::Op {
        r#type: empty(),
        key: send(),
        statics: StaticArgs {
            naturals: vec![],
            families: vec![ty],
        },
        arguments: positions(&[0]),
    }
}

/// The type of the sequences of one item.
fn row(ty: Ty) -> Ty {
    rows(ty, 1)
}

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

/// Bodies under a package, one in the other, with a `send` in the inmost of an empty tuple that is
/// wrapped some times. The body of the package's operation does something with the value and sends
/// what is nearest then at some type, which the package around takes; so the run is about twice as
/// deep as the code. The operation of the outermost package only does something with the value.
fn relayed(
    levels: usize,
    wraps: usize,
    relay: (Ty, Vec<Statement>),
    last: Vec<Statement>,
) -> Resolved {
    let ran = Ty::Tuple {
        items: vec![empty(), empty()],
    };
    let (ty, wrapping) = wrapped(empty(), wraps);
    let mut statements = least();
    statements.extend(wrapping);
    statements.push(sending(ty));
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

/// The body whose result is what its last statement gives.
fn body(statements: Vec<Statement>) -> Body {
    Body {
        statements,
        result: 0_u8.into(),
    }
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

/// Some statements in the one round of a loop.
fn looped(mut inner: Vec<Statement>) -> Vec<Statement> {
    let pair = Ty::Tuple {
        items: vec![empty(), empty()],
    };
    inner.extend([compute(empty(), tuple(&[])), compute(pair, tuple(&[0, 0]))]);
    let rounds = Statement::Loop {
        r#type: empty(),
        bound: literal(1),
        state: empty(),
        initial: 0_u8.into(),
        over: vec![],
        item: empty(),
        body: body(inner),
    };
    vec![compute(empty(), tuple(&[])), rounds]
}

/// Some statements in the one round of a search, which finds something.
fn searched(mut inner: Vec<Statement>) -> Vec<Statement> {
    let found = Expression::Inject {
        position: 1_u8.into(),
        payload: 0_u8.into(),
    };
    let result = Ty::Variant {
        cases: vec![empty(), empty()],
    };
    inner.push(compute(result.clone(), found));
    let rounds = Statement::Search {
        r#type: result,
        bound: literal(1),
        state: empty(),
        initial: 0_u8.into(),
        over: vec![],
        result: empty(),
        body: body(inner),
    };
    vec![compute(empty(), tuple(&[])), rounds]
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

/// Do something on a thread of the usual size.
fn on_a_thread(run: impl FnOnce() + Send + 'static) {
    let thread = std::thread::Builder::new().stack_size(2 << 20);
    let ran = thread.spawn(run).expect("a thread");
    ran.join().expect("no panic");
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
    statements.extend([
        compute(
            Ty::Bool,
            called("data.eq", vec![], vec![ty.clone()], &[0, 0]),
        ),
        compute(
            Ty::Bytes,
            called("format.write", vec![literal(0)], vec![ty.clone()], &[1]),
        ),
        compute(
            found.clone(),
            called("format.read", vec![literal(0)], vec![ty], &[0]),
        ),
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

    // Each package but the outermost wraps the value twice more.
    let levels = (DEPTH - 1) / 2;
    let wraps = TYPE_DEPTH - 1 - 2 * (levels - 1);
    on_a_thread(move || {
        let at = |wraps| {
            let code = relayed(levels, wraps, wrapped(asked(), 2), deep(asked()));
            run(&code, &[], &[&[0]], LIMIT)
        };
        assert_eq!(at(wraps), Ok(vec![0]));
        assert_eq!(at(wraps + 1), Err(End::Refused(Refused::Depth)));
    });
}

/// Bodies count to the limit and no further, in whatever form one stands in the other.
#[test]
fn a_run_is_refused_where_it_is_too_deep() {
    type Form = (fn(usize) -> Resolved, usize, &'static [u8]);
    let forms: [Form; 5] = [
        (|levels| nested(levels, branched, least()), DEPTH - 1, &[]),
        (|levels| nested(levels, looped, least()), DEPTH - 1, &[]),
        (|levels| nested(levels, searched, least()), DEPTH - 1, &[]),
        (chained, DEPTH - 1, &[]),
        // The program, the bodies around the `send`, and then the body of each package's operation.
        (
            |levels| relayed(levels, 0, (asked(), vec![]), vec![]),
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
                let code = relayed(levels, 0, (ty, vec![]), vec![]);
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
        let mut code = relayed(2, 0, (row(asked()), vec![]), vec![]);
        let family = (0..wraps).fold(Ty::Bool, |ty, _| tuple(ty));
        code.packages[0].0.families.push(family);
        run(&code, &[], &[&[0]], LIMIT)
    };
    assert_eq!(bound(TYPE_DEPTH - 2), Ok(vec![0]));
    assert_eq!(bound(TYPE_DEPTH - 1), refused);
}
