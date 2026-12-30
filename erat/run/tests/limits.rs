//! What a run is refused for and what this machine bounds, on programs that the cases do not hold.

use erat_cases::build::{
    byte_string, called, compute, constant, doing, empty, index, literal, looped, natural, package,
    parameter, positions, program, rows, run, searched, send, sending, size, tuple,
};
use erat_cases::runs::{LIMIT, UseLine, deployments, key};
use erat_code::{
    Atom, Bytes, Expression, NatExpr, OperationDecl, OperationKey, OperationStatics, Resolved,
    ResolvedPackage, Size, Statement, StaticArgs, Ty, TypeDecl, decode,
};
use erat_run::{End, Limit, Operation, Program, Refused, Run, Units, Value, World};
use num_bigint::BigUint;

/// Two to a power, as a size.
fn power(exponent: u64) -> Size {
    size(vec![(1, vec![], literal(exponent))])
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

/// A way in which a run makes more: its name, a program, the natural that the program is given if
/// it takes one, the argument, and the least limit at which the run ends. That is the most bytes of
/// a natural or a string that it makes, or the most items of a sequence; or how many items the
/// sequences of a value have together, where the value is read.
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
    // A line that is joined to itself is copied, and one that goes on is not.
    let string = |length| {
        let value = Bytes(vec![7; length]);
        compute(Ty::Bytes, Expression::Bytes { value })
    };
    let mut line = vec![string(1020)];
    for _ in 0..4 {
        let joined = called("bytes.concat", vec![], vec![], &[1, 0]);
        line.extend([string(1), compute(Ty::Bytes, joined)]);
    }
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
            "a line that goes on",
            doing(Ty::Bool, 0, line),
            None,
            vec![0],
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
    let raised = |base: u8, exponent: u16| NatExpr::Pow {
        base: constant(base),
        exponent: constant(exponent),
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
        ("a power", number(raised(3, 651)), None, vec![0], 129),
        // It has 1,032 bits, which is all that so many bytes hold.
        (
            "a power of two",
            number(raised(2, 1031)),
            None,
            vec![0],
            129,
        ),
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

/// Each way of making more is refused at a limit of one less than it needs, and at no higher one.
#[test]
fn a_value_above_the_limit_is_refused() {
    for (name, code, natural, argument, least) in ways_of_functions().iter().chain(&ways_of_code())
    {
        let at = |limit| run(code, natural.as_slice(), &[argument], Limit(limit));
        assert!(at(*least).is_ok(), "{name}: {:?}", at(*least));
        assert_eq!(at(least - 1), OVER_LIMIT, "{name}");
    }
}

/// A world that asks an operation for its bytes, as a hash does, and holds the longest.
struct Measuring(usize);

impl World for Measuring {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        let strings = operation.argument_strings()?;
        let arguments = strings.iter().map(|string| string.bytes().len()).sum();
        for length in [operation.static_bytes()?.len(), arguments] {
            self.0 = self.0.max(length);
        }
        Ok(Value::tuple(vec![]))
    }
}

/// The bytes that an operation is asked at are within the limit too, those of its types and those
/// of its arguments.
#[test]
fn an_operation_of_more_bytes_than_the_limit_is_refused() {
    let units = Units::new(vec![], vec![]).expect("no unit");
    let (many, repeating) = repeated(Ty::Bool);
    let text = Expression::Bytes {
        value: Bytes(vec![7; 1024]),
    };
    let zero = Expression::Natural {
        value: *constant(0_u8),
    };
    let below = Ty::Bounded { bound: power(8000) };
    // The first type is written with each of its 1,024 items, the second in one byte, and the
    // last with its bound, which has a byte for seven of its bits.
    for (ty, mut statements) in [
        (many, repeating),
        (Ty::Bytes, vec![compute(Ty::Bytes, text)]),
        (below.clone(), vec![compute(below, zero)]),
    ] {
        statements.push(sending(ty));
        let code = doing(Ty::Bool, 0, statements);
        let program = Program::new(&code, &units).expect("a program of the core");
        let mut world = Measuring(0);
        let mut at = |limit| program.run(&mut world, &[], &[&[0]], Limit(limit));
        assert_eq!(at(LIMIT.0), Ok(vec![]));
        let longest = world.0;
        assert!(longest >= 1024);
        let mut at = |limit| program.run(&mut world, &[], &[&[0]], Limit(limit));
        assert_eq!(at(longest), Ok(vec![]));
        assert_eq!(at(longest - 1), OVER_LIMIT);
    }
}

/// The bytes of all arguments together are within the limit, and not those of each alone.
#[test]
fn arguments_of_more_bytes_than_the_limit_are_refused() {
    let both = OperationDecl {
        key: OperationKey::Declared { key: key("both") },
        statics: OperationStatics {
            naturals: 0_u8.into(),
            types: vec![],
        },
        parameters: vec![Ty::Bytes; 2],
        reply: empty(),
    };
    let text = Expression::Bytes {
        value: Bytes(vec![7; 1024]),
    };
    let asked = Statement::Op {
        r#type: empty(),
        key: both.key.clone(),
        statics: StaticArgs {
            naturals: vec![],
            families: vec![],
        },
        arguments: positions(&[0, 0]),
    };
    let mut code = doing(Ty::Bool, 0, vec![compute(Ty::Bytes, text), asked]);
    code.code.header.vocabulary.operations = vec![both.clone()];
    let mut declaring = UseLine::first("hashes.txt", "hashes");
    declaring.declared.operations = vec![both];
    let declaring = declaring.supplied().expect("a unit of the tests");
    let units = Units::new(vec![], vec![declaring]).expect("one unit");
    let program = Program::new(&code, &units).expect("a program of the unit");
    let at = |limit| program.run(&mut Measuring(0), &[], &[&[0]], Limit(limit));
    assert_eq!(at(2048), Ok(vec![]));
    assert_eq!(at(2047), OVER_LIMIT);
}

/// A world that looks for each string that it is asked at among the bytes of the arguments: at the
/// place where the argument holds it, and not a copy.
struct Looking(Vec<bool>);

impl World for Looking {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        let strings = operation.argument_strings()?;
        for argument in &operation.arguments {
            if let Value::Bytes(text) = argument {
                let mut strings = strings.iter();
                let found = strings.any(|string| std::ptr::eq(&*string.bytes(), &*text.bytes()));
                self.0.push(found);
            }
        }
        Ok(Value::tuple(vec![]))
    }
}

/// A string that an operation is asked at is not copied for a hash. The line of a proof has the
/// whole claim in it and is asked at each block of coins, so where a claim is long its copies would
/// be much of what a verifier does.
#[test]
fn a_string_is_asked_at_as_it_stands() {
    let units = Units::new(vec![], vec![]).expect("no unit");
    let text = Expression::Bytes {
        value: Bytes(vec![7; 1024]),
    };
    let statements = vec![compute(Ty::Bytes, text), sending(Ty::Bytes)];
    let code = doing(Ty::Bool, 0, statements);
    let program = Program::new(&code, &units).expect("a program of the core");
    let mut world = Looking(vec![]);
    let run = program.run(&mut world, &[], &[&[0]], LIMIT);
    assert_eq!((run, world.0), (Ok(vec![]), vec![true]));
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
    let alone = |one: UseLine| {
        let one = one.supplied().expect("a use of a unit of the library");
        Units::new(vec![], vec![one]).expect("one unit")
    };
    let line = |width, capacity| {
        let mut line = UseLine::first("hashes.txt", "transport");
        let slots = rows(byte_string(literal(width)), capacity);
        line.declared.operations[0].reply = slots;
        alone(line)
    };
    assert!(Program::new(&code, &line(2, 3)).is_ok());
    let refused = |code: &Resolved, units: Units, name| {
        let why = Program::new(code, &units).expect_err("a declaration of no unit");
        assert_eq!(why, Refused::Declaration(key(name)));
    };
    refused(
        &code,
        Units::new(vec![], vec![]).expect("no unit"),
        "seed.slot",
    );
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
    // A unit declares the type `field`, of which there are coins. A program says so as well.
    for (coin, same) in [(true, true), (false, false)] {
        let units = alone(UseLine::first("fields.txt", "arithmetic"));
        let mut typed = program(Ty::Bool, 0, vec![]);
        let types = &mut typed.code.header.vocabulary.types;
        types.push(TypeDecl {
            key: key("field"),
            coin,
        });
        assert_eq!(Program::new(&typed, &units).is_ok(), same);
    }
}

/// A world that writes the arguments of what it is asked, as a hash is asked, and replies nothing.
struct Writing;

impl World for Writing {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        operation.argument_strings()?;
        Ok(Value::tuple(vec![]))
    }
}

/// An operation that takes what may hold a handle, wherever in it, has no bytes: its declaration
/// says so, and not the value. A row of no handle is data.
#[test]
fn an_argument_that_may_hold_a_handle_is_refused() {
    let handle_at = |naturals| Ty::Handle {
        kind: key("flag"),
        naturals,
        types: vec![],
    };
    let handle = || handle_at(vec![]);
    let row = |length| rows(handle(), length);
    // The item is a handle of the kind at its position.
    let position = size(vec![(1, vec![index(0)], size(vec![]))]);
    let placed = rows(handle_at(vec![position]), 1);
    let beside = |ty| Ty::Tuple {
        items: vec![Ty::Bool, ty],
    };
    let named = |naturals, name: u8| Expression::NamedHandle {
        kind: key("flag"),
        statics: StaticArgs {
            naturals,
            families: vec![],
        },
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
    // In scope are an empty tuple, a handle of the kind at no natural, one of the kind at zero, a
    // natural and a Boolean, the first of them nearest.
    let around = [
        compute(Ty::Nat, Expression::Natural { value: zero }),
        compute(handle_at(vec![literal(0)]), named(vec![literal(0)], 0)),
        compute(handle(), named(vec![], 1)),
        compute(empty(), tuple(&[])),
    ];
    for (ty, value, accepted) in [
        (Ty::Bool, Expression::Boolean { value: true }, true),
        (beside(Ty::Bool), tuple(&[4, 4]), true),
        (row(0), sequence(&[]), true),
        (handle(), named(vec![], 3), false),
        (row(1), sequence(&[1]), false),
        (placed, sequence(&[2]), false),
        (beside(handle()), tuple(&[4, 1]), false),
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
        let units = Units::new(vec![], vec![]).expect("no unit");
        let program = Program::new(&code, &units).expect("a program of the core");
        let result = program.run(&mut Writing, &[], &[&[0]], LIMIT);
        let refused = Err(End::Refused(Refused::NotBytes(send())));
        let expected = if accepted { Ok(vec![]) } else { refused };
        assert_eq!(result, expected, "{ty:?}");
    }
}
