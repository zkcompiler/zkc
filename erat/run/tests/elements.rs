//! Values of primitive types where the cases do not reach: what a unit may declare, the limit of a
//! run at an element, a type that only an instance names, two such types beside each other, and a
//! type whose values pass a test.

use erat_cases::build::{called, compute, doing, empty, literal, package, program, rows, run_with};
use erat_cases::runs::{LIMIT, UseLine, key};
use erat_code::{
    Expression, FamilySignature, Resolved, ResolvedPackage, Ty, TypeClass, TypeDecl, UnitName,
    Vocabulary,
};
use erat_run::{
    ARITHMETIC, Basis, Call, Declared, End, Function, Ground, Label, Limit, Natural, PRIME_GROUP,
    Part, Primitive, Program, Refused, Run, Scope, TREE, Unit, Units, Use, Value, Values,
    write_value,
};
use num_bigint::BigUint;
use std::{rc::Rc, slice};

/// The unit at a use with some arguments. It declares the same at all of them.
fn used(arguments: Vec<BigUint>) -> Result<Use, Refused> {
    let one = UseLine::first("fields.txt", "arithmetic");
    UseLine { arguments, ..one }.supplied()
}

/// The primitive type of a unit that has one, at some arguments.
fn type_of(unit: &Unit, arguments: &[BigUint]) -> Primitive {
    let types = (unit.types)(&key(unit.name), arguments).expect("arguments that the unit takes");
    let [ty] = types.as_slice() else {
        panic!("one type");
    };
    ty.clone()
}

/// What a function of a unit gives at no static values, where the unit declares some types.
fn at_none(function: Function, types: &[Rc<Primitive>], arguments: &[&Value]) -> Run<Value> {
    let scope = &Scope {
        naturals: Rc::default(),
        families: Rc::default(),
        indices: vec![],
        basis: Basis::new(LIMIT, Rc::default()),
    };
    function(Call {
        naturals: &[],
        families: &[],
        scope,
        arguments,
        types,
    })
}

/// The number that the naturals of the values of a type are below.
fn size(ty: &Primitive) -> BigUint {
    match &ty.values {
        Values::Ranked(size) | Values::Tested(size, ..) => size.clone(),
        Values::Strings => panic!("a type with a size"),
    }
}

/// The unit takes a number of elements that is not zero, and a number of bytes that hold each of
/// their ranks.
#[test]
fn the_unit_takes_a_modulus_and_the_bytes_that_hold_it() {
    let two = BigUint::from(2_u8);
    let some: [[BigUint; 2]; 7] = [
        [1_u8.into(), 0_u8.into()],
        [2_u8.into(), 1_u8.into()],
        [256_u16.into(), 1_u8.into()],
        [257_u16.into(), 2_u8.into()],
        [257_u16.into(), 9_u8.into()],
        [two.pow(256), 32_u8.into()],
        [7_u8.into(), usize::MAX.into()],
    ];
    for arguments in some {
        used(arguments.to_vec()).expect("a use that the unit takes");
        let ty = type_of(&ARITHMETIC, &arguments);
        assert_eq!([size(&ty), ty.width.into()], arguments);
    }
    let none: [Vec<BigUint>; 9] = [
        vec![],
        vec![7_u8.into()],
        vec![7_u8.into(), 1_u8.into(), 1_u8.into()],
        vec![0_u8.into(), 0_u8.into()],
        vec![0_u8.into(), 1_u8.into()],
        vec![2_u8.into(), 0_u8.into()],
        vec![257_u16.into(), 1_u8.into()],
        vec![two.pow(256) + 1_u8, 32_u8.into()],
        vec![7_u8.into(), BigUint::from(usize::MAX) + 1_u8],
    ];
    for arguments in none {
        let refused = used(arguments.clone()).expect_err("a use that the unit does not take");
        assert!(matches!(refused, Refused::Unit { .. }), "{arguments:?}");
    }
}

fn field() -> Ty {
    Ty::Primitive { key: key("field") }
}

/// The elements of a size in so many bytes, with a way to run a program over them.
struct Elements(Units);

impl Elements {
    fn new(size: BigUint, width: u32) -> Self {
        let one = used(vec![size, width.into()]).expect("a use that the unit takes");
        Self(Units::new(vec![], vec![one]).expect("one unit"))
    }

    /// The end of a run of a program over the unit on one argument, at a limit.
    fn run(&self, mut code: Resolved, argument: &[u8], limit: usize) -> Run<Vec<u8>> {
        let one = used(vec![1_u8.into(), 0_u8.into()]).expect("a use that the unit takes");
        code.code.header.vocabulary = one.declared.vocabulary;
        run_with(&self.0, &code, &[], &[argument], Limit(limit))
    }
}

/// The program that computes a function of two elements on its argument twice.
fn doubled(name: &str) -> Resolved {
    let value = called(name, vec![], vec![], &[0, 0]);
    doing(field(), 0, vec![compute(field(), value)])
}

/// The limit of a run is asked of the number of the elements, which is an argument of the unit, so
/// the lowest element is refused where the highest is; and of the format of an element, in all of
/// its bytes. It is not asked of a sum, a difference or a product before it is reduced, nor of the
/// bytes of an element that is read.
#[test]
fn an_element_above_the_limit_is_refused() {
    let two = BigUint::from(2_u8);
    let coin = |bytes: usize| {
        let coin = Ty::Variant {
            cases: vec![empty(), field()],
        };
        let value = called("coin.decode", vec![], vec![field()], &[0]);
        let mut text = vec![u8::try_from(bytes).expect("a short string")];
        text.extend(vec![255; bytes]);
        (doing(Ty::Bytes, 0, vec![compute(coin, value)]), text)
    };
    let nothing = || doing(field(), 0, vec![]);
    let of_one = |name, ty| {
        doing(
            ty,
            0,
            vec![compute(field(), called(name, vec![], vec![], &[0]))],
        )
    };
    // An element less twice itself, which is below zero where the element is one.
    let below = doing(
        field(),
        0,
        vec![
            compute(field(), called("field.add", vec![], vec![], &[0, 0])),
            compute(field(), called("field.sub", vec![], vec![], &[1, 0])),
        ],
    );
    let format = called("format.write", vec![literal(0)], vec![field()], &[0]);
    let format = doing(field(), 0, vec![compute(Ty::Bytes, format)]);
    // The size, the bytes of an element, the program, its argument, and the least limit.
    let greatest = |bytes: u32| two.pow(8 * bytes) - 1_u8;
    let (long, byte) = (greatest(100), greatest(1));
    let cases = [
        (
            "the highest",
            long.clone(),
            100,
            nothing(),
            [&[254][..], &[255; 99]].concat(),
            100,
        ),
        (
            "the lowest",
            long.clone(),
            100,
            nothing(),
            vec![0; 100],
            100,
        ),
        ("one element", 1_u8.into(), 0, nothing(), vec![], 1),
        ("more bytes", byte.clone(), 100, nothing(), vec![0; 100], 1),
        ("a format", byte.clone(), 100, format, vec![0; 100], 100),
        ("a sum", byte.clone(), 1, doubled("field.add"), vec![254], 1),
        (
            "a difference",
            byte.clone(),
            1,
            doubled("field.sub"),
            vec![254],
            1,
        ),
        (
            "a difference below zero",
            byte.clone(),
            1,
            below,
            vec![1],
            1,
        ),
        (
            "a product",
            byte.clone(),
            1,
            doubled("field.mul"),
            vec![254],
            1,
        ),
        (
            "an inverse",
            byte.clone(),
            1,
            of_one("field.inv", field()),
            vec![254],
            1,
        ),
        // The first of the two naturals has more bytes than an element, and the second has fewer.
        (
            "a natural",
            byte,
            1,
            of_one("field.of", Ty::Nat),
            vec![128, 2],
            2,
        ),
        (
            "a short natural",
            long,
            100,
            of_one("field.of", Ty::Nat),
            vec![7],
            100,
        ),
        ("a coin", greatest(8), 8, coin(8).0, coin(8).1, 8),
        ("a longer coin", greatest(8), 8, coin(9).0, coin(9).1, 9),
    ];
    for (name, size, width, code, argument, least) in cases {
        let elements = Elements::new(size, width);
        let at = |limit| elements.run(code.clone(), &argument, limit);
        assert_eq!(at(least), Ok(vec![]), "{name}");
        let refused = Err(End::Refused(Refused::Limit));
        assert_eq!(at(least - 1), refused, "{name}");
    }
}

/// A unit with two primitive types whose size no argument says, each of a hundred bytes: the values
/// of one are ranks, and those of the other pass a test.
static LONG: Unit = Unit {
    name: "long",
    version: 1,
    part: Part::Protocol,
    meaning: None,
    types: |_, arguments| {
        let long = |name, values| Primitive {
            key: key(name),
            width: 100,
            values,
        };
        let size = || BigUint::from(2_u8).pow(800);
        let tested = Values::Tested(size(), |_, _| true, vec![]);
        let types = || {
            vec![
                long("ranked", Values::Ranked(size())),
                long("tested", tested),
            ]
        };
        arguments.is_empty().then(types)
    },
    function: |_, _| None,
};

/// The limit is asked of the greatest natural below the size of a type, so the lowest value is
/// refused where the highest is, and so for a type whose values pass a test. It is not asked of the
/// size, which has a byte more here.
#[test]
fn a_type_above_the_limit_is_refused() {
    let vocabulary = Vocabulary {
        types: [("ranked", true), ("tested", false)]
            .map(|(name, coin)| TypeDecl {
                key: key(name),
                coin,
            })
            .into(),
        functions: vec![],
        operations: vec![],
        kinds: vec![],
    };
    let unit = UnitName {
        key: key("long"),
        version: 1_u8.into(),
    };
    let declared = Declared::alone(vocabulary.clone());
    let one = Use::new(&[&LONG], key("long"), unit, vec![], declared);
    let units = Units::new(vec![], vec![one.expect("a use")]).expect("one unit");
    for name in ["ranked", "tested"] {
        let mut code = doing(Ty::Primitive { key: key(name) }, 0, vec![]);
        code.code.header.vocabulary = vocabulary.clone();
        for value in [[0; 100], [255; 100]] {
            let at = |limit| run_with(&units, &code, &[], &[&value], Limit(limit));
            assert_eq!(at(100), Ok(vec![]), "{name}");
            assert_eq!(at(99), Err(End::Refused(Refused::Limit)), "{name}");
        }
    }
}

/// The bytes of an element are as many as the deployment says, and other bytes are none of it.
#[test]
fn an_element_is_read_in_all_of_its_bytes() {
    let echo = || program(field(), 0, vec![]);
    let no_value = Err(End::Refused(Refused::Argument(0)));
    let elements = Elements::new(257_u16.into(), 3);
    for (bytes, read) in [
        (&[0, 0, 0][..], true),
        (&[0, 1, 0], true),
        (&[1, 1, 0], false),
        (&[0, 0, 1], false),
        (&[0, 0], false),
        (&[0, 0, 0, 0], false),
        (&[], false),
    ] {
        let expected = if read {
            Ok(bytes.to_vec())
        } else {
            no_value.clone()
        };
        assert_eq!(elements.run(echo(), bytes, 8), expected, "{bytes:?}");
    }
    // One element is written in no byte.
    let one = Elements::new(1_u8.into(), 0);
    assert_eq!(one.run(echo(), &[], 8), Ok(vec![]));
}

/// An element of more bytes than any string has is not read. One that a coin gives is not written:
/// its format is above the limit, or there is no memory for it.
#[test]
fn an_element_of_more_bytes_than_a_string_is_not_written() {
    let half = usize::MAX / 2;
    for width in [half + 1, usize::MAX] {
        let one = used(vec![2_u8.into(), width.into()]).expect("a use that the unit takes");
        let elements = Elements(Units::new(vec![], vec![one]).expect("one unit"));
        let read = elements.run(program(field(), 0, vec![]), &[0; 8], usize::MAX);
        assert_eq!(read, Err(End::Refused(Refused::Argument(0))));
        let coin = Ty::Variant {
            cases: vec![empty(), field()],
        };
        let decoded = called("coin.decode", vec![], vec![field()], &[0]);
        let format = called("format.write", vec![literal(0)], vec![coin.clone()], &[0]);
        let mut statements = vec![compute(coin, decoded)];
        let argument = [1, 1];
        let made = elements.run(doing(Ty::Bytes, 0, statements.clone()), &argument, 8);
        assert_eq!(made, Ok(vec![]));
        statements.push(compute(Ty::Bytes, format));
        let code = doing(Ty::Bytes, 0, statements);
        for limit in [8, half] {
            let written = elements.run(code.clone(), &argument, limit);
            assert_eq!(written, Err(End::Refused(Refused::Limit)), "{width}");
        }
        let written = elements.run(code, &argument, usize::MAX);
        assert!(matches!(written, Err(End::NotRun(_))), "{written:?}");
    }
}

/// A unit with a primitive type of so many values in so many bytes, its arguments.
static POINTS: Unit = Unit {
    name: "points",
    version: 1,
    part: Part::Protocol,
    meaning: None,
    types: |_, arguments| {
        let [size, width] = arguments else {
            return None;
        };
        Some(vec![Primitive {
            key: key("point"),
            width: usize::try_from(width).ok()?,
            values: Values::Ranked(size.clone()),
        }])
    },
    function: |_, _| None,
};

/// A use of the unit, which declares its type.
fn points(size: u32, width: u32) -> Result<Use, Refused> {
    let unit = UnitName {
        key: key("points"),
        version: 1_u8.into(),
    };
    let vocabulary = Vocabulary {
        types: vec![TypeDecl {
            key: key("point"),
            coin: true,
        }],
        functions: vec![],
        operations: vec![],
        kinds: vec![],
    };
    let arguments = vec![size.into(), width.into()];
    let declared = Declared::alone(vocabulary);
    Use::new(&[&POINTS], key("points"), unit, arguments, declared)
}

/// Of every unit it is asked that a primitive type has a value and that its bytes hold each.
#[test]
fn a_type_whose_bytes_do_not_hold_its_values_is_refused() {
    assert!(points(256, 1).is_ok());
    for (size, width) in [(257, 1), (2, 0), (0, 0), (0, 4)] {
        let refused = points(size, width).expect_err("a type of too few bytes or of no value");
        assert!(matches!(refused, Refused::Unit { .. }), "{size} {width}");
    }
}

/// An instance binds a primitive type that its code does not declare. A unit declares it, or the
/// program is refused, wherever the type and the instance stand. That another primitive type is
/// declared does not help.
#[test]
fn a_type_that_an_instance_names_is_one_of_a_unit() {
    let mut code = program(
        Ty::Parameter {
            position: 0_u8.into(),
            arguments: vec![],
        },
        0,
        vec![],
    );
    code.code.header.families = vec![FamilySignature {
        arity: 0_u8.into(),
        bound: TypeClass::Data,
    }];
    let units = |one| Units::new(vec![], vec![one]).expect("one unit");
    let elements = used(vec![257_u16.into(), 2_u8.into()]).expect("a use that the unit takes");
    let points = points(257, 2).expect("a use that the unit takes");
    let (with, without) = (units(elements), units(points));
    let handle = Ty::Handle {
        kind: key("kind"),
        naturals: vec![],
        types: vec![field()],
    };
    let either = Ty::Variant {
        cases: vec![Ty::Nat, field()],
    };
    let pair = Ty::Tuple {
        items: vec![Ty::Nat, field()],
    };
    for (bound, format) in [
        (field(), Some(vec![0, 1])),
        (rows(field(), 2), Some(vec![0, 1, 2, 0])),
        (pair, Some(vec![7, 0, 1])),
        (either, Some(vec![1, 0, 1])),
        (handle, None),
    ] {
        code.families = vec![bound];
        let inner = ResolvedPackage {
            code: package(vec![]),
            naturals: 0_u8.into(),
            families: code.families.clone(),
            interfaces: vec![],
            slots: vec![],
            packages: vec![],
        };
        let mut packaged = program(Ty::Bool, 0, vec![]);
        packaged.packages.push((inner, vec![]));
        let mut filled = program(Ty::Bool, 0, vec![]);
        filled.slots.push((code.clone(), vec![]));
        for one in [&code, &packaged, &filled] {
            assert!(Program::new(one, &with).is_ok());
            let refused = Program::new(one, &without).expect_err("a type of no unit");
            assert_eq!(refused, Refused::Declaration(key("field")));
        }
        if let Some(format) = format {
            let echoed = run_with(&with, &code, &[], &[&format], LIMIT);
            assert_eq!(echoed, Ok(format));
        }
    }
}

/// Each of two primitive types is written in its own bytes and has its own values.
#[test]
fn two_primitive_types_are_told_apart() {
    let points = points(3, 1).expect("a use that the unit takes");
    let point = Ty::Primitive { key: key("point") };
    let elements = used(vec![257_u16.into(), 2_u8.into()]).expect("a use that the unit takes");
    let pair = Ty::Tuple {
        items: vec![point, field()],
    };
    let mut code = program(pair, 0, vec![]);
    let types = &mut code.code.header.vocabulary.types;
    types.extend(points.declared.vocabulary.types.clone());
    types.extend(elements.declared.vocabulary.types.clone());
    let no_value = Err(End::Refused(Refused::Argument(0)));
    for uses in [
        vec![points.clone(), elements.clone()],
        vec![elements, points],
    ] {
        let units = Units::new(vec![], uses).expect("two units");
        let at = |bytes: &[u8]| run_with(&units, &code, &[], &[bytes], LIMIT);
        assert_eq!(at(&[2, 0, 1]), Ok(vec![2, 0, 1]));
        assert_eq!(at(&[3, 0, 1]), no_value);
        assert_eq!(at(&[2, 1, 1]), no_value);
    }
}

/// What a world replies as an element is one of the type.
#[test]
fn a_rank_that_no_element_has_is_none() {
    let ty = Rc::new(type_of(&ARITHMETIC, &[257_u16.into(), 2_u8.into()]));
    assert!(Value::primitive(&ty, 256_u16, LIMIT).is_ok());
    for rank in [257_u16, 258] {
        let none = Value::primitive(&ty, rank, LIMIT).expect_err("no element");
        assert!(matches!(none, End::Fault(_)), "{none:?}");
    }
}

/// A world can reply a value whose natural is that of no element, since the variant is public. The
/// sum and the difference with such a one are the element that the remainder is, or a fault. With
/// two elements they are no fault. Below a size of zero there is no element.
#[test]
fn a_sum_with_what_is_no_element_is_an_element_or_a_fault() {
    let made = |ty: &Rc<Primitive>, natural: u32| match Value::natural(natural, LIMIT) {
        Ok(Value::Nat(natural)) => Value::Primitive(ty.clone(), natural),
        other => panic!("a natural: {other:?}"),
    };
    let mut faults = 0;
    for size in [5_u32, 0] {
        let of_five = type_of(&ARITHMETIC, &[5_u8.into(), 1_u8.into()]);
        let values = Values::Ranked(size.into());
        let ty = Rc::new(Primitive { values, ..of_five });
        for (left, right) in (0..16_u32).flat_map(|left| (0..16).map(move |right| (left, right))) {
            for (name, remainder) in [
                ("field.add", (left + right).checked_rem(size)),
                ("field.sub", (left + 15 - right).checked_rem(size)),
            ] {
                let function = (ARITHMETIC.function)(&key("arithmetic"), name.as_bytes());
                let function = function.expect("a function of the unit");
                let pair = [&made(&ty, left), &made(&ty, right)];
                match at_none(function, slice::from_ref(&ty), &pair) {
                    Ok(Value::Primitive(_, natural)) => {
                        assert_eq!(remainder.map(BigUint::from).as_ref(), Some(&*natural));
                    }
                    Err(End::Fault(_)) => {
                        assert!(
                            left >= size || right >= size,
                            "{name} of {left} and {right}"
                        );
                        faults += 1;
                    }
                    other => panic!("{name} of {left} and {right}: {other:?}"),
                }
            }
        }
    }
    // Each of the 512 at the size of zero is one, and some at the size of five.
    assert!(faults > 512, "{faults}");
}

/// Two types of as many elements in as many bytes are two, and an element of one is none of the
/// other. No checked code brings two such elements together, so it is asked of the functions here,
/// and of a run of code that the check refuses.
#[test]
fn elements_of_two_types_are_never_taken_for_each_other() {
    let arguments = vec![257_u16.into(), 2_u8.into()];
    let of = |unit| Rc::new(type_of(unit, &arguments));
    let (here, there) = (of(&ARITHMETIC), of(&POINTS));
    let points = points(257, 2).expect("a use that the unit takes");
    let elements = used(arguments).expect("a use that the unit takes");
    let one = |ty| Value::primitive(ty, 1_u8, LIMIT).expect("an element");
    let ground = |ty: &Rc<Primitive>| Ground::Primitive(ty.clone());
    let faults = |end: Run<Vec<u8>>| matches!(end, Err(End::Fault(_)));

    assert_eq!(
        write_value(&ground(&here), &one(&here), LIMIT),
        Ok(vec![1, 0])
    );
    assert!(faults(write_value(&ground(&here), &one(&there), LIMIT)));

    // The label of a handle has the type of what is held.
    let label = |ty| {
        Rc::new(Label {
            kind: key("kind"),
            naturals: vec![],
            types: vec![ground(ty)],
        })
    };
    let handle = |ty| Value::Handle(label(ty), Natural::default());
    let written = |ty, value| write_value(&Ground::Handle(label(ty)), &value, LIMIT);
    assert_eq!(written(&here, handle(&here)), Ok(vec![]));
    assert!(faults(written(&here, handle(&there))));

    let add =
        (ARITHMETIC.function)(&key("arithmetic"), b"field.add").expect("a function of the unit");
    let added = |left, right| {
        let sum = at_none(add, slice::from_ref(left), &[&one(left), &one(right)]);
        sum.and_then(|sum| write_value(&ground(left), &sum, LIMIT))
    };
    assert_eq!(added(&here, &here), Ok(vec![2, 0]));
    assert!(faults(added(&here, &there)));

    // Whether the first of two elements is the second, and whether it is itself.
    let point = Ty::Primitive { key: key("point") };
    let pair = Ty::Tuple {
        items: vec![field(), point.clone()],
    };
    let item = |tuple: u8, position: u8| Expression::Project {
        tuple: tuple.into(),
        position: position.into(),
    };
    let units = Units::new(vec![], vec![points, elements]).expect("two units");
    for (compared, same) in [([0, 1], 0), ([1, 1], 1)] {
        let equal = called("data.eq", vec![], vec![field()], &compared);
        let statements = vec![
            compute(field(), item(0, 0)),
            compute(point.clone(), item(1, 1)),
            compute(Ty::Bool, equal),
        ];
        let mut code = program(pair.clone(), 0, statements);
        code.code.signature.result = Ty::Bool;
        let compared = run_with(&units, &code, &[], &[&[1, 0, 1, 0]], LIMIT);
        assert_eq!(compared, Ok(vec![same]));
    }
}

/// A function of a unit takes values of the types that the unit declares in their places, and of no
/// others. No checked code gives it others, so it is asked of the functions here.
#[test]
fn a_function_takes_values_of_the_types_of_its_unit() {
    let at = key("at");
    let of = |unit: &Unit, arguments: Vec<BigUint>| -> Vec<Rc<Primitive>> {
        let types = (unit.types)(&at, &arguments).expect("arguments that the unit takes");
        types.into_iter().map(Rc::new).collect()
    };
    let field = of(&ARITHMETIC, vec![23_u8.into(), 1_u8.into()]);
    let group = of(&PRIME_GROUP, numbers([23, 11, 1, 1]));
    let points = of(&POINTS, vec![23_u8.into(), 1_u8.into()]);
    let digests = of(&TREE, vec![1_u8.into()]);
    let all = [&group[..], &points, &digests].concat();

    for (unit, types, name, taken) in [
        (&ARITHMETIC, &field, "field.add", vec![0, 0]),
        (&ARITHMETIC, &field, "field.mul", vec![0, 0]),
        (&ARITHMETIC, &field, "field.sub", vec![0, 0]),
        (&ARITHMETIC, &field, "field.inv", vec![0]),
        // It takes a natural, and no value of a primitive type.
        (&ARITHMETIC, &field, "field.of", vec![]),
        (&PRIME_GROUP, &group, "field.add", vec![0, 0]),
        (&PRIME_GROUP, &group, "field.mul", vec![0, 0]),
        (&PRIME_GROUP, &group, "group.add", vec![1, 1]),
        (&PRIME_GROUP, &group, "group.scale", vec![0, 1]),
        (&TREE, &digests, "at/tree.unpack", vec![3]),
    ] {
        let function = (unit.function)(&at, name.as_bytes()).expect("a function of the unit");
        let places = || 0..all.len();
        let pairs = places().flat_map(|left| places().map(move |right| vec![left, right]));
        for places in places().map(|one| vec![one]).chain(pairs) {
            let one = |place: &usize| Value::primitive(&all[*place], 1_u8, LIMIT);
            let ones: Vec<_> = places.iter().map(one).collect::<Run<_>>().expect("ones");
            match at_none(function, types, &ones.iter().collect::<Vec<_>>()) {
                Ok(_) => assert_eq!(places, taken, "{name}"),
                Err(End::Fault(_)) => assert_ne!(places, taken, "{name}"),
                Err(other) => panic!("{name}: {other:?}"),
            }
        }
    }
}

/// The use of the group at some numbers: a modulus, an order, and the bytes of an element and of a
/// scalar.
fn group(numbers: &[BigUint]) -> Result<Use, Refused> {
    let one = UseLine::first("groups.txt", "prime_group");
    let arguments = numbers.to_vec();
    UseLine { arguments, ..one }.supplied()
}

fn numbers(numbers: [u64; 4]) -> Vec<BigUint> {
    numbers.map(BigUint::from).to_vec()
}

/// The unit of a group takes a modulus above one, an order above zero, and as many bytes as hold
/// each residue and each scalar.
#[test]
fn the_group_takes_a_modulus_an_order_and_the_bytes_of_both() {
    for some in [
        [23, 11, 1, 1],
        [2, 1, 1, 0],
        [256, 2, 1, 1],
        [257, 256, 2, 1],
        [257, 257, 9, 2],
        [4, u64::MAX, 1, 8],
    ] {
        let arguments = numbers(some);
        group(&arguments).expect("a use that the unit takes");
        let types = (PRIME_GROUP.types)(&key("group"), &arguments);
        let types = types.expect("arguments that the unit takes");
        let said = types.iter().map(|ty| (size(ty), ty.width.into()));
        let [modulus, order, width, scalar_width] = arguments.try_into().expect("four numbers");
        assert!(
            said.eq([(order, scalar_width), (modulus, width)]),
            "{some:?}"
        );
    }
    let more = |last: BigUint| [numbers([23, 11, 1, 1]), vec![last]].concat();
    let far = BigUint::from(usize::MAX) + 1_u8;
    for none in [
        vec![],
        numbers([23, 11, 1, 1])[..3].to_vec(),
        more(1_u8.into()),
        numbers([0, 11, 1, 1]),
        numbers([1, 11, 1, 1]),
        numbers([23, 0, 1, 1]),
        numbers([2, 1, 0, 0]),
        numbers([257, 11, 1, 1]),
        numbers([23, 257, 1, 1]),
        [&numbers([23, 11, 0, 0])[..2], &[far.clone(), 1_u8.into()]].concat(),
        [&numbers([23, 11, 1, 0])[..3], &[far]].concat(),
    ] {
        let refused = group(&none).expect_err("a use that the unit does not take");
        assert!(matches!(refused, Refused::Unit { .. }), "{none:?}");
    }
}

/// A natural is an element of the group where it is below the modulus and its power by the order is
/// one. The power of 24 is one too, modulo 23.
#[test]
fn a_natural_that_does_not_pass_the_test_is_none() {
    let types = (PRIME_GROUP.types)(&key("group"), &numbers([23, 11, 1, 1]));
    let types = types.expect("numbers of a group");
    let element = Rc::new(types[1].clone());
    let is_one = |natural: &u32| match Value::primitive(&element, *natural, LIMIT) {
        Ok(_) => true,
        Err(End::Fault(_)) => false,
        Err(other) => panic!("{natural}: {other:?}"),
    };
    let found: Vec<u32> = (0..60).filter(is_one).collect();
    assert_eq!(found, [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18]);
}

/// The limit is asked of each argument of a unit, of a program that takes nothing from the unit
/// too, and before an argument of the run is read: of the modulus of a group, and of the order, by
/// which each read of an element takes a power. It is not asked of a power before that is reduced.
#[test]
fn the_arguments_of_a_unit_are_within_the_limit() {
    let units = |numbers: &[BigUint]| {
        let one = group(numbers).expect("a use that the unit takes");
        Units::new(vec![], vec![one]).expect("one unit")
    };
    // A residue and a scalar have a hundred bytes at the most, and the long number has one more.
    let long = || BigUint::from(2_u8).pow(800);
    let small = |number: u8| BigUint::from(number);
    for arguments in [
        [long(), small(11), small(100), small(1)],
        [small(23), long(), small(1), small(100)],
    ] {
        let code = doing(Ty::Bool, 0, vec![]);
        let units = units(&arguments);
        let at = |bytes: &[u8], limit| run_with(&units, &code, &[], &[bytes], Limit(limit));
        assert_eq!(at(&[0], 101), Ok(vec![]), "{arguments:?}");
        let none = Err(End::Refused(Refused::Argument(0)));
        assert_eq!(at(&[7], 101), none, "{arguments:?}");
        for bytes in [0, 7] {
            let above = Err(End::Refused(Refused::Limit));
            assert_eq!(at(&[bytes], 100), above, "{arguments:?}");
        }
    }

    let element = || Ty::Primitive { key: key("group") };
    let short = units(&numbers([23, 11, 1, 1]));
    let pair = Ty::Tuple {
        items: vec![field(), element()],
    };
    let item = |position: u8| Expression::Project {
        tuple: position.into(),
        position: position.into(),
    };
    let multiple = called("group.scale", vec![], vec![], &[1, 0]);
    let mut code = program(
        pair,
        0,
        vec![
            compute(field(), item(0)),
            compute(element(), item(1)),
            compute(element(), multiple),
        ],
    );
    code.code.signature.result = element();
    code.code.header.vocabulary = UseLine::first("groups.txt", "prime_group").declared;
    // The tenth power of eighteen is the element that is nine modulo 23.
    let power = run_with(&short, &code, &[], &[&[10, 18]], Limit(1));
    assert_eq!(power, Ok(vec![9]));
}
