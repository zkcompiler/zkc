//! Values of primitive types where the cases do not reach: what a unit may declare, the limit of a
//! run at an element, a type that only an instance names, and two such types beside each other.

use erat_cases::build::{called, compute, doing, empty, literal, package, program, rows, run_with};
use erat_cases::runs::{LIMIT, UseLine, key};
use erat_code::{
    Expression, FamilySignature, Resolved, ResolvedPackage, Ty, TypeClass, TypeDecl, UnitName,
    Vocabulary,
};
use erat_run::{
    ARITHMETIC, Call, Declared, End, Ground, Label, Limit, Natural, Part, Primitive, Program,
    Refused, Run, Unit, Units, Use, Value, write_value,
};
use num_bigint::BigUint;
use std::rc::Rc;

/// The unit at a use with some arguments. It declares the same at all of them.
fn used(arguments: Vec<BigUint>) -> Result<Use, Refused> {
    let one = UseLine::first("fields.txt", "arithmetic");
    UseLine { arguments, ..one }.supplied()
}

/// The primitive type of a unit that has one, at some arguments.
fn type_of(unit: &Unit, arguments: &[BigUint]) -> Primitive {
    let types = (unit.types)(arguments).expect("arguments that the unit takes");
    let [ty] = types.as_slice() else {
        panic!("one type");
    };
    ty.clone()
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
        assert_eq!([ty.size, ty.width.into()], arguments);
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
        Self(Units::new(vec![one]).expect("one unit"))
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

/// The limit of a run is asked of the greatest rank of a primitive type, so the lowest element is
/// refused where the highest is; and of the format of an element, in all of its bytes. It is not
/// asked of a sum or a product before it is reduced, nor of the number of the elements, which the
/// deployment gives.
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
    let format = called("format.write", vec![literal(0)], vec![field()], &[0]);
    let format = doing(field(), 0, vec![compute(Ty::Bytes, format)]);
    // The size, the bytes of an element, the program, its argument, and the least limit.
    let (long, byte) = (two.pow(800), two.pow(8));
    let cases = [
        (
            "the highest",
            long.clone(),
            100,
            nothing(),
            vec![255; 100],
            100,
        ),
        ("the lowest", long, 100, nothing(), vec![0; 100], 100),
        ("one element", 1_u8.into(), 0, nothing(), vec![], 0),
        ("more bytes", byte.clone(), 100, nothing(), vec![0; 100], 1),
        ("a format", byte.clone(), 100, format, vec![0; 100], 100),
        ("a sum", byte.clone(), 1, doubled("field.add"), vec![255], 1),
        ("a product", byte, 1, doubled("field.mul"), vec![255], 1),
        ("a coin", two.pow(64), 8, coin(8).0, coin(8).1, 8),
        ("a longer coin", two.pow(64), 8, coin(9).0, coin(9).1, 9),
    ];
    for (name, size, width, code, argument, least) in cases {
        let elements = Elements::new(size, width);
        let at = |limit| elements.run(code.clone(), &argument, limit);
        assert_eq!(at(least), Ok(vec![]), "{name}");
        if let Some(less) = least.checked_sub(1) {
            assert_eq!(at(less), Err(End::Refused(Refused::Limit)), "{name}");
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
        let elements = Elements(Units::new(vec![one]).expect("one unit"));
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
    types: |arguments| {
        let [size, width] = arguments else {
            return None;
        };
        Some(vec![Primitive {
            key: key("point"),
            size: size.clone(),
            width: usize::try_from(width).ok()?,
        }])
    },
    function: |_| None,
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
    let units = |one| Units::new(vec![one]).expect("one unit");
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
        let units = Units::new(uses).expect("two units");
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
    assert!(Value::ranked(&ty, 256_u16, LIMIT).is_ok());
    for rank in [257_u16, 258] {
        let none = Value::ranked(&ty, rank, LIMIT).expect_err("no element");
        assert!(matches!(none, End::Fault(_)), "{none:?}");
    }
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
    let one = |ty| Value::ranked(ty, 1_u8, LIMIT).expect("an element");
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

    let add = (ARITHMETIC.function)(b"field.add").expect("a function of the unit");
    let added = |left, right| {
        let sum = add(Call {
            naturals: &[],
            families: &[],
            arguments: vec![one(left), one(right)],
            limit: LIMIT,
        });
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
    let units = Units::new(vec![points, elements]).expect("two units");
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
