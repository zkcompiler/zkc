//! Sequences where the cases do not reach: a written type of an item that speaks of the position of
//! the item, in each way that there is, and what is done with sequences of naturals on both sides
//! of 256, which a run holds in two ways.

use erat_cases::build::{
    byte_string, called, compute, constant, empty, literal, natural, positions, program, rows, run,
    run_with, size, tuple,
};
use erat_cases::runs::{LIMIT, UseLine, key};
use erat_code::{
    Atom, Expression, FamilySignature, NatExpr, Resolved, Size, Statement, StaticArgs, Ty,
    TypeClass, encode,
};
use erat_run::{End, Limit, Refused, Run, Units, Value};
use num_bigint::BigUint;

fn zero() -> Size {
    size(vec![])
}

fn index(depth: u8) -> Atom {
    Atom::Index {
        depth: depth.into(),
    }
}

/// A public natural in scope, times a number.
fn times(coefficient: u64, atom: Atom) -> Size {
    size(vec![(coefficient, vec![atom], zero())])
}

fn sum(body: Size, count: Size) -> Atom {
    Atom::Sum { body, count }
}

/// The naturals that are at most a size.
fn at_most(mut most: Size) -> Ty {
    most.terms.extend(literal(1).terms);
    Ty::Bounded { bound: most }
}

/// The program that gives its argument back, which is three items of a written type. It binds one
/// family, that of the naturals that are at most its argument.
fn three_of(item: Ty) -> Resolved {
    let mut code = program(rows(item, 3), 0, vec![]);
    code.code.header.families = vec![FamilySignature {
        arity: 1_u8.into(),
        bound: TypeClass::Data,
    }];
    code.families = vec![at_most(times(1, index(0)))];
    code
}

/// The type of an item is read at its own position, wherever in it the position is spoken of: what
/// is an argument by the types at the three positions is taken, and what is one by the type at the
/// first alone is not, nor the other way round.
#[test]
fn the_type_of_an_item_is_that_at_its_position() {
    let first = || times(1, index(0));
    let last = || times(1, index(1));
    let pair = |ty| Ty::Tuple {
        items: vec![Ty::Bool, ty],
    };
    let either = |ty| Ty::Variant {
        cases: vec![Ty::Bool, ty],
    };
    let below = |bound| Ty::Bounded { bound };
    let table = Atom::Select {
        values: [1_u8, 5, 9].map(BigUint::from).into(),
        position: first(),
    };
    let family = Ty::Parameter {
        position: 0_u8.into(),
        arguments: vec![first()],
    };
    let ways: [(&str, Ty, &[u8], &[u8]); 14] = [
        ("the items before", at_most(first()), &[0, 1, 2], &[0, 2, 2]),
        ("the items after", at_most(last()), &[2, 1, 0], &[2, 2, 0]),
        (
            "the items before, from an item of an item",
            rows(at_most(times(1, index(2))), 1),
            &[0, 1, 2],
            &[0, 2, 2],
        ),
        (
            "the items after, from an item of an item",
            rows(at_most(times(1, index(3))), 1),
            &[2, 1, 0],
            &[2, 2, 0],
        ),
        (
            "the items before an item of an item",
            rows(at_most(first()), 2),
            &[0, 1, 0, 1, 0, 1],
            &[0, 1, 1, 0, 0, 1],
        ),
        (
            "a length",
            Ty::Sequence {
                item: Box::new(Ty::Bool),
                length: first(),
            },
            &[1, 1, 1],
            &[1, 1],
        ),
        (
            "a tuple",
            pair(at_most(first())),
            &[1, 0, 1, 1, 1, 2],
            &[1, 0, 1, 2, 1, 2],
        ),
        (
            "a variant",
            either(at_most(first())),
            &[1, 0, 1, 1, 1, 2],
            &[1, 0, 1, 2, 1, 2],
        ),
        ("the argument of a family", family, &[0, 1, 2], &[0, 2, 2]),
        (
            "an exponent",
            below(size(vec![(1, vec![], first())])),
            &[0, 1, 3],
            &[0, 2, 3],
        ),
        (
            "the place in a table",
            below(times(1, table)),
            &[0, 4, 8],
            &[0, 5, 8],
        ),
        (
            "the count of a sum",
            at_most(times(1, sum(literal(1), first()))),
            &[0, 1, 2],
            &[0, 2, 2],
        ),
        (
            "the items before, from the body of a sum",
            at_most(times(1, sum(times(1, index(1)), literal(2)))),
            &[0, 2, 4],
            &[0, 3, 4],
        ),
        (
            "the items after, from the body of a sum",
            at_most(times(1, sum(times(1, index(2)), literal(2)))),
            &[4, 2, 0],
            &[4, 3, 0],
        ),
    ];
    for (name, item, taken, refused) in ways {
        let code = three_of(item);
        assert_eq!(
            run(&code, &[], &[taken], LIMIT),
            Ok(taken.to_vec()),
            "{name}"
        );
        let result = run(&code, &[], &[refused], LIMIT);
        assert_eq!(result, Err(End::Refused(Refused::Argument(0))), "{name}");
    }
}

/// The handles of a sequence are of the kinds at their own positions too, by the naturals and by
/// the types of the kinds.
#[test]
fn a_handle_in_a_sequence_is_of_the_kind_at_its_position() {
    let named = |naturals: Vec<Size>, types: Vec<Ty>| {
        let kind = key("flag");
        let ty = Ty::Handle {
            kind: kind.clone(),
            naturals: naturals.clone(),
            types: types.clone(),
        };
        let statics = StaticArgs {
            naturals,
            families: types,
        };
        let name = 0_u8.into();
        (
            ty,
            Expression::NamedHandle {
                kind,
                statics,
                name,
            },
        )
    };
    let first = || times(1, index(0));
    let by_natural = |size| named(vec![size], vec![]);
    let by_type = |size| named(vec![], vec![at_most(size)]);
    for (item, at) in [
        (
            by_natural(first()).0,
            &by_natural as &dyn Fn(Size) -> (Ty, Expression),
        ),
        (by_type(first()).0, &by_type),
    ] {
        let zero = NatExpr::Literal { value: 0_u8.into() };
        let zero = compute(Ty::Nat, Expression::Natural { value: zero });
        let handles = [0, 1].map(|place| {
            let (ty, handle) = at(literal(place));
            [zero.clone(), compute(ty, handle)]
        });
        // In scope are the second handle, a natural, the first handle, a natural and the argument.
        for (items, taken) in [([2_u8, 0], true), ([0, 2], false)] {
            let value = Expression::Sequence {
                items: items.map(BigUint::from).into(),
            };
            let ty = rows(item.clone(), 2);
            let mut statements = handles.concat();
            statements.push(compute(ty.clone(), value));
            let mut code = program(Ty::Bool, 0, statements);
            code.code.signature.result = ty;
            let expected = if taken {
                Ok(vec![])
            } else {
                Err(End::Fault("a value of another type"))
            };
            assert_eq!(run(&code, &[], &[&[1]], LIMIT), expected, "{item:?}");
        }
    }
}

/// The format of some naturals.
fn format(values: &[u16]) -> Vec<u8> {
    let digits = |value: &u16| encode(&BigUint::from(*value)).split_off(1);
    values.iter().flat_map(digits).collect()
}

/// What a program does with two sequences of two naturals, a position and a natural: it puts the
/// natural at that place of the first, appends the second to what this gives, and compares what it
/// gives with the second. It gives all of these with the sequences that it was given.
fn changed_and_joined() -> Resolved {
    let row = |length| rows(Ty::Nat, length);
    let place = Ty::Bounded { bound: literal(2) };
    let parameters = vec![row(2), row(2), place, Ty::Nat];
    let statements: Vec<Statement> = vec![
        // In scope are the natural, the position, the second sequence and the first.
        compute(
            row(2),
            called(
                "sequence.update",
                vec![literal(2)],
                vec![Ty::Nat],
                &[3, 1, 0],
            ),
        ),
        compute(
            row(4),
            called(
                "sequence.append",
                vec![literal(2); 2],
                vec![Ty::Nat],
                &[0, 3],
            ),
        ),
        compute(Ty::Bool, called("data.eq", vec![], vec![row(2)], &[1, 4])),
        compute(
            Ty::Nat,
            called("sequence.item", vec![literal(2)], vec![Ty::Nat], &[2, 4]),
        ),
        // Before these are the item, whether they are one, the joined and the changed sequence.
        compute(all_given(), tuple(&[3, 2, 1, 0, 7, 6])),
    ];
    let mut code = program(Ty::Bool, 0, statements);
    code.code.signature.parameters = parameters;
    code.code.signature.result = all_given();
    code
}

fn tuple_of(items: Vec<Ty>) -> Ty {
    Ty::Tuple { items }
}

/// The type of what [`changed_and_joined`] gives.
fn all_given() -> Ty {
    let row = |length| rows(Ty::Nat, length);
    Ty::Tuple {
        items: vec![row(2), row(4), Ty::Bool, Ty::Nat, row(2), row(2)],
    }
}

/// Naturals below 256 and others may stand in a sequence, and one may be put in the place of the
/// other. What is done with such sequences is what is done with lists, and a sequence that others
/// hold is not changed.
#[test]
fn a_sequence_is_a_list_of_its_items() {
    let code = changed_and_joined();
    let values = [5, 200, 300];
    let pairs = || {
        values
            .iter()
            .flat_map(|left| values.map(|right| [*left, right]))
    };
    for (first, second) in pairs().flat_map(|first| pairs().map(move |second| (first, second))) {
        for (place, fresh) in [0_u8, 1]
            .iter()
            .flat_map(|at| values.map(|fresh| (*at, fresh)))
        {
            let arguments = [
                format(&first),
                format(&second),
                vec![place],
                format(&[fresh]),
            ];
            let mut changed = first;
            changed[usize::from(place)] = fresh;
            let expected = [
                format(&changed),
                format(&[changed, second].concat()),
                vec![u8::from(changed == second)],
                format(&[fresh]),
                format(&first),
                format(&second),
            ];
            let arguments: Vec<&[u8]> = arguments.iter().map(Vec::as_slice).collect();
            let result = run(&code, &[], &arguments, LIMIT);
            assert_eq!(
                result,
                Ok(expected.concat()),
                "{first:?} {second:?} {place} {fresh}"
            );
        }
    }
}

/// What is done with a sequence of naturals below 256 rests on its items alone, also where an
/// update has put one of them in the place of a greater natural: the slot of a seed gives its
/// bytes, and it has the format of bytes. The check of code takes no such slot.
#[test]
fn a_slot_is_read_however_it_is_held() {
    let line = UseLine::first("schemes.txt", "transport");
    let functions = line.declared.functions.clone();
    let units = Units::new(vec![], vec![line.supplied().expect("the unit of the line")]);
    let units = units.expect("one unit");
    let slot = rows(Ty::Nat, 2);
    let read = Ty::Variant {
        cases: vec![empty(), tuple_of(vec![Ty::Bytes, Ty::Nat])],
    };
    let given = tuple_of(vec![read.clone(), byte_string(literal(2))]);
    let seed = Expression::Sequence {
        items: positions(&[0]),
    };
    let statements = vec![
        // In scope are the natural, the position and the slot.
        compute(
            slot.clone(),
            called(
                "sequence.update",
                vec![literal(2)],
                vec![Ty::Nat],
                &[2, 1, 0],
            ),
        ),
        compute(rows(slot.clone(), 1), seed),
        natural(*constant(0_u8)),
        compute(read, called("seed.slot", vec![], vec![], &[1, 0])),
        compute(given.clone(), tuple(&[0, 3])),
    ];
    let mut code = program(Ty::Bool, 0, statements);
    code.code.header.vocabulary.functions = functions;
    code.code.signature.parameters = vec![slot, Ty::Bounded { bound: literal(2) }, Ty::Nat];
    code.code.signature.result = given;
    let read = |slot: [u16; 2], place, fresh| {
        let arguments = [format(&slot), vec![place], format(&[fresh])];
        let arguments: Vec<&[u8]> = arguments.iter().map(Vec::as_slice).collect();
        run_with(&units, &code, &[], &arguments, LIMIT)
    };
    // The second case of a variant, two bytes with their number, the next position, two bytes.
    let bytes = Ok(vec![1, 2, 5, 7, 1, 5, 7]);
    assert_eq!(read([5, 200], 1, 7), bytes);
    assert_eq!(read([5, 300], 1, 7), bytes);
    assert_eq!(read([300, 7], 0, 5), bytes);
    let fault = Err(End::Fault("a byte that is none"));
    assert_eq!(read([5, 300], 0, 7), fault);
    assert_eq!(read([5, 200], 1, 256), fault);
}

/// A sequence that a world makes of bytes is within the limit that it is made with.
#[test]
fn a_sequence_of_bytes_above_the_limit_is_refused() {
    let made = |count| Value::byte_sequence(vec![7; count], Limit(3)).map(|_| ());
    let refused: Run<()> = Err(End::Refused(Refused::Limit));
    assert_eq!([made(3), made(4)], [Ok(()), refused]);
}
