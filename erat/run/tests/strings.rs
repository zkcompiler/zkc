//! Strings of a run that share a buffer: each says what it says, whatever is put behind it, and a
//! line that goes on is not copied.

use erat_cases::build::{called, compute, doing, empty, program, run, sending, tuple};
use erat_cases::runs::LIMIT;
use erat_code::{Bytes, Expression, Statement, Ty};
use erat_run::{Operation, Program, Run, Units, Value, World};

/// The statement that computes the string of some bytes.
fn string(bytes: &[u8]) -> Statement {
    let value = Bytes(bytes.to_vec());
    compute(Ty::Bytes, Expression::Bytes { value })
}

/// The statement that joins the strings at two positions.
fn joined(left: u8, right: u8) -> Statement {
    let value = called("bytes.concat", vec![], vec![], &[left, right]);
    compute(Ty::Bytes, value)
}

/// Every program that joins strings three times, each time any two of those that it has, beginning
/// with two and one of no byte. At its end each string is what it was when it was made.
#[test]
fn a_string_says_the_same_whatever_is_put_behind_it() {
    let given: [&[u8]; 3] = [b"ab", b"", b"c"];
    for choice in 0_usize..9 * 16 * 25 {
        let pairs = [choice % 9, choice / 9 % 16, choice / 144];
        let mut statements: Vec<Statement> = given.map(string).into();
        let mut strings: Vec<Vec<u8>> = given.map(<[u8]>::to_vec).into();
        for (step, pair) in pairs.into_iter().enumerate() {
            let held = 3 + step;
            let (left, right) = (pair % held, pair / held);
            strings.push([&*strings[left], &*strings[right]].concat());
            let nearest = |place: usize| u8::try_from(held - 1 - place).expect("a position");
            statements.push(joined(nearest(left), nearest(right)));
        }
        let ty = Ty::Tuple {
            items: vec![Ty::Bytes; 6],
        };
        statements.push(compute(ty.clone(), tuple(&[5, 4, 3, 2, 1, 0])));
        let mut code = program(empty(), 0, statements);
        code.code.signature.result = ty;
        let mut format = vec![];
        for string in &strings {
            format.push(u8::try_from(string.len()).expect("a short string"));
            format.extend(string);
        }
        assert_eq!(run(&code, &[], &[&[]], LIMIT), Ok(format), "{pairs:?}");
    }
}

/// A world that writes down where each string that it is asked at begins, and holds the string.
struct Beginnings(Vec<Value>, Vec<*const u8>);

impl World for Beginnings {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        for string in operation.argument_strings()? {
            self.1.push(string.bytes().as_ptr());
        }
        self.0.extend(operation.arguments.iter().cloned());
        Ok(Value::tuple(vec![]))
    }
}

/// The line of a proof has the whole claim in it and goes on with each message. If it were copied
/// for that, the copies would be much of what a run does where a claim is long and has many
/// messages behind it. It moves where its buffer has no room left, which is as often as its length
/// doubles, though the program and the world hold every line.
#[test]
fn a_line_that_goes_on_is_not_copied() {
    let mut statements = vec![string(&[7; 1024]), sending(Ty::Bytes)];
    for _ in 0..64 {
        // The line is behind the reply, and behind the message then.
        statements.extend([string(&[8; 16]), joined(2, 0), sending(Ty::Bytes)]);
    }
    let code = doing(Ty::Bool, 0, statements);
    let units = Units::new(vec![], vec![]).expect("no unit");
    let program = Program::new(&code, &units).expect("a program of the core");
    let mut world = Beginnings(vec![], vec![]);
    let ran = program.run(&mut world, &[], &[&[0]], LIMIT);
    assert_eq!((ran, world.1.len()), (Ok(vec![]), 65));
    let moved = world.1.windows(2).filter(|pair| pair[0] != pair[1]);
    assert!(moved.count() <= 2);
}
