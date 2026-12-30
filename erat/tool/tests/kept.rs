//! What a world keeps of the questions of a run: it answers as if it kept nothing, and no byte of a
//! line that goes on is hashed twice.

use erat::{Deployment, Hash, Hashing, ProverWorld, System, Use, World, hash_named};
use erat_cases::build::{
    byte_string, called, compute, doing, empty, literal, parameter, positions, size,
};
use erat_cases::runs::{LIMIT, key};
use erat_code::{
    Bytes, Expression, OperationDecl, OperationKey, OperationStatics, Resolved, Statement,
    StaticArgs, Ty, UnitName, Vocabulary,
};
use erat_run::{Declared, Operation, Run, Value, write_value};
use std::cell::Cell;

/// An operation on some strings, whose reply has as many bytes as its one natural says.
fn declared(name: &str, strings: usize) -> OperationDecl {
    OperationDecl {
        key: OperationKey::Declared { key: key(name) },
        statics: OperationStatics {
            naturals: 1_u8.into(),
            types: vec![],
        },
        parameters: vec![Ty::Bytes; strings],
        reply: byte_string(size(vec![(1, vec![parameter(0)], literal(0))])),
    }
}

/// The operations of these tests: two on a line, one on two strings and one on none.
fn vocabulary() -> Vocabulary {
    let operations = [("line", 1), ("other", 1), ("pair", 2), ("none", 0)];
    Vocabulary {
        types: vec![],
        functions: vec![],
        operations: operations
            .map(|(name, strings)| declared(name, strings))
            .into(),
        kinds: vec![],
    }
}

/// The deployment of one unit with these operations and a hash.
fn deployment(hash: &'static Hash) -> Deployment {
    let unit = UnitName {
        key: key("kept"),
        version: 1_u8.into(),
    };
    let declared = Declared::alone(vocabulary());
    let unit = erat_run::Use::new(&[], key("kept"), unit, vec![], declared);
    let one = Use {
        unit: unit.expect("a unit that computes nothing"),
        hash: Some(hash),
    };
    Deployment::new(vec![], vec![one]).expect("a deployment of one unit")
}

/// The statement that computes the string of some bytes.
fn string(bytes: &[u8]) -> Statement {
    let value = Bytes(bytes.to_vec());
    compute(Ty::Bytes, Expression::Bytes { value })
}

/// The statement that asks an operation for so many bytes at the strings at some positions.
fn asking(name: &str, count: u64, strings: &[u8]) -> Statement {
    Statement::Op {
        r#type: byte_string(literal(count)),
        key: OperationKey::Declared { key: key(name) },
        statics: StaticArgs {
            naturals: vec![literal(count)],
            families: vec![],
        },
        arguments: positions(strings),
    }
}

/// The program that does something with these operations.
fn using(statements: Vec<Statement>) -> Resolved {
    let mut code = doing(empty(), 0, statements);
    code.code.header.vocabulary = vocabulary();
    let keys = vocabulary().operations.into_iter().map(|one| one.key);
    code.code.signature.interface.keys = keys.collect();
    code
}

/// A world that is asked all questions of a run, beside a new one for each question.
struct Beside<'a> {
    deployment: &'a Deployment,
    world: World<'a>,
    asked: usize,
}

impl erat_run::World for Beside<'_> {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        let reply = operation.reply()?;
        let ours = self.world.answer(operation)?;
        let alone = World::new(self.deployment).answer(operation)?;
        let [ours_format, alone] = [&ours, &alone].map(|value| write_value(&reply, value, LIMIT));
        assert_eq!(ours_format?, alone?, "question {}", self.asked);
        self.asked += 1;
        Ok(ours)
    }
}

/// What a world answers does not say what it was asked before. Each of these questions comes after
/// each other one: a line at each length around the end of a piece, that line with another byte in
/// each piece of it, and the operations that take another number of strings.
#[test]
fn a_world_answers_as_a_new_one_does() {
    let line: Vec<u8> = (0..=250).cycle().take(400).collect();
    let line = &*line;
    let mut strings: Vec<Vec<u8>> = [0, 1, 126, 127, 128, 253, 254, 255, 400]
        .map(|length| line[..length].to_vec())
        .into();
    for place in [0, 126, 127, 253, 254, 399] {
        let mut other = line.to_vec();
        other[place] ^= 1;
        strings.push(other);
    }
    let mut questions: Vec<(&str, u64, Vec<&[u8]>)> = vec![("none", 32, vec![])];
    for string in &strings {
        questions.push(("line", 32, vec![string]));
    }
    questions.extend([
        ("line", 33, vec![line]),
        ("other", 32, vec![line]),
        ("pair", 32, vec![line, line]),
        ("pair", 32, vec![line, &line[..127]]),
        ("pair", 32, vec![&line[..127], line]),
    ]);
    let mut statements = vec![];
    for one in &questions {
        for next in &questions {
            for (name, count, strings) in [one, next] {
                statements.extend(strings.iter().map(|bytes| string(bytes)));
                let nearest: &[u8] = [&[][..], &[0], &[1, 0]][strings.len()];
                statements.push(asking(name, *count, nearest));
            }
        }
    }
    let code = using(statements);
    let deployment = deployment(hash_named(&key("sha2-256.mgf1")).expect("a known hash"));
    let program = deployment.program(&code).expect("a program of the unit");
    let mut world = Beside {
        deployment: &deployment,
        world: World::new(&deployment),
        asked: 0,
    };
    let ran = program.run(&mut world, &[], &[&[]], LIMIT);
    let all = 2 * questions.len() * questions.len();
    assert_eq!((ran, world.asked), (Ok(vec![]), all));
}

thread_local! {
    /// How many bytes the hash of this test went through.
    static TAKEN: Cell<usize> = const { Cell::new(0) };
}

/// A hash that counts what it goes through.
#[derive(Debug)]
struct Counting;

impl Hashing for Counting {
    fn take(&mut self, bytes: &[u8]) {
        TAKEN.set(TAKEN.get() + bytes.len());
    }

    fn give(&self, count: usize) -> Vec<u8> {
        vec![0; count]
    }

    fn copied(&self) -> Box<dyn Hashing> {
        Box::new(Self)
    }
}

/// Two operations are asked by turns at a line that goes on. Each hashes the line once: at a
/// question there are the pieces that came since, what is behind them, which is less than a piece,
/// and the static values.
#[test]
fn a_line_that_goes_on_is_hashed_once() {
    static COUNTED: Hash = Hash {
        name: "counted",
        most: 1 << 37,
        start: || Box::new(Counting),
    };
    let mut statements = vec![string(&[7; 10_000])];
    for _ in 0..50 {
        // The line is behind the message, and then behind the replies.
        let joined = called("bytes.concat", vec![], vec![], &[1, 0]);
        statements.extend([
            string(&[8; 20]),
            compute(Ty::Bytes, joined),
            asking("line", 32, &[0]),
            asking("other", 32, &[1]),
            // The line is the nearest string again.
            compute(Ty::Bytes, called("bytes.concat", vec![], vec![], &[2, 3])),
        ]);
    }
    let code = using(statements);
    let deployment = deployment(&COUNTED);
    let program = deployment.program(&code).expect("a program of the unit");
    let pieces = 128 * ((10_000 + 50 * 40) / 127);
    let random = &mut System;
    let worlds: [&mut dyn erat_run::World; 2] = [
        &mut World::new(&deployment),
        &mut ProverWorld::new(&deployment, random),
    ];
    for world in worlds {
        TAKEN.set(0);
        assert_eq!(program.run(world, &[], &[&[]], LIMIT), Ok(vec![]));
        assert!(TAKEN.get() <= 2 * (pieces + 50 * 140), "{}", TAKEN.get());
    }
}
