//! The files of runs, whose lines `QuodSchemesTests.Support.RunCases` describes in Lean.

use crate::{file, unhex};
use erat_code::{Bytes, Key, KindDecl, OperationKey, UnitName, Vocabulary, decode};
use erat_run::{
    Declared, End, Function, LIBRARY, Limit, Operation, Part, Refused, Run, Unit, Units, Use,
    Value, read_value,
};
use num_bigint::BigUint;
use sha2::{Digest, Sha256};

/// The files of runs.
pub const FILES: [&str; 6] = [
    "fields.txt",
    "groups.txt",
    "digests.txt",
    "runs.txt",
    "hashes.txt",
    "schemes.txt",
];

/// The limit of a run of a case: Lean's meaning has none, and nothing in a case is above it.
pub const LIMIT: Limit = Limit(1 << 20);

/// Bytes as hexadecimal digits, and a dash for none.
pub fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".into();
    }
    crate::hex(bytes)
}

/// Bytes as a case names them: their number and the first eight bytes of their SHA-256.
pub fn brief(bytes: &[u8]) -> String {
    format!("{}:{}", bytes.len(), hex(&Sha256::digest(bytes)[..8]))
}

fn commas(text: &str) -> Vec<BigUint> {
    if text == "-" {
        return vec![];
    }
    let natural = |text: &str| text.parse().expect("a natural");
    text.split(',').map(natural).collect()
}

/// The line `use`: a use of a unit in a deployment.
pub struct UseLine {
    /// The key of the use.
    pub key: Key,
    /// The name of the unit.
    pub unit: Key,
    /// The version of the unit.
    pub version: BigUint,
    /// The arguments of the use.
    pub arguments: Vec<BigUint>,
    /// The name of the hash that computes the operations of the unit, if one does.
    pub hash: Option<Key>,
    /// What the unit declares there, as Lean says.
    pub declared: Vocabulary,
}

/// The units of some programs, and the programs.
pub struct Deployment {
    /// Its name in the file.
    pub name: String,
    /// Its units.
    pub uses: Vec<UseLine>,
    /// The kinds of messages that stand beside them.
    pub kinds: Vec<KindDecl>,
    /// The programs that are run with them.
    pub programs: Vec<ProgramCase>,
}

/// A program with its runs.
pub struct ProgramCase {
    /// Its name in the file.
    pub name: String,
    /// Its canonical bytes.
    pub bytes: Vec<u8>,
    /// Its digest, as hexadecimal digits.
    pub digest: String,
    /// Its runs.
    pub runs: Vec<RunCase>,
}

/// A run of a program in Lean.
pub struct RunCase {
    /// Its name in the file.
    pub name: String,
    /// The naturals that the program is given.
    pub naturals: Vec<BigUint>,
    /// The formats of the arguments.
    pub arguments: Vec<Vec<u8>>,
    /// What the run asked, in order.
    pub asked: Vec<Asked>,
    /// How the run ended, as the file says it.
    pub end: String,
}

/// An operation that the world answered.
pub struct Asked {
    /// Its name.
    pub operation: String,
    /// Its static values and its arguments, in brief.
    pub question: String,
    /// What it was answered.
    pub answer: Answer,
}

/// The answer to an operation.
pub enum Answer {
    /// The format of the reply.
    Given(Vec<u8>),
    /// The input of the hash, in brief, and its bytes.
    Hashed(String, Vec<u8>),
}

/// The key of a name.
pub fn key(text: &str) -> Key {
    Key(Bytes(text.as_bytes().to_vec()))
}

/// The deployments of a file of runs.
pub fn deployments(name: &str) -> Vec<Deployment> {
    let text = file(name);
    let mut found: Vec<Deployment> = vec![];
    for line in text.lines() {
        let words: Vec<&str> = line.split(' ').collect();
        match words.as_slice() {
            ["deployment", name] => found.push(Deployment {
                name: (*name).into(),
                uses: vec![],
                kinds: vec![],
                programs: vec![],
            }),
            ["use", name, unit, version, arguments, hash, declared] => {
                let stored = [&[0], &unhex(declared)[..]].concat();
                last(&mut found).uses.push(UseLine {
                    key: key(name),
                    unit: key(unit),
                    version: version.parse().expect("a version"),
                    arguments: commas(arguments),
                    hash: (*hash != "-").then(|| key(hash)),
                    declared: decode(&stored).expect("a vocabulary"),
                });
            }
            ["kind", declared] => {
                let stored = [&[0], &unhex(declared)[..]].concat();
                let kind = decode(&stored).expect("a kind of messages");
                last(&mut found).kinds.push(kind);
            }
            ["program", name] => last(&mut found).programs.push(ProgramCase {
                name: (*name).into(),
                bytes: vec![],
                digest: String::new(),
                runs: vec![],
            }),
            ["bytes", bytes] => last(&mut last(&mut found).programs).bytes = unhex(bytes),
            ["digest", digest] => {
                last(&mut last(&mut found).programs).digest = (*digest).into();
            }
            ["run", name] => last(&mut last(&mut found).programs).runs.push(RunCase {
                name: (*name).into(),
                naturals: vec![],
                arguments: vec![],
                asked: vec![],
                end: String::new(),
            }),
            words => read_run(
                last(&mut last(&mut last(&mut found).programs).runs),
                words,
                line,
            ),
        }
    }
    let runs = found
        .iter()
        .flat_map(|one| &one.programs)
        .flat_map(|one| &one.runs);
    let ended = runs.inspect(|run| assert!(!run.end.is_empty(), "{}: no end", run.name));
    assert!(ended.count() > 0, "{name}: no run");
    found
}

fn last<T>(items: &mut [T]) -> &mut T {
    items.last_mut().expect("a line that this one belongs to")
}

fn read_run(run: &mut RunCase, words: &[&str], line: &str) {
    assert!(
        run.end.is_empty(),
        "{}: a line after its end: {line}",
        run.name
    );
    let mut ask = |operation: &str, question: &str, answer| {
        run.asked.push(Asked {
            operation: operation.into(),
            question: question.into(),
            answer,
        });
    };
    match words {
        ["naturals", naturals] => run.naturals = commas(naturals),
        ["argument", bytes] => run.arguments.push(unhex(bytes)),
        ["asked", operation, question, reply] => {
            ask(operation, question, Answer::Given(unhex(reply)));
        }
        ["hashed", operation, question, input, output] => {
            let answer = Answer::Hashed((*input).into(), unhex(output));
            ask(operation, question, answer);
        }
        ["returned", _] | ["rejected" | "stopped"] => run.end = line.into(),
        _ => panic!("{}: no line of a run: {line}", run.name),
    }
}

/// What computes the tests' own functions.
pub static TESTS: Unit = Unit {
    name: "tests",
    version: 1,
    part: Part::Protocol,
    meaning: None,
    types: |_, _| Some(vec![]),
    function: |_, name| {
        let found: Function = match name {
            b"flag.read" => |call| match call.arguments.as_slice() {
                [Value::Bool(payload), Value::Tuple(_)] => Ok(Value::Bool(*payload)),
                _ => Err(End::Fault("the arguments of a function of the tests")),
            },
            b"count.next" => |call| match call.arguments.as_slice() {
                [Value::Nat(count)] => Value::natural(&**count + 1_u8, call.limit),
                _ => Err(End::Fault("the arguments of a function of the tests")),
            },
            b"cell.read" => |call| match call.arguments.as_slice() {
                [payload, Value::Tuple(_)] => Ok(payload.clone()),
                _ => Err(End::Fault("the arguments of a function of the tests")),
            },
            _ => return None,
        };
        Some(found)
    },
};

impl Deployment {
    /// The units that its programs are run with.
    pub fn units(&self) -> Result<Units, Refused> {
        let uses = self.uses.iter().map(UseLine::supplied);
        Units::new(self.kinds.clone(), uses.collect::<Result<_, _>>()?)
    }
}

impl UseLine {
    /// The first use of a unit at its version 1 in a file.
    pub fn first(file: &str, unit: &str) -> Self {
        Self::first_at(file, unit, 1)
    }

    /// The first use of a unit at a version in a file.
    pub fn first_at(file: &str, unit: &str, version: u32) -> Self {
        let mut uses = deployments(file).into_iter().flat_map(|one| one.uses);
        let found = uses.find(|one| one.unit == key(unit) && one.version == version.into());
        found.unwrap_or_else(|| panic!("{file}: no use of {unit} {version}"))
    }

    /// The use, of a unit of the library or of the tests.
    pub fn supplied(&self) -> Result<Use, Refused> {
        let units = [&LIBRARY[..], &[&TESTS]].concat();
        let unit = UnitName {
            key: self.unit.clone(),
            version: self.version.clone(),
        };
        let (key, arguments) = (self.key.clone(), self.arguments.clone());
        let declared = Declared::alone(self.declared.clone());
        Use::new(&units, key, unit, arguments, declared)
    }
}

impl RunCase {
    /// The formats of the arguments, as a program takes them.
    pub fn argument_slices(&self) -> Vec<&[u8]> {
        self.arguments.iter().map(Vec::as_slice).collect()
    }
}

/// The end of a run as a case says it.
pub fn end_of(result: &Run<Vec<u8>>) -> String {
    match result {
        Ok(bytes) => format!("returned {}", hex(bytes)),
        Err(end) => end.to_string(),
    }
}

fn operation_name(key: &OperationKey) -> String {
    let text = |key: &Key| String::from_utf8(key.0.0.clone()).expect("a name that is text");
    match key {
        OperationKey::Declared { key } => text(key),
        OperationKey::OfKind { kind, operation } => {
            format!("{}.{operation:?}", text(kind)).to_lowercase()
        }
    }
}

/// What an operation asks: its static values and its arguments.
fn question(operation: &Operation<'_>) -> Run<Vec<u8>> {
    Ok([
        operation.static_bytes()?,
        operation.argument_pieces()?.concat(),
    ]
    .concat())
}

/// The reply to an operation that a case tells as the format of the reply.
pub fn told(operation: &Operation<'_>, format: &[u8]) -> Run<Value> {
    let reply = read_value(&operation.reply()?, format, operation.limit())?;
    let (value, left) = reply.expect("a reply of its type");
    assert!(left.is_empty(), "bytes after a reply: {}", hex(format));
    Ok(value)
}

/// The operations that a run asked, compared with those of its case one by one.
pub struct Compared<'c> {
    /// The run of the case.
    pub run: &'c RunCase,
    /// How many operations were compared.
    pub next: usize,
}

impl<'c> Compared<'c> {
    /// A comparison with a run of a case, from its first operation.
    pub fn new(run: &'c RunCase) -> Self {
        Self { run, next: 0 }
    }

    /// The operation of the case that this one is to be, by its name and its question.
    pub fn next(&mut self, operation: &Operation<'_>) -> Run<&'c Asked> {
        let (name, at) = (&self.run.name, self.next);
        let ours = operation_name(operation.key);
        let question = question(operation)?;
        let Some(asked) = self.run.asked.get(at) else {
            panic!("{name}: Lean asks {at} operations, and one more is asked here: {ours}");
        };
        assert_eq!(ours, asked.operation, "{name}: operation {at}");
        assert_eq!(
            brief(&question),
            asked.question,
            "{name}: operation {at}, {ours}, is asked at {}",
            hex(&question)
        );
        self.next += 1;
        Ok(asked)
    }

    /// Compare the end of the run, before which every operation is to be asked.
    pub fn finish(&self, result: &Run<Vec<u8>>) {
        let name = &self.run.name;
        assert_eq!(end_of(result), self.run.end, "{name}: the end");
        assert_eq!(
            self.next,
            self.run.asked.len(),
            "{name}: the operations asked"
        );
    }
}
