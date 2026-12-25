//! The files of runs that Lean writes (`QuodSchemesTests.Support.RunCases`), read as they are.

// Each test program uses a part of what is here.
#![allow(dead_code)]

use erat_code::{Bytes, Key, OperationKey, Vocabulary, decode};
use erat_run::{Call, End, LIBRARY, Operation, Run, Unit, Use, Value, unit_named};
use num_bigint::BigUint;
use sha2::{Digest, Sha256};
use std::path::PathBuf;

pub const FILES: [&str; 3] = ["runs.txt", "hashes.txt", "schemes.txt"];

/// What a run may make: nothing in a case is near it.
pub const LIMIT: usize = 1 << 20;

pub fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".into();
    }
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

pub fn unhex(text: &str) -> Vec<u8> {
    if text == "-" {
        return vec![];
    }
    assert!(text.len().is_multiple_of(2), "half a byte in {text}");
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).expect("two hexadecimal digits"))
        .collect()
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

/// The line `use`: a unit of a deployment.
pub struct UseLine {
    pub key: Key,
    pub unit: String,
    pub version: BigUint,
    pub arguments: Vec<BigUint>,
    pub hash: Option<String>,
    /// What the unit declares at its arguments, as Lean says.
    pub declared: Vocabulary,
}

pub struct Deployment {
    pub name: String,
    pub uses: Vec<UseLine>,
    pub programs: Vec<ProgramCase>,
}

pub struct ProgramCase {
    pub name: String,
    pub bytes: Vec<u8>,
    pub runs: Vec<RunCase>,
}

pub struct RunCase {
    pub name: String,
    pub naturals: Vec<BigUint>,
    pub arguments: Vec<Vec<u8>>,
    pub asked: Vec<Asked>,
    pub end: String,
}

/// An operation that the world answered.
pub struct Asked {
    pub operation: String,
    pub question: String,
    pub answer: Answer,
}

pub enum Answer {
    /// The format of the reply.
    Given(Vec<u8>),
    /// The input of the hash, in brief, and its bytes.
    Hashed(String, Vec<u8>),
}

pub fn key(text: &str) -> Key {
    Key(Bytes(text.as_bytes().to_vec()))
}

pub fn deployments(file: &str) -> Vec<Deployment> {
    let path: PathBuf = [env!("CARGO_MANIFEST_DIR"), "..", "cases", file]
        .iter()
        .collect();
    let text =
        std::fs::read_to_string(&path).unwrap_or_else(|why| panic!("{}: {why}", path.display()));
    let mut found: Vec<Deployment> = vec![];
    for line in text.lines() {
        let words: Vec<&str> = line.split(' ').collect();
        match words.as_slice() {
            ["deployment", name] => found.push(Deployment {
                name: (*name).into(),
                uses: vec![],
                programs: vec![],
            }),
            ["use", name, unit, version, arguments, hash, declared] => {
                let mut stored = vec![0];
                stored.extend(unhex(declared));
                last(&mut found).uses.push(UseLine {
                    key: key(name),
                    unit: (*unit).into(),
                    version: version.parse().expect("a version"),
                    arguments: commas(arguments),
                    hash: (*hash != "-").then(|| (*hash).into()),
                    declared: decode(&stored).expect("a vocabulary"),
                });
            }
            ["program", name] => last(&mut found).programs.push(ProgramCase {
                name: (*name).into(),
                bytes: vec![],
                runs: vec![],
            }),
            ["bytes", bytes] => last(&mut last(&mut found).programs).bytes = unhex(bytes),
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
    assert!(ended.count() > 0, "{file}: no run");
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

/// The unit of the tests' own functions, whose declarations are those that the case holds.
pub static TESTS: Unit = Unit {
    name: "tests",
    version: 1,
    declarations: |_| None,
    apply: tests,
};

/// A unit of hashes alone.
pub static HASHES: Unit = Unit {
    name: "hashes",
    version: 3,
    declarations: |_| None,
    apply: |_, _| Err(End::Fault("a function of a unit that has none")),
};

fn tests(name: &[u8], call: Call<'_>) -> Run<Value> {
    match (name, call.arguments.as_slice()) {
        (b"flag.read", [Value::Bool(payload), Value::Tuple(_)]) => Ok(Value::Bool(*payload)),
        (b"count.next", [Value::Nat(count)]) => Ok(Value::Nat(count + 1_u8)),
        _ => Err(End::Fault("no function of the tests")),
    }
}

impl UseLine {
    /// The unit at its arguments: of the library as it is here, and of the tests as the case says.
    pub fn supplied(&self) -> Use {
        let unit = match self.unit.as_str() {
            "tests" => &TESTS,
            "hashes" => &HASHES,
            name => {
                let unit = unit_named(&LIBRARY, &key(name), &self.version);
                let used = unit.and_then(|unit| unit.at(&self.arguments));
                return used.unwrap_or_else(|why| panic!("{name}: {why}"));
            }
        };
        assert_eq!(self.version, unit.version.into());
        Use {
            unit,
            declared: self.declared.clone(),
        }
    }
}

impl RunCase {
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

pub fn operation_name(key: &OperationKey) -> String {
    let text = |key: &Key| String::from_utf8(key.0.0.clone()).expect("a name that is text");
    match key {
        OperationKey::Declared { key } => text(key),
        OperationKey::OfKind { kind, operation } => {
            format!("{}.{operation:?}", text(kind)).to_lowercase()
        }
    }
}

/// What an operation asks: its static values and its arguments.
pub fn question(operation: &Operation<'_>) -> Run<Vec<u8>> {
    let mut out = vec![];
    operation.write_statics(&mut out)?;
    operation.write_arguments(&mut out)?;
    Ok(out)
}

/// The operations that a run asked, compared with those of its case one by one.
pub struct Compared<'c> {
    pub run: &'c RunCase,
    pub next: usize,
}

impl<'c> Compared<'c> {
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
