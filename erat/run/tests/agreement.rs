//! The interpreter against Lean's on the same runs. The world gives the answers of the case.

use erat_cases::file;
use erat_cases::runs::{Answer, Compared, FILES, LIMIT, RunCase, UseLine, deployments, told};
use erat_code::{Canonical, Resolved, decode};
use erat_run::{
    End, LIBRARY, Limit, Operation, Part, Program, Refused, Run, Unit, Units, Value, World,
};
use num_bigint::BigUint;
use std::collections::BTreeSet;

/// The answers that a case holds, each given where the case has the same question.
struct Told<'c>(Compared<'c>);

impl World for Told<'_> {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        let format = match &self.0.next(operation)?.answer {
            Answer::Given(format) => format.clone(),
            // Each byte of a hash is a natural of the reply.
            Answer::Hashed(_, bytes) => {
                let mut format = vec![];
                bytes
                    .iter()
                    .for_each(|byte| BigUint::from(*byte).write(&mut format));
                format
            }
        };
        told(operation, &format)
    }
}

/// Do something with each program of a file of cases and each of its runs.
fn each_run(file: &str, mut each: impl FnMut(&Program<'_>, &RunCase)) {
    for deployment in deployments(file) {
        let uses = deployment.uses.iter().map(UseLine::supplied);
        let units = uses
            .collect::<Result<_, _>>()
            .and_then(Units::new)
            .unwrap_or_else(|why| panic!("{}: refused: {why}", deployment.name));
        for program in &deployment.programs {
            let code: Resolved = decode(&program.bytes).expect("a program of the cases");
            let ours = Program::new(&code, &units)
                .unwrap_or_else(|why| panic!("{}: refused: {why}", program.name));
            program.runs.iter().for_each(|run| each(&ours, run));
        }
    }
}

/// Run each program of a file of cases on each of its runs.
fn agrees(file: &str) {
    each_run(file, |program, run| {
        let mut world = Told(Compared::new(run));
        let result = program.run(&mut world, &run.naturals, &run.argument_slices(), LIMIT);
        world.0.finish(&result);
    });
}

#[test]
fn the_forms_of_the_language_run_as_in_lean() {
    agrees("runs.txt");
}

#[test]
fn programs_that_ask_a_hash_run_as_in_lean() {
    agrees("hashes.txt");
}

#[test]
fn the_programs_of_schemes_run_as_in_lean() {
    agrees("schemes.txt");
}

#[test]
fn programs_over_a_field_run_as_in_lean() {
    agrees("fields.txt");
}

/// A limit refuses a run and changes nothing else: what cannot be made or known within it is taken
/// for no other answer. Where a run ends within a limit, it does so within each higher one.
#[test]
fn a_run_ends_as_in_lean_at_each_limit_or_is_refused() {
    let limits = [0, 1, 2, 3]
        .into_iter()
        .chain((2..=20).map(|power| 1 << power));
    let limits: Vec<usize> = limits.collect();
    let mut refused = 0;
    for file in ["runs.txt", "hashes.txt", "fields.txt"] {
        each_run(file, |program, run| {
            let mut ended = false;
            for limit in &limits {
                let (mut world, limit) = (Told(Compared::new(run)), Limit(*limit));
                let arguments = run.argument_slices();
                let result = program.run(&mut world, &run.naturals, &arguments, limit);
                if result == Err(End::Refused(Refused::Limit)) {
                    assert!(!ended, "{}: refused at {limit:?}", run.name);
                    refused += 1;
                } else {
                    world.0.finish(&result);
                    ended = true;
                }
            }
            assert!(ended, "{}: refused at every limit", run.name);
        });
    }
    assert!(refused > 0, "no run is refused");
}

/// The units that are computed here are those of Lean's library, each with the part and the meaning
/// that its record has there, and each is used in the cases.
#[test]
fn the_units_have_the_records_of_lean() {
    let line = |unit: &&Unit| {
        let part = match unit.part {
            Part::Transport => "transport",
            Part::Commitment => "commitment",
            Part::Protocol => "protocol",
        };
        let meaning = unit.meaning.expect("the digest of a meaning");
        format!("unit {} {} {part} {meaning}", unit.name, unit.version)
    };
    let ours: BTreeSet<String> = LIBRARY.iter().map(line).collect();
    let leans: BTreeSet<String> = file("units.txt").lines().map(String::from).collect();
    assert_eq!(ours, leans, "a unit is another than its record");

    let deployments = FILES.into_iter().flat_map(deployments);
    let uses = deployments.flat_map(|one| one.uses);
    let computed = |one: UseLine| Some(one.supplied().expect("a use").computed()?.name);
    let used: BTreeSet<&str> = uses.filter_map(computed).collect();
    for unit in LIBRARY {
        assert!(used.contains(unit.name), "{}: used in no case", unit.name);
    }
}
