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
        let used = |one: &UseLine| one.supplied(&deployment.capacity);
        let uses = deployment.uses.iter().map(used).collect();
        let units =
            Units::new(uses).unwrap_or_else(|why| panic!("{}: refused: {why}", deployment.name));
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

/// The units here whose meaning is known are those of Lean's library, each with the part, the
/// number of functions that it leaves open and the meaning that its record has there.
#[test]
fn the_units_have_the_records_of_lean() {
    let line = |unit: &&Unit| {
        let part = match unit.part {
            Part::Transport => "transport",
            Part::Commitment => "commitment",
            Part::Protocol => "protocol",
        };
        let (name, version, opens) = (unit.name, unit.version, unit.opens);
        let meaning = unit.meaning?;
        Some(format!("unit {name} {version} {part} {opens} {meaning}"))
    };
    let ours: BTreeSet<String> = LIBRARY.iter().filter_map(line).collect();
    let leans: BTreeSet<String> = file("units.txt").lines().map(String::from).collect();
    assert_eq!(
        ours, leans,
        "a unit has another meaning, or a record that is not here"
    );
}

/// A unit of the library declares at a use what Lean's record of the unit does.
#[test]
fn the_units_declare_what_they_do_in_lean() {
    let mut compared = vec![];
    for deployment in FILES.into_iter().flat_map(deployments) {
        for one in &deployment.uses {
            if !["tests", "hashes"].contains(&one.unit.as_str()) {
                let ours = one.supplied(&deployment.capacity);
                assert_eq!(ours.declared.name, one.under, "{}", one.unit);
                let declared = &ours.declared.vocabulary;
                assert_eq!(*declared, one.declared, "{}", one.unit);
                let named = ours.declared.primitives.iter().map(|ty| &ty.key);
                assert!(named.eq(declared.types.iter().map(|ty| &ty.key)));
                for function in &declared.functions {
                    let found = (ours.unit.function)(&function.key.0.0);
                    assert!(found.is_some(), "{}: no {:?}", one.unit, function.key);
                }
                compared.push(one.unit.clone());
            }
        }
    }
    compared.sort();
    compared.dedup();
    let library: Vec<_> = erat_run::LIBRARY.iter().map(|unit| unit.name).collect();
    assert_eq!(compared, library, "the units of the library in the cases");
}
