//! The interpreter against Lean's on the same runs. The world gives the answers of the case.

use erat_cases::runs::{Answer, Compared, FILES, LIMIT, UseLine, deployments};
use erat_code::{Canonical, Resolved, decode};
use erat_run::{Operation, Program, Run, Units, Value, World, read_value};
use num_bigint::BigUint;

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
        let reply = read_value(&operation.reply()?, &format)?;
        let (value, left) = reply.expect("a reply of its type");
        assert!(left.is_empty(), "{}: bytes after a reply", self.0.run.name);
        Ok(value)
    }
}

/// Run each program of a file of cases on each of its runs.
fn agrees(file: &str) {
    for deployment in deployments(file) {
        let used = |one: &UseLine| one.supplied(&deployment.capacity);
        let uses = deployment.uses.iter().map(used).collect();
        let units =
            Units::new(uses).unwrap_or_else(|why| panic!("{}: refused: {why}", deployment.name));
        for program in &deployment.programs {
            let code: Resolved = decode(&program.bytes).expect("a program of the cases");
            let ours = Program::new(&code, &units)
                .unwrap_or_else(|why| panic!("{}: refused: {why}", program.name));
            for run in &program.runs {
                let mut world = Told(Compared::new(run));
                let result = ours.run(&mut world, &run.naturals, &run.argument_slices(), LIMIT);
                world.0.finish(&result);
            }
        }
    }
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

/// A unit of the library declares at a use what Lean's record of the unit does.
#[test]
fn the_units_declare_what_they_do_in_lean() {
    let mut compared = vec![];
    for deployment in FILES.into_iter().flat_map(deployments) {
        for one in &deployment.uses {
            if !["tests", "hashes"].contains(&one.unit.as_str()) {
                let ours = one.supplied(&deployment.capacity);
                assert_eq!(ours.declared, one.declared, "{}", one.unit);
                for function in &ours.declared.functions {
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
