//! Deployed programs against Lean's runs of them: here the hashes are computed, and each input is
//! compared with the one that the rule makes in Lean.

#[path = "../../run/tests/support/mod.rs"]
mod support;

use erat::{Deployment, Use, World, hash_named};
use erat_code::{Resolved, decode};
use erat_run::{Operation, Run, Value};
use support::{Answer, Compared, LIMIT, UseLine, brief, deployments, hex};

fn use_of(line: &UseLine) -> Use {
    Use {
        key: line.key.clone(),
        unit: line.supplied(),
        arguments: line.arguments.clone(),
        hash: line
            .hash
            .as_deref()
            .map(|name| hash_named(name).expect("a known hash")),
    }
}

/// The world of a deployment, with what a case says of each operation beside it.
struct Checked<'c> {
    deployment: &'c Deployment,
    compared: Compared<'c>,
}

impl erat_run::World for Checked<'_> {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        let name = &self.compared.run.name;
        let at = self.compared.next;
        let Answer::Hashed(input, output) = &self.compared.next(operation)?.answer else {
            panic!("{name}: operation {at} is no hash in Lean");
        };
        let (hash, ours, count) = self.deployment.asked(operation)?;
        assert_eq!(
            brief(&ours),
            *input,
            "{name}: the input {at} is {}",
            hex(&ours)
        );
        assert_eq!(
            (hash.expand)(&ours, count),
            *output,
            "{name}: the hash {at}"
        );
        World(self.deployment).answer(operation)
    }
}

/// Run each program of a file, and give the number of the hashes that were compared.
fn agrees(file: &str) -> usize {
    let mut hashes = 0;
    for case in deployments(file) {
        let uses = case.uses.iter().map(use_of).collect();
        let deployment =
            Deployment::new(uses).unwrap_or_else(|why| panic!("{}: refused: {why}", case.name));
        for program in &case.programs {
            let code: Resolved = decode(&program.bytes).expect("a program of the cases");
            let ours = deployment
                .program(&code)
                .unwrap_or_else(|why| panic!("{}: refused: {why}", program.name));
            for run in &program.runs {
                let arguments = run.argument_slices();
                let mut world = Checked {
                    deployment: &deployment,
                    compared: Compared::new(run),
                };
                let checked = ours.run(&mut world, &run.naturals, &arguments, LIMIT);
                world.compared.finish(&checked);
                hashes += world.compared.next;
                let plain = ours.run(&mut World(&deployment), &run.naturals, &arguments, LIMIT);
                assert_eq!(plain, checked, "{}: with no comparison", run.name);
            }
        }
    }
    hashes
}

#[test]
fn the_rule_makes_the_inputs_that_it_makes_in_lean() {
    assert!(agrees("hashes.txt") > 0);
}

#[test]
fn deployed_schemes_run_as_in_lean() {
    assert!(agrees("schemes.txt") > 0);
}
