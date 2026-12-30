//! Deployed programs against Lean's runs of them: here the hashes are computed, and each input is
//! compared with the one that the rule makes in Lean, and what a world gives of it with what the
//! hash gives in Lean.

use erat::{Deployment, HASHES, Hash, Use, World, hash_named};
use erat_cases::release::HASH;
use erat_cases::runs::{Answer, Compared, LIMIT, UseLine, brief, deployments, hex, key, told};
use erat_cases::{declared, file};
use erat_code::{Canonical, OperationDecl, Resolved, decode};
use erat_run::{End, Operation, Refused, Run, Value, write_value};
use num_bigint::BigUint;

fn use_of(line: &UseLine) -> Use {
    let hash = line.hash.as_ref();
    Use {
        unit: line.supplied().expect("a use of a known unit"),
        hash: hash.map(|name| hash_named(name).expect("a known hash")),
    }
}

/// The world of a deployment, with what a case says of each operation beside it.
struct Checked<'c> {
    deployment: &'c Deployment,
    /// The world of the run, which keeps what it was asked before.
    world: World<'c>,
    compared: Compared<'c>,
    /// How many replies the case told: those of operations that no hash computes in Lean.
    told: usize,
}

impl erat_run::World for Checked<'_> {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        let name = &self.compared.run.name;
        let at = self.compared.next;
        let (input, output) = match &self.compared.next(operation)?.answer {
            Answer::Hashed(input, output) => (input, output),
            Answer::Given(format) => {
                self.told += 1;
                return told(operation, format);
            }
        };
        let (_, asked, _) = self.deployment.asked(operation)?;
        let (mut ours, mut places) = (vec![], vec![]);
        asked.strings(&mut |string| {
            ours.extend_from_slice(string);
            places.push(std::ptr::from_ref(string));
        });
        assert_eq!(
            brief(&ours),
            *input,
            "{name}: the input {at} is {}",
            hex(&ours)
        );
        // The full pieces of a string are hashed where the run holds it, and no copy of them is.
        for argument in &operation.arguments {
            if let Value::Bytes(text) = argument {
                let bytes = text.bytes();
                let (full, _) = bytes.as_chunks::<127>();
                let mut places = places.iter();
                let mut held = full.iter().map(|piece| piece.as_slice());
                assert!(
                    held.all(|piece| places.any(|place| std::ptr::eq(*place, piece))),
                    "{name}: the hash {at} is asked at a copy"
                );
            }
        }
        // The reply is what the hash gives in Lean, each byte written as a natural.
        let reply = self.world.answer(operation)?;
        let mut format = vec![];
        for byte in output {
            BigUint::from(*byte).write(&mut format);
        }
        assert_eq!(
            write_value(&operation.reply()?, &reply, LIMIT)?,
            format,
            "{name}: the hash {at}"
        );
        Ok(reply)
    }
}

/// Run each program of a file, and give the names of those that ask a hash. Each hash is compared.
fn agrees(file: &str) -> Vec<String> {
    let mut asking = vec![];
    for case in deployments(file) {
        let uses = case.uses.iter().map(use_of);
        let deployment = Deployment::new(case.kinds.clone(), uses.collect())
            .unwrap_or_else(|why| panic!("{}: refused: {why}", case.name));
        for program in &case.programs {
            let code: Resolved = decode(&program.bytes).expect("a program of the cases");
            let ours = deployment
                .program(&code)
                .unwrap_or_else(|why| panic!("{}: refused: {why}", program.name));
            let mut hashes = 0;
            for run in &program.runs {
                let arguments = run.argument_slices();
                let mut world = Checked {
                    deployment: &deployment,
                    world: World::new(&deployment),
                    compared: Compared::new(run),
                    told: 0,
                };
                let checked = ours.run(&mut world, &run.naturals, &arguments, LIMIT);
                world.compared.finish(&checked);
                hashes += world.compared.next - world.told;
                let mut world_alone = World::new(&deployment);
                let plain = ours.run(&mut world_alone, &run.naturals, &arguments, LIMIT);
                if world.told == 0 {
                    assert_eq!(plain, checked, "{}: with no comparison", run.name);
                } else {
                    let refused = matches!(plain, Err(End::Refused(Refused::Operation(_))));
                    assert!(refused, "{}: what no hash computes: {plain:?}", run.name);
                }
            }
            if hashes > 0 {
                asking.push(program.name.clone());
            }
        }
    }
    asking
}

/// A name that Lean does not know is of no hash here, and each that it knows is, with as many bytes
/// at the most.
#[test]
fn the_hashes_are_those_that_lean_knows() {
    let line = |hash: &Hash| format!("{} {}", hash.name, hash.most);
    let ours: Vec<String> = HASHES.iter().map(line).collect();
    let leans = file("names.txt");
    assert_eq!(ours, leans.lines().collect::<Vec<_>>());
}

/// What each hash gives of a long input, and a long output of it, where the number of a part takes
/// more than one byte.
#[test]
fn a_hash_gives_what_it_gives_in_lean() {
    for line in file("outputs.txt").lines() {
        let parts: Vec<&str> = line.split(' ').collect();
        let [name, length, count, output] = parts[..] else {
            panic!("{line}");
        };
        let number = |text: &str| text.parse().expect("a number of bytes");
        let input: Vec<u8> = (0..251).cycle().take(number(length)).collect();
        let hash = hash_named(&key(name)).expect("a hash that is known");
        let mut state = (hash.start)();
        state.take(&input);
        assert_eq!(brief(&state.give(number(count))), output, "{line}");
    }
}

/// Which operations the hash that is known answers wherever they are asked is decided here as in
/// Lean, on what their declarations say.
#[test]
fn a_hash_answers_what_it_answers_in_lean() {
    for case in declared() {
        let operation: OperationDecl = decode(&case.bytes).expect("a declaration");
        let hash = hash_named(&key(HASH)).expect("a hash that is known");
        assert_eq!(hash.answers(&operation), case.answered, "{}", case.name);
    }
}

#[test]
fn the_rule_makes_the_inputs_that_it_makes_in_lean() {
    assert!(!agrees("hashes.txt").is_empty());
}

/// The functions of a field, its formats and its samples ask no hash, though each deployment has
/// one. The programs of a scheme over two of the fields do. The case tells what a program samples.
#[test]
fn deployed_programs_over_a_field_run_as_in_lean() {
    let scheme = [
        "equal-ratio-31-bits.prover",
        "equal-ratio-31-bits.verifier",
        "equal-ratio-255-bits.prover",
        "equal-ratio-255-bits.verifier",
    ];
    assert_eq!(agrees("fields.txt"), scheme, "the programs that ask a hash");
}

/// The functions of a group and the reader of its elements ask no hash, though each deployment has
/// one. The programs of a scheme over two of the groups do.
#[test]
fn deployed_programs_over_a_group_run_as_in_lean() {
    let scheme = [
        "equal-logarithm-23-11.prover",
        "equal-logarithm-23-11.verifier",
        "equal-logarithm-election.prover",
        "equal-logarithm-election.verifier",
    ];
    assert_eq!(agrees("groups.txt"), scheme, "the programs that ask a hash");
}

#[test]
fn deployed_schemes_run_as_in_lean() {
    assert!(!agrees("schemes.txt").is_empty());
}
