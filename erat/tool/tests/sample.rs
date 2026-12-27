//! The samples of a deployed prover: how random bytes give them, and proofs with fresh ones.

use erat::{Deployment, ProverWorld, Random, System, Use, World, hash_named};
use erat_cases::build::{empty, literal, positions, program, rows};
use erat_cases::runs::{LIMIT, UseLine, deployments, key};
use erat_code::{OperationKey, Resolved, Statement, StaticArgs, Ty, decode, natural_prefix};
use erat_run::{End, Limit, Refused, Run};
use num_bigint::BigUint;

/// A source that gives the strings of a length in turn: the numbers from zero up, the low byte
/// first.
struct InTurn(u64);

impl Random for InTurn {
    fn fill(&mut self, bytes: &mut [u8]) -> Run<()> {
        bytes.copy_from_slice(&self.0.to_le_bytes()[..bytes.len()]);
        self.0 += 1;
        Ok(())
    }
}

/// A source whose bytes are all one.
struct Constant(u8);

impl Random for Constant {
    fn fill(&mut self, bytes: &mut [u8]) -> Run<()> {
        bytes.fill(self.0);
        Ok(())
    }
}

/// A source whose bytes are all of the highest value, with how often it is asked.
struct Counting(usize);

impl Random for Counting {
    fn fill(&mut self, bytes: &mut [u8]) -> Run<()> {
        self.0 += 1;
        Constant(255).fill(bytes)
    }
}

/// A source that has nothing.
struct Failing;

const NOTHING: End = End::NoSample("this source has no bytes");

impl Random for Failing {
    fn fill(&mut self, _: &mut [u8]) -> Run<()> {
        Err(NOTHING)
    }
}

/// The field of the integers modulo a number, each in so many bytes.
fn field(modulus: u32, bytes: u32) -> Deployment {
    let arguments = vec![modulus.into(), bytes.into()];
    let one = UseLine::first("fields.txt", "arithmetic");
    let unit = UseLine { arguments, ..one }.supplied();
    let unit = unit.expect("a use that the unit takes");
    Deployment::new(vec![], vec![Use { unit, hash: None }]).expect("one unit")
}

/// The group of the eleven residues modulo 23 whose power by eleven is one.
fn group() -> Deployment {
    let unit = UseLine::first("groups.txt", "prime_group").supplied();
    let unit = unit.expect("a use of the cases");
    Deployment::new(vec![], vec![Use { unit, hash: None }]).expect("one unit")
}

fn operation(name: &str) -> OperationKey {
    OperationKey::Declared { key: key(name) }
}

/// The format of a sample of a type that a source gives.
fn sampled(deployment: &Deployment, ty: &Ty, random: &mut dyn Random) -> Run<Vec<u8>> {
    sampled_within(LIMIT, deployment, ty, random)
}

fn sampled_within(
    limit: Limit,
    deployment: &Deployment,
    ty: &Ty,
    random: &mut dyn Random,
) -> Run<Vec<u8>> {
    let code = asking("sample", ty, ty.clone(), &[]);
    let program = deployment.program(&code).expect("a program of the core");
    let mut world = ProverWorld { deployment, random };
    program.run(&mut world, &[], &[&[0]], limit)
}

/// The program that asks an operation at a type, some of its values among them, and gives the
/// reply.
fn asking(name: &str, ty: &Ty, reply: Ty, arguments: &[u8]) -> Resolved {
    let statics = StaticArgs {
        naturals: vec![],
        families: vec![ty.clone()],
    };
    let asked = Statement::Op {
        r#type: reply.clone(),
        key: operation(name),
        statics,
        arguments: positions(arguments),
    };
    let mut code = program(Ty::Bool, 0, vec![asked]);
    code.code.signature.result = reply;
    code
}

/// Of the strings that a natural is drawn from, each value takes as many as each other one, and the
/// rest are drawn again.
#[test]
fn each_value_is_drawn_as_often() {
    let bounded = |bound| Ty::Bounded {
        bound: literal(bound),
    };
    let ranks = Ty::Primitive { key: key("field") };
    // A type, how many values it has, and in how many bytes a value is written if that is fixed.
    let mut cases = vec![(Ty::Bool, 2_u64, Some(1)), (ranks, 257, Some(3))];
    for bound in [1, 2, 3, 5, 128, 129, 200, 255, 256, 257, 300, 512] {
        cases.push((bounded(bound), bound, None));
    }
    for (ty, count, width) in cases {
        // A value is drawn from the bits that the greatest one has, in whole bytes.
        let bits = u64::BITS - (count - 1).leading_zeros();
        let each = 1 << (bits.next_multiple_of(8) - bits);
        let deployment = field(257, 3);
        let drawn = rows(ty, count * each);
        let mut source = InTurn(0);
        let format = sampled(&deployment, &drawn, &mut source).expect("samples");
        let strings = 1 << bits.next_multiple_of(8);
        assert!(source.0 <= strings.max(count * each), "of {count}");
        let values = usize::try_from(count).expect("a small type");
        let mut found = vec![0; values];
        let mut left = format.as_slice();
        while !left.is_empty() {
            let (value, rest) = match width {
                Some(width) => (BigUint::from_bytes_le(&left[..width]), &left[width..]),
                None => natural_prefix(left).expect("a natural"),
            };
            found[usize::try_from(value).expect("a value of the type")] += 1;
            left = rest;
        }
        assert_eq!(found, vec![each; values], "of {count}");
    }
}

/// The items of a tuple and of a sequence are drawn one after the other, each of its own type.
#[test]
fn items_are_drawn_in_their_order() {
    let deployment = field(257, 2);
    let below = |bound| Ty::Bounded {
        bound: literal(bound),
    };
    let field = Ty::Primitive { key: key("field") };
    let items = vec![below(200), rows(below(300), 2), field, Ty::Bool];
    let sample = sampled(&deployment, &Ty::Tuple { items }, &mut InTurn(5));
    assert_eq!(sample, Ok(vec![5, 6, 7, 8, 0, 1]));
}

/// What a source gives has no sample in it: it has nothing, or no value ever comes.
#[test]
fn a_source_that_is_not_random_gives_no_sample() {
    let deployment = field(257, 2);
    let three = Ty::Bounded { bound: literal(3) };
    let at = |ty: &Ty, random: &mut dyn Random| sampled(&deployment, ty, random);
    assert_eq!(at(&Ty::Bool, &mut Failing), Err(NOTHING));
    assert_eq!(at(&three, &mut Constant(0xFE)), Ok(vec![2]));
    let mut source = Counting(0);
    let never = at(&three, &mut source);
    assert!(matches!(never, Err(End::NoSample(_))), "{never:?}");
    assert_eq!(source.0, 256);
}

/// A type that has no coins has no sample, wherever it stands in the type that is asked for.
#[test]
fn a_type_with_no_coins_is_not_sampled() {
    let deployment = group();
    let below = |bound| Ty::Bounded {
        bound: literal(bound),
    };
    let either = Ty::Variant {
        cases: vec![empty(), empty()],
    };
    let element = Ty::Primitive { key: key("group") };
    for ty in [Ty::Nat, Ty::Bytes, either, below(0), element] {
        let beside = Ty::Tuple {
            items: vec![Ty::Bool, ty.clone()],
        };
        for (asked, some) in [
            (ty.clone(), false),
            (beside, false),
            (rows(ty.clone(), 1), false),
            (rows(ty, 0), true),
        ] {
            let result = sampled(&deployment, &asked, &mut System);
            let refused = Err(End::Refused(Refused::Operation(operation("sample"))));
            assert_eq!(result, if some { Ok(vec![]) } else { refused }, "{asked:?}");
        }
    }
}

/// A sample has no more items than the limit in all its sequences, those of no bytes among them.
#[test]
fn a_sample_above_the_limit_is_refused() {
    let deployment = field(257, 2);
    let sixteen = rows(rows(empty(), 3), 4);
    let at = |limit| sampled_within(Limit(limit), &deployment, &sixteen, &mut Failing);
    assert_eq!(at(16), Ok(vec![]));
    assert_eq!(at(15), Err(End::Refused(Refused::Limit)));
}

/// Whether a sample is refused is not told by what is drawn: at a limit that the highest value is
/// above, the lowest is refused too, and nothing is drawn.
#[test]
fn a_limit_refuses_each_value_or_none() {
    let deployment = field(257, 2);
    let below = Ty::Bounded {
        bound: literal(257),
    };
    let field = Ty::Primitive { key: key("field") };
    for (ty, zero) in [(field, vec![0, 0]), (below, vec![0])] {
        let at =
            |limit, random: &mut dyn Random| sampled_within(Limit(limit), &deployment, &ty, random);
        assert_eq!(at(2, &mut Constant(0)), Ok(zero));
        assert_eq!(at(1, &mut Constant(0)), Err(End::Refused(Refused::Limit)));
        assert_eq!(at(1, &mut Failing), Err(End::Refused(Refused::Limit)));
    }
}

/// The world of a prover answers what a hash or a sample does and nothing else, as no coin and no
/// message is its own to give. The world of a verifier gives no sample.
#[test]
fn a_prover_is_given_samples_alone() {
    let deployment = field(257, 2);
    let field = Ty::Primitive { key: key("field") };
    let units = Ty::Tuple { items: vec![] };
    for name in [
        "sample",
        "coin",
        "getCoin",
        "receive",
        "receiveFrom",
        "send",
        "sendTo",
    ] {
        let code = if name.starts_with("send") {
            asking(name, &Ty::Bool, units.clone(), &[0])
        } else {
            asking(name, &field, field.clone(), &[])
        };
        let program = deployment.program(&code).expect("a program of the core");
        let refused = Err(End::Refused(Refused::Operation(operation(name))));
        let mut prover = ProverWorld {
            deployment: &deployment,
            random: &mut Constant(0),
        };
        let given = program.run(&mut prover, &[], &[&[0]], LIMIT);
        let sampled = if name == "sample" {
            Ok(vec![0, 0])
        } else {
            refused.clone()
        };
        assert_eq!(given, sampled, "{name}");
        let given = program.run(&mut World(&deployment), &[], &[&[0]], LIMIT);
        assert_eq!(given, refused, "{name}");
    }
}

/// The bytes of the operating system: over 256 strings, each bit is a zero and a one. A bit of such
/// strings that are random is always the same with a probability of two to the power of -255.
#[test]
fn each_bit_of_the_system_is_a_zero_and_a_one() {
    let (mut zeros, mut ones) = ([0; 40], [0; 40]);
    for _ in 0..256 {
        let mut bytes = [0; 40];
        System.fill(&mut bytes).expect("random bytes");
        for (place, byte) in bytes.iter().enumerate() {
            zeros[place] |= !byte;
            ones[place] |= byte;
        }
    }
    assert_eq!((zeros, ones), ([255; 40], [255; 40]));
}

fn use_of(line: &UseLine) -> Use {
    let hash = line.hash.as_ref();
    Use {
        unit: line.supplied().expect("a use of a known unit"),
        hash: hash.map(|name| hash_named(name).expect("a known hash")),
    }
}

/// The scheme over a field proves with samples of the operating system, and its verifier accepts:
/// another proof each time.
#[test]
fn a_proof_with_fresh_samples_is_accepted() {
    let mut schemes = 0;
    for case in deployments("fields.txt") {
        let [prover, verifier] = case.programs.as_slice() else {
            continue;
        };
        schemes += 1;
        let uses = case.uses.iter().map(use_of);
        let deployment =
            Deployment::new(vec![], uses.collect()).expect("the deployment of a scheme");
        let read = |bytes: &[u8]| decode::<Resolved>(bytes).expect("a program of the cases");
        let codes = [read(&prover.bytes), read(&verifier.bytes)];
        let [proves, verifies] = codes.each_ref().map(|code| {
            let program = deployment.program(code);
            program.expect("a program of the deployment")
        });
        let run = &prover.runs[0];
        let fresh = || {
            let random = &mut System;
            let mut world = ProverWorld {
                deployment: &deployment,
                random,
            };
            let arguments = run.argument_slices();
            let proof = proves.run(&mut world, &run.naturals, &arguments, LIMIT);
            proof.expect("a proof")
        };
        let proofs = [fresh(), fresh()];
        assert_ne!(proofs[0], proofs[1], "{}", case.name);
        for proof in &proofs {
            let [tag, claim, _] = run.argument_slices()[..] else {
                panic!("{}: a prover takes a tag, a claim and a witness", case.name);
            };
            let mut world = World(&deployment);
            let result = verifies.run(&mut world, &run.naturals, &[tag, claim, proof], LIMIT);
            assert_eq!(result, Ok(vec![]), "{}", case.name);
        }
    }
    assert_eq!(schemes, 2, "the schemes over a field in the cases");
}
