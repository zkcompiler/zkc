//! What a run takes beside the same protocol written by hand, in one process.
//!
//! `cargo bench` gives this program the word `--bench`, by which it knows that it is to measure,
//! and a number before it is that of the turns. Without the word, as `cargo test` runs it, it takes
//! one turn, at the least size alone of a scheme whose claim grows, and prints nothing.

use erat::{Goal, Instance, Release, System, theorems};
use erat_by_hand::{RANDOM, Scheme};
use erat_cases::release::Items;
use erat_cases::{file, instances};
use erat_code::{Digest, InstanceRecord};
use erat_run::Limit;
use num_bigint::BigUint;
use sha2::{Digest as _, Sha256};
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::process::Command;
use std::time;

/// The releases whose schemes are written by hand, with the names of the schemes. The records of
/// the instances at the other numbers of rounds are made here, and no theorem names them.
const TIMED: [(&str, &str, &[usize]); 2] = [
    ("equal-logarithm", "EqualLogarithm", &[]),
    ("repeated-round", "RepeatedRound", &[64, 1024, 4096]),
];

/// What makes a true claim at some static naturals.
type Claim = fn(&[usize]) -> Vec<u8>;

/// The schemes whose claim grows with a number of variables, with the static naturals before it and
/// what makes a claim. The release of the cases has them, and the records are made here.
const GROWING: [(&str, &[usize], Claim); 2] = [("Table", &[2], summed), ("Tree", &[], multiplied)];

/// The numbers of variables at which they are timed.
const VARIABLES: [usize; 6] = [10, 12, 14, 16, 18, 20];

/// More bytes than a claim has that is timed.
const LIMIT: Limit = Limit(1 << 28);

/// So many elements, each the residue of the hash of its place.
fn elements(count: usize) -> Vec<BigUint> {
    let hash = |place: usize| Sha256::digest(place.to_le_bytes());
    let element = |place| BigUint::from_bytes_le(&hash(place)) % modulus();
    (0..count).map(element).collect()
}

fn modulus() -> BigUint {
    (BigUint::from(1u8) << 255u32) - 19u8
}

/// The claim that some elements have a result.
fn claimed(elements: &[BigUint], result: BigUint) -> Vec<u8> {
    let bytes = |element: &BigUint| {
        let mut bytes = element.to_bytes_le();
        bytes.resize(32, 0);
        bytes
    };
    let result = result % modulus();
    elements.iter().chain([&result]).flat_map(bytes).collect()
}

/// A table with so many columns and variables, and the sum of the products of its rows.
fn summed(naturals: &[usize]) -> Vec<u8> {
    let table = elements(naturals[0] << naturals[1]);
    let rows = table.chunks(naturals[0]);
    let products = rows.map(|row| row.iter().product::<BigUint>());
    claimed(&table, products.sum())
}

/// Two to so many inputs, and their product.
fn multiplied(naturals: &[usize]) -> Vec<u8> {
    let inputs = elements(1 << naturals[0]);
    let product = inputs.iter().fold(BigUint::from(1u8), |product, input| {
        product * input % modulus()
    });
    claimed(&inputs, product)
}

/// The least of some turns and the one in the middle, in microseconds.
struct Times {
    least: f64,
    middle: f64,
}

impl Times {
    fn microseconds(&self) -> String {
        format!("{:.1} ({:.1})", self.least, self.middle)
    }

    fn milliseconds(&self) -> String {
        format!("{:.2} ({:.2})", self.least / 1e3, self.middle / 1e3)
    }
}

/// The cells of a row with some times, each written in one way.
fn cells(times: &[Times], written: fn(&Times) -> String) -> String {
    let cells = times.iter().map(written);
    cells.collect::<Vec<_>>().join(" | ")
}

/// The times of a run, each the mean of so many runs that they take a millisecond or little less.
/// There are three turns at the most where a run takes a second.
fn times<T>(turns: usize, mut run: impl FnMut() -> T) -> Times {
    let mut mean = |runs: u32| {
        let start = time::Instant::now();
        (0..runs).for_each(|_| drop(black_box(run())));
        start.elapsed().as_secs_f64() * 1e6 / f64::from(runs)
    };
    let first = mean(1);
    let runs = (1e3 / first.max(0.01)).ceil() as u32;
    let turns = if first < 1e6 { turns } else { turns.min(3) };
    let mut times: Vec<_> = (0..turns).map(|_| mean(runs)).collect();
    times.sort_by(f64::total_cmp);
    Times {
        least: times[0],
        middle: times[turns / 2],
    }
}

fn open(items: &str, digest: Digest) -> Instance {
    let release = Release::read(items).expect("a release");
    Instance::open(&release, digest, LIMIT).expect("an instance")
}

/// A scheme in a release.
struct Released {
    name: &'static str,
    items: String,
    /// The instance that a theorem names, with its record and its prover.
    instance: Digest,
    record: InstanceRecord,
    prover: Digest,
}

/// What is timed at an instance. Of a prover and of a verifier the times are those of `erat`, those
/// of the program by hand, and those of the same program in words, where there is one.
struct Row {
    name: String,
    claim: usize,
    proof: usize,
    opened: Times,
    proved: Vec<Times>,
    verified: Vec<Times>,
}

impl Released {
    /// The scheme with a name in a release, which reads each of its files.
    fn new(name: &'static str, read: impl Fn(&str) -> String) -> Self {
        let (items, named) = (read("items.txt"), read("theorems.txt"));
        let named = theorems(&named).expect("the theorems of a release");
        let complete = named.iter().find_map(|theorem| match theorem.goal {
            Goal::Complete(prover) if theorem.name.split('.').nth(1) == Some(name) => {
                Some((theorem.instance, prover))
            }
            _ => None,
        });
        let (instance, prover) = complete.expect("a theorem of completeness");
        Self {
            name,
            record: open(&items, instance).record().clone(),
            items,
            instance,
            prover,
        }
    }

    /// A claim that the cases have at the instance and its witness.
    fn case(&self) -> (Vec<u8>, Vec<u8>) {
        let digest = self.instance.to_string();
        let mut cases = instances().into_iter();
        let case = cases.find(|case| case.digest == digest && case.accepted);
        let case = case.expect("a true claim");
        (case.claim, case.witness)
    }

    /// The times of the scheme at some static naturals, with a claim and a witness.
    fn timed(&self, turns: usize, naturals: &[usize], claim: &[u8], witness: &[u8]) -> Row {
        let mut record = self.record.clone();
        record.naturals = naturals.iter().map(|value| (*value).into()).collect();
        let mut made = Items::default();
        let digest = made.add(4, &record);
        let mut items = self.items.clone();
        if digest != self.instance {
            items += &made.text();
        }
        let release = Release::read(&items).expect("a release");
        let instance = open(&items, digest);
        let prover = instance.prover(&release, &self.prover).expect("a prover");
        let by_hand = Scheme::named(self.name, naturals).expect("a scheme that is written by hand");
        let programs = [Some(by_hand), by_hand.in_words()].into_iter().flatten();
        let prove = || {
            let made = instance.prove(&prover, &mut System, [claim, witness]);
            made.expect("a proof")
        };
        let prove_by_hand = |program: Scheme| {
            let made = program.prove(&digest.0, claim, witness, &[7; RANDOM]);
            made.expect("a proof by hand")
        };
        let (proof, other) = (prove(), prove_by_hand(by_hand));
        let verify = || instance.verify(claim, &other).expect("an accepted proof");
        let verify_by_hand = |program: Scheme| {
            assert_eq!(program.verify(&digest.0, claim, &proof), Some(true));
        };
        let mut proved = vec![times(turns, prove)];
        proved.extend((programs.clone()).map(|one| times(turns, || prove_by_hand(one))));
        let mut verified = vec![times(turns, verify)];
        verified.extend(programs.map(|one| times(turns, || verify_by_hand(one))));
        let named = naturals.iter().map(|value| format!(" {value}"));
        Row {
            name: self.name.to_string() + &named.collect::<String>(),
            claim: claim.len(),
            proof: proof.len(),
            opened: times(turns, || open(&items, digest)),
            proved,
            verified,
        }
    }
}

/// The rows of a scheme of a release: one for each instance.
fn rows(turns: usize, (folder, name, rounds): (&str, &'static str, &[usize])) -> Vec<String> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../releases")
        .join(folder);
    let read = |file: &str| fs::read_to_string(folder.join(file)).expect("a file of a release");
    let scheme = Released::new(name, read);
    let (claim, witness) = scheme.case();
    let naturals = scheme.record.naturals.iter();
    let naturals = naturals.map(|value| value.try_into().expect("a small natural"));
    let naturals: Vec<usize> = naturals.collect();
    let mut sizes = vec![naturals.clone()];
    sizes.extend(rounds.iter().map(|count| {
        let mut naturals = naturals.clone();
        naturals[0] = *count;
        naturals
    }));
    let row = |naturals: &Vec<usize>| {
        let timed = scheme.timed(turns, naturals, &claim, &witness);
        let more = naturals.first().map_or(String::new(), |count| {
            let more = timed.verified[0].least - timed.verified[1].least;
            format!("{:.1}", more / *count as f64)
        });
        format!(
            "| {} | {} | {} | {} | {} | {} | {more} |",
            timed.name,
            timed.claim,
            timed.proof,
            timed.opened.microseconds(),
            cells(&timed.proved, Times::microseconds),
            cells(&timed.verified, Times::microseconds),
        )
    };
    sizes.iter().map(row).collect()
}

/// The rows of a scheme whose claim grows, one for each number of variables, each made when it is
/// asked for.
fn growing(
    turns: usize,
    (name, before, claim): (&'static str, &[usize], Claim),
    variables: &[usize],
) -> impl Iterator<Item = String> {
    let scheme = Released::new(name, |name: &str| file(&format!("release/{name}")));
    variables.iter().map(move |variables| {
        let naturals = [before, &[*variables]].concat();
        let timed = scheme.timed(turns, &naturals, &claim(&naturals), &[]);
        format!(
            "| {} | {} | {} | {} | {} |",
            timed.name,
            timed.claim,
            timed.proof,
            cells(&timed.proved, Times::milliseconds),
            cells(&timed.verified, Times::milliseconds),
        )
    })
}

/// The first line that a program writes.
fn said(program: &str, words: &[&str]) -> String {
    let said = Command::new(program).args(words).output();
    let said = said.map_or(vec![], |said| said.stdout);
    let said = String::from_utf8_lossy(&said);
    said.lines().next().unwrap_or("not known").into()
}

/// The name of the processor, where the system has it in a file as Linux has.
fn processor() -> String {
    let said = fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let mut lines = said.lines();
    let name = lines.find_map(|line| line.strip_prefix("model name"));
    name.map_or("a processor that is not known".into(), |name| {
        name.trim_start_matches([':', ' ', '\t']).into()
    })
}

fn main() {
    let words: Vec<_> = std::env::args().skip(1).collect();
    let measured = words.iter().any(|word| word == "--bench");
    let turns = words.iter().find_map(|word| word.parse().ok());
    let turns = if measured {
        turns.unwrap_or(15).max(1)
    } else {
        1
    };
    let rows: Vec<_> = TIMED
        .into_iter()
        .flat_map(|timed| rows(turns, timed))
        .collect();
    let growing = |variables: &'static [usize]| {
        GROWING
            .into_iter()
            .flat_map(move |scheme| growing(turns, scheme, variables))
    };
    if !measured {
        growing(&VARIABLES[..1]).for_each(drop);
        return;
    }
    let commit = said("git", &["describe", "--always", "--dirty"]);
    let compiler = said("rustc", &["--version"]);
    println!("{commit}, {compiler}, {}", processor());
    println!("Microseconds, of {turns} turns: the least (the middle)\n");
    println!(
        "| Instance | Bytes of the claim | Of the proof | Opened | Proved | By hand | Verified | \
         By hand | More a round |"
    );
    println!("|---|---|---|---|---|---|---|---|---|");
    rows.iter().for_each(|row| println!("{row}"));
    println!(
        "\nMilliseconds, of {turns} turns, and of three where a run takes a second: the least (the \
         middle)\n"
    );
    println!(
        "| Instance | Bytes of the claim | Of the proof | Proved | By hand | In words | Verified | \
         By hand | In words |"
    );
    println!("|---|---|---|---|---|---|---|---|---|");
    growing(&VARIABLES).for_each(|row| println!("{row}"));
}
