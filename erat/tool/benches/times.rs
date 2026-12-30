//! What a run takes beside the same protocol written by hand, in one process.
//!
//! `cargo bench` gives this program the word `--bench`, by which it knows that it is to measure,
//! and a number before it is that of the turns. Without the word, as `cargo test` runs it, it takes
//! one turn, at the least size alone of a scheme whose claim grows, and prints nothing.

use erat::{Goal, Instance, Release, System, theorems};
use erat_by_hand::{RANDOM, Scheme};
use erat_cases::release::Items;
use erat_cases::{instances, place, text};
use erat_code::{Digest, InstanceRecord, ItemKind};
use erat_run::Limit;
use num_bigint::BigUint;
use sha2::{Digest as _, Sha256};
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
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

/// A scheme whose claim grows with a number, and what is timed of it.
struct Growing {
    name: &'static str,
    /// The numbers, the least first.
    sizes: &'static [usize],
    /// The static naturals at a number.
    naturals: fn(usize) -> Vec<usize>,
    claim: Claim,
    /// What a row says of its claim after the naturals.
    of: &'static str,
    /// The folders that have its items and its theorems between them.
    folders: &'static [&'static str],
}

/// The numbers of variables at which sum-check and the tree of products are timed.
const VARIABLES: &[usize] = &[10, 12, 14, 16, 18, 20];

/// The widths at which a circuit is timed, and the number of its layers.
const WIDTHS: &[usize] = &[3, 4, 5, 6, 7];
const LAYERS: usize = 4;

/// The release of the text of sum-check, and the folders of the cases that have the circuits.
const RELEASE: &[&str] = &["../../releases/sum-check"];
const CASES: &[&str] = &["release", "timed"];

/// The schemes whose claim grows. The programs of a table and of a tree are the same at each number
/// of variables, so the records are made here from the released one. Those of a circuit are others
/// at each width, and the cases have an instance for each.
const GROWING: [Growing; 4] = [
    Growing {
        name: "Table",
        sizes: VARIABLES,
        naturals: |variables| vec![2, variables],
        claim: summed,
        of: "",
        folders: RELEASE,
    },
    Growing {
        name: "Tree",
        sizes: VARIABLES,
        naturals: |variables| vec![variables],
        claim: multiplied,
        of: "",
        folders: RELEASE,
    },
    Growing {
        name: "Circuit",
        sizes: WIDTHS,
        naturals: |width| vec![width, LAYERS],
        claim: |naturals| computed(naturals, |element| element % 2u8),
        of: ", gates of zeros and ones",
        folders: CASES,
    },
    Growing {
        name: "Circuit",
        sizes: WIDTHS,
        naturals: |width| vec![width, LAYERS],
        claim: |naturals| computed(naturals, |element| element),
        of: ", gates of any elements",
        folders: CASES,
    },
];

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

/// The bytes of some elements.
fn written(elements: &[BigUint]) -> Vec<u8> {
    let bytes = |element: &BigUint| {
        let mut bytes = element.to_bytes_le();
        bytes.resize(32, 0);
        bytes
    };
    elements.iter().flat_map(bytes).collect()
}

/// The claim that some elements have a result.
fn claimed(elements: &[BigUint], result: BigUint) -> Vec<u8> {
    [written(elements), written(&[result % modulus()])].concat()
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

/// The value at a point of the polynomial that is linear in each variable and has these values at
/// zeros and ones, the lowest digit of a place first.
fn value_at(values: &[BigUint], point: &[BigUint]) -> BigUint {
    let mut values = values.to_vec();
    for x in point {
        let pairs = values.chunks(2);
        let between =
            |pair: &[BigUint]| (&pair[0] * (modulus() + 1u8 - x) + &pair[1] * x) % modulus();
        values = pairs.map(between).collect();
    }
    values.remove(0)
}

/// A circuit with so many layers of two to the width gates, its inputs and its outputs. The kind of
/// a gate and the places of its two inputs are made of elements.
fn computed(naturals: &[usize], coordinate: fn(BigUint) -> BigUint) -> Vec<u8> {
    let (width, layers) = (naturals[0], naturals[1]);
    let (gate, gates) = (2 * width + 1, layers << width);
    let mut circuit = elements(gate * gates + (1 << width));
    let inputs = circuit.split_off(gate * gates);
    let circuit: Vec<_> = circuit.into_iter().map(coordinate).collect();
    let output = |values: &[BigUint], gate: &[BigUint]| {
        let (left, right) = gate[1..].split_at(width);
        let (left, right) = (value_at(values, left), value_at(values, right));
        let sum = (modulus() + 1u8 - &gate[0]) * (&left + &right);
        (sum + &gate[0] * left * right) % modulus()
    };
    let through = |values: Vec<BigUint>, gates: &[BigUint]| {
        let outputs = gates.chunks(gate).map(|gate| output(&values, gate));
        outputs.collect()
    };
    let outputs: Vec<_> = circuit.chunks(gate << width).fold(inputs.clone(), through);
    [circuit, inputs, outputs]
        .map(|part| written(&part))
        .concat()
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
    /// The scheme with a name in some folders of items and theorems, at each instance that a
    /// theorem of completeness names. The name is a part of the names of its theorems.
    fn all(name: &'static str, folders: &[PathBuf]) -> Vec<Self> {
        let [items, named] = ["items.txt", "theorems.txt"].map(|file| {
            let texts = folders.iter().map(|folder| text(folder.join(file)));
            texts.collect::<String>()
        });
        let named = theorems(&named).expect("the theorems of a release");
        let complete = named.iter().filter_map(|theorem| match theorem.goal {
            Goal::Complete(prover) if theorem.name.split('.').any(|part| part == name) => {
                Some((theorem.instance, prover))
            }
            _ => None,
        });
        let one = |(instance, prover)| Self {
            name,
            record: open(&items, instance).record().clone(),
            items: items.clone(),
            instance,
            prover,
        };
        complete.map(one).collect()
    }

    /// Whether the static naturals of the instance are these.
    fn is_at(&self, naturals: &[usize]) -> bool {
        let naturals = naturals.iter().map(|value| BigUint::from(*value));
        naturals.eq(self.record.naturals.iter().cloned())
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
        let digest = made.add(ItemKind::Instance, &record);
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
fn rows(turns: usize, (release, name, rounds): (&str, &'static str, &[usize])) -> Vec<String> {
    let scheme = Released::all(name, &[place("../../releases").join(release)]);
    let scheme = scheme.first().expect("a theorem of completeness");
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

/// The rows of a scheme whose claim grows, one for each of its first numbers, each made when it is
/// asked for. The instance is the one that the cases have at these naturals, or the released
/// one with these in the place of its own.
fn growing(turns: usize, scheme: Growing, count: usize) -> impl Iterator<Item = String> {
    let folders: Vec<_> = scheme.folders.iter().map(|folder| place(folder)).collect();
    let released = Released::all(scheme.name, &folders);
    scheme.sizes.iter().take(count).map(move |size| {
        let naturals = (scheme.naturals)(*size);
        let own = released.iter().find(|one| one.is_at(&naturals));
        let own = own.or(released.first()).expect("a theorem of completeness");
        let timed = own.timed(turns, &naturals, &(scheme.claim)(&naturals), &[]);
        format!(
            "| {}{} | {} | {} | {} | {} |",
            timed.name,
            scheme.of,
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
    let growing = |count| {
        let schemes = GROWING.into_iter();
        schemes.flat_map(move |scheme| growing(turns, scheme, count))
    };
    if !measured {
        growing(1).for_each(drop);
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
    growing(usize::MAX).for_each(|row| println!("{row}"));
}
