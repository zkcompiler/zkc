//! What a run takes beside the same protocol written by hand, in one process.
//!
//! `cargo bench` gives this program the word `--bench`, by which it knows that it is to measure,
//! and a number before it is that of the turns. Without the word, as `cargo test` runs it, it takes
//! one turn and prints nothing.

use erat::{Goal, Instance, Release, System, theorems};
use erat_by_hand::{RANDOM, Scheme};
use erat_cases::instances;
use erat_cases::release::Items;
use erat_run::Limit;
use std::fmt::{self, Display};
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::process::Command;
use std::time;

/// The releases whose schemes are written by hand, with the names of the schemes. The records of
/// the instances at the other numbers of rounds are made here, and no theorem names them.
const TIMED: [(&str, &str, &[u16]); 2] = [
    ("equal-logarithm", "EqualLogarithm", &[]),
    ("repeated-round", "RepeatedRound", &[64, 1024, 4096]),
];

/// The least of some turns and the one in the middle, in microseconds.
struct Times {
    least: f64,
    middle: f64,
}

impl Display for Times {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:.1} ({:.1})", self.least, self.middle)
    }
}

/// The times of a run, each the mean of so many runs that they take a millisecond or little less.
fn times<T>(turns: usize, mut run: impl FnMut() -> T) -> Times {
    let mut mean = |runs: u32| {
        let start = time::Instant::now();
        (0..runs).for_each(|_| drop(black_box(run())));
        start.elapsed().as_secs_f64() * 1e6 / f64::from(runs)
    };
    let runs = (1e3 / mean(1).max(0.01)).ceil() as u32;
    let mut times: Vec<_> = (0..turns).map(|_| mean(runs)).collect();
    times.sort_by(f64::total_cmp);
    Times {
        least: times[0],
        middle: times[turns / 2],
    }
}

/// The rows of a table: one for each instance of a scheme.
fn rows(turns: usize, (folder, name, rounds): (&str, &str, &[u16])) -> Vec<String> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../releases")
        .join(folder);
    let read = |file: &str| fs::read_to_string(folder.join(file)).expect("a file of a release");
    let (items, named) = (read("items.txt"), read("theorems.txt"));
    let named = theorems(&named).expect("the theorems of a release");
    let complete = named.iter().find_map(|theorem| match theorem.goal {
        Goal::Complete(prover) => Some((theorem.instance, prover)),
        Goal::Sound => None,
    });
    let (released, prover) = complete.expect("a theorem of completeness");
    let open = |items: &str, digest| {
        let release = Release::read(items).expect("a release");
        Instance::open(&release, digest, Limit(1 << 26)).expect("an instance")
    };
    let record = open(&items, released).record().clone();
    let mut made = vec![(items.clone(), released)];
    for count in rounds {
        let mut record = record.clone();
        record.naturals[0] = (*count).into();
        let mut item = Items::default();
        let digest = item.add(4, &record);
        made.push((items.clone() + &item.text(), digest));
    }
    let instances = instances();
    let mut cases = instances.iter();
    let case = cases.find(|case| case.digest == released.to_string() && case.accepted);
    let case = case.expect("a true claim");
    let (claim, witness) = (&case.claim[..], &case.witness[..]);
    let row = |(items, digest): &(String, _)| {
        let instance = open(items, *digest);
        let release = Release::read(items).expect("a release");
        let prover = instance.prover(&release, &prover).expect("a prover");
        let naturals = instance.record().naturals.iter();
        let naturals = naturals.map(|value| value.try_into().expect("a small natural"));
        let naturals: Vec<usize> = naturals.collect();
        let by_hand = Scheme::named(name, &naturals).expect("a scheme that is written by hand");
        let prove = || {
            instance
                .prove(&prover, &mut System, [claim, witness])
                .expect("a proof")
        };
        let prove_by_hand = || {
            let made = by_hand.prove(&digest.0, claim, witness, &[7; RANDOM]);
            made.expect("a proof by hand")
        };
        let (proof, other) = (prove(), prove_by_hand());
        let verify = || instance.verify(claim, &other).expect("an accepted proof");
        let verify_by_hand = || assert_eq!(by_hand.verify(&digest.0, claim, &proof), Some(true));
        let opened = times(turns, || open(items, *digest));
        let proved = [times(turns, prove), times(turns, prove_by_hand)];
        let verified = [times(turns, verify), times(turns, verify_by_hand)];
        let more = naturals.first().map_or(String::new(), |count| {
            let more = verified[0].least - verified[1].least;
            format!("{:.1}", more / *count as f64)
        });
        let naturals = naturals.iter().map(|value| format!(" {value}"));
        format!(
            "| {name}{} | {} | {} | {opened} | {} | {} | {} | {} | {more} |",
            naturals.collect::<String>(),
            claim.len(),
            proof.len(),
            proved[0],
            proved[1],
            verified[0],
            verified[1],
        )
    };
    made.iter().map(row).collect()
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
    if !measured {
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
}
