//! The reader on bytes that Lean wrote no answer for. It must give an answer, so a panic fails
//! the test, and what it reads must be written as the bytes that it was read from: no two byte
//! strings are read as one tree.

mod support;

use erat_code::{Resolved, decode, encode};
use support::programs;

/// Read some bytes: whether they were read.
fn answered(bytes: &[u8]) -> bool {
    decode::<Resolved>(bytes).is_ok_and(|code| {
        assert!(
            encode(&code) == bytes,
            "read, and written as other bytes: {bytes:?}"
        );
        true
    })
}

/// Read `count` byte strings on some threads, of which `make` gives each.
fn all_answered(count: usize, make: impl Fn(usize) -> Vec<u8> + Sync) -> usize {
    let threads = std::thread::available_parallelism()
        .map_or(1, usize::from)
        .min(8);
    let part = |thread: usize| {
        let mine = (thread..count).step_by(threads);
        mine.filter(|number| answered(&make(*number))).count()
    };
    let (part, read) = (&part, std::sync::atomic::AtomicUsize::new(0));
    std::thread::scope(|scope| {
        for thread in 0..threads {
            let read = &read;
            scope.spawn(move || {
                read.fetch_add(part(thread), std::sync::atomic::Ordering::Relaxed);
            });
        }
    });
    let read = read.into_inner();
    println!("{read} of {count} byte strings are read");
    read
}

/// Every byte of every small program as every other byte, and every bit of some two hundred bytes
/// of each of the others.
#[test]
fn every_changed_byte_is_answered() {
    for program in programs() {
        let whole = &program.bytes;
        let small = whole.len() < 1000;
        let masks: Vec<u8> = if small {
            (1..=255).collect()
        } else {
            vec![1, 2, 4, 8, 16, 32, 64, 128]
        };
        let step = if small { 1 } else { whole.len() / 250 + 1 };
        let count = whole.len().div_ceil(step) * masks.len();
        all_answered(count, |number| {
            let mut bytes = whole.clone();
            bytes[number / masks.len() * step] ^= masks[number % masks.len()];
            bytes
        });
    }
}

/// The beginnings of every program, for a long one some two hundred of them: none but the whole
/// is read.
#[test]
fn every_beginning_is_refused() {
    for program in programs() {
        let step = program.bytes.len() / 250 + 1;
        let count = program.bytes.len().div_ceil(step);
        assert_eq!(
            all_answered(count, |number| program.bytes[..number * step].to_vec()),
            0
        );
    }
}

/// A fixed sequence of numbers (xorshift, by Marsaglia).
struct Numbers(u64);

impl Numbers {
    fn next(&mut self) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as usize
    }
    fn below(&mut self, bound: usize) -> usize {
        self.next() % bound
    }
}

/// Byte strings that a fixed sequence of numbers makes: small programs with a few places
/// changed, left out, doubled or filled from another program; and bytes that are small, as tags
/// and counts are.
#[test]
fn made_up_bytes_are_answered() {
    let small: Vec<Vec<u8>> = programs()
        .into_iter()
        .map(|program| program.bytes)
        .collect();
    let small: Vec<&Vec<u8>> = small.iter().filter(|bytes| bytes.len() < 1000).collect();
    let read = all_answered(100_000, |number| {
        let mut numbers = Numbers((number as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        if number.is_multiple_of(10) {
            return (0..numbers.below(200))
                .map(|_| (numbers.below(12) % 10) as u8)
                .collect();
        }
        let mut bytes = small[numbers.below(small.len())].clone();
        for _ in 0..=numbers.below(4) {
            let place = 1 + numbers.below(bytes.len() - 1);
            let end = bytes.len().min(place + numbers.below(12));
            match numbers.below(5) {
                0 => bytes[place] = numbers.below(12) as u8,
                1 => bytes[place] = numbers.below(256) as u8,
                2 => drop(bytes.drain(place..end.min(bytes.len() - 1))),
                3 => bytes.extend_from_within(place..end),
                _ => {
                    let other = small[numbers.below(small.len())];
                    let start = numbers.below(other.len());
                    let taken = &other[start..other.len().min(start + 12)];
                    bytes.splice(place..end, taken.iter().copied());
                }
            }
        }
        bytes
    });
    assert!(read > 1000, "too few of them are read to say anything");
}
