//! What bytes of any origin can make the reader do: how deep it goes and how much it allocates.

mod support;

use erat_code::{Canonical, DEPTH, ReadError, Resolved, Words, decode, encode};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
};
use support::{file, programs};

// The allocator of this test program: the system's, with the bytes that each thread holds and the
// most that it held. It is a part of the test and of nothing that is shipped.
struct Counting;

thread_local! {
    static HELD: Cell<usize> = const { Cell::new(0) };
    static MOST: Cell<usize> = const { Cell::new(0) };
}

// SAFETY: each call is passed to the system's allocator as it came.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        HELD.set(HELD.get().wrapping_add(layout.size()));
        MOST.set(MOST.get().max(HELD.get()));
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        HELD.set(HELD.get().wrapping_sub(layout.size()));
        unsafe { System.dealloc(at, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The most that reading some bytes holds at once, with the answer.
fn read(bytes: &[u8]) -> (usize, Result<Resolved, ReadError>) {
    HELD.set(0);
    MOST.set(0);
    let answer = decode(bytes);
    (MOST.get(), answer)
}

/// The least definition, whose body holds these statements.
fn holding(count: u8, statements: &[u8]) -> Vec<u8> {
    [&[0; 14], &[count][..], statements, &[0; 6]].concat()
}

/// Every way in which a form of code holds one of its own type, `count` deep.
fn nested(count: usize) -> Vec<(&'static str, Vec<u8>)> {
    let between = |open: &[u8], core: &[u8], close: &[u8]| {
        [open.repeat(count), core.to_vec(), close.repeat(count)].concat()
    };
    // The least definition in hand up to what fills its slots, and the least package in hand up to
    // what fills its slots for packages.
    let (definition, package) = ([0; 18], [0; 19]);
    let expression = |inner: Vec<u8>| holding(1, &[&[0, 1, 1][..], &inner].concat());
    let size = |inner: Vec<u8>| holding(1, &[&[0, 2][..], &inner, &[4, 0]].concat());
    let of_type = |inner: Vec<u8>| holding(1, &[&[0][..], &inner, &[4, 0]].concat());
    let statement = |inner: Vec<u8>| holding(1, &inner);
    vec![
        (
            "the number of bits",
            expression(between(&[8], &[0, 0], &[])),
        ),
        (
            "a sum, on the left",
            expression(between(&[3], &[0, 0], &[0, 0])),
        ),
        (
            "a power, on the right",
            expression(between(&[7, 0, 0], &[0, 0], &[])),
        ),
        (
            "the exponent of a term",
            size(between(&[1, 1, 0], &[0], &[])),
        ),
        (
            "the position in a table",
            size(between(&[1, 1, 1, 2, 0], &[0], &[0])),
        ),
        (
            "the body of a sum",
            size(between(&[1, 1, 1, 3], &[0], &[0, 0])),
        ),
        ("the item of a sequence", of_type(between(&[5], &[0], &[0]))),
        ("a tuple", of_type(between(&[6, 1], &[0], &[]))),
        ("a variant", of_type(between(&[7, 1], &[0], &[]))),
        (
            "a type of a handle",
            of_type(between(&[9, 0, 0, 1], &[0], &[])),
        ),
        (
            "an arm",
            statement(between(&[4, 0, 0, 0, 1, 1], &[3, 0], &[0])),
        ),
        (
            "a loop",
            statement(between(&[5, 0, 0, 0, 0, 0, 0, 1], &[3, 0], &[0])),
        ),
        (
            "a search",
            statement(between(&[6, 0, 0, 0, 0, 0, 0, 1], &[3, 0], &[0])),
        ),
        (
            "a run",
            statement(between(&[7, 0, 1], &[3, 0], &[0, 0, 0, 0, 0])),
        ),
        ("a filler", {
            let open = [&definition[..], &[1]].concat();
            [&[0][..], &between(&open, &[0; 20], &[0, 0])].concat()
        }),
        ("a package in a package", {
            let open = [&package[..], &[1]].concat();
            [&[0; 20], &[1][..], &between(&open, &[0; 20], &[0]), &[0]].concat()
        }),
    ]
}

/// Do all that recurses over a tree.
fn use_all(code: &Resolved) {
    let mut words = String::new();
    code.words(&mut words);
    assert!(!words.is_empty());
    assert!(code.clone() == *code);
    assert!(!format!("{code:?}").is_empty());
}

/// Each way of nesting is read up to a depth and refused beyond it, however deep, and what is
/// read can be used: all in the stack that a thread has where nothing is said of it.
#[test]
fn nesting_is_read_to_a_depth_and_refused_beyond_it() {
    let usual = std::thread::Builder::new().stack_size(2 << 20);
    let work = usual.spawn(|| {
        for place in 0..nested(0).len() {
            let deepest = (0..=DEPTH)
                .take_while(|count| {
                    let (what, bytes) = &nested(*count)[place];
                    match decode::<Resolved>(bytes) {
                        Ok(code) => {
                            assert!(encode(&code) == *bytes, "{what}, {count} deep: other bytes");
                            true
                        }
                        Err(why) => {
                            assert_eq!(why, ReadError::TooDeep, "{what}, {count} deep");
                            false
                        }
                    }
                })
                .count()
                - 1;
            let (what, bytes) = &nested(deepest)[place];
            println!("{what}: read {deepest} deep");
            // What the documentation of `DEPTH` says of a branch and of a filler.
            match *what {
                "an arm" => assert_eq!(deepest, 61),
                "a filler" => assert_eq!(deepest, 124),
                _ => {}
            }
            assert!(
                (DEPTH / 5..DEPTH).contains(&deepest),
                "{what}: {deepest} deep"
            );
            use_all(&decode(bytes).expect("the deepest that is read"));
            for count in [deepest + 1, 2 * DEPTH, 100_000] {
                let refused = decode::<Resolved>(&nested(count)[place].1);
                assert_eq!(refused, Err(ReadError::TooDeep), "{what}, {count} deep");
            }
        }
    });
    work.expect("a thread")
        .join()
        .expect("the reader stays within the stack");
}

/// The bytes of a natural of so many digits.
fn digits(count: usize) -> Vec<u8> {
    let mut digits = vec![255; count];
    digits[count - 1] = 127;
    digits
}

/// At every place of a program, or at some two hundred places of a long one, a natural that is
/// far above the bytes left is put for the byte there. Whatever it is read as, reading holds no
/// more than it does for as many bytes that claim nothing: `PER_BYTE` for each, which is what the
/// values that were read take.
#[test]
fn a_claimed_length_allocates_nothing() {
    const PER_BYTE: usize = 400;
    let mut most = 0.0_f64;
    for program in programs() {
        let step = program.bytes.len() / 200 + 1;
        for place in (1..program.bytes.len()).step_by(step) {
            // 2^14 - 1, 2^63 - 1 and 2^70 - 1.
            for claim in [2, 9, 10] {
                let (before, after) = program.bytes.split_at(place);
                let bytes = [before, &digits(claim), &after[1..]].concat();
                let (held, _) = read(&bytes);
                assert!(
                    held <= PER_BYTE * bytes.len(),
                    "{}, {place}: {held}",
                    program.name
                );
            }
        }
        let (held, answer) = read(&program.bytes);
        assert!(answer.is_ok());
        most = most.max(held as f64 / program.bytes.len() as f64);
    }
    println!("a program takes at most {most:.0} bytes for each of its bytes");

    // A count alone, with no item after it, takes no more than reading the version does.
    let (version, _) = read(&[0]);
    for claim in [2, 9, 10, 1000] {
        let (held, answer) = read(&[&[0][..], &digits(claim)].concat());
        assert_eq!(answer, Err(ReadError::Truncated));
        assert_eq!(held, version, "a count of {claim} digits");
    }
    for long in [100_usize, 10_000, 1_000_000] {
        // As many types of parameters as there are bytes left, of which the first has no case.
        let mut bytes = vec![0; 10];
        let mut count = long;
        while count >= 128 {
            bytes.push((count % 128) as u8 | 128);
            count /= 128;
        }
        bytes.push(count as u8);
        bytes.extend(vec![99; long]);
        let (held, answer) = read(&bytes);
        assert!(
            matches!(answer, Err(ReadError::UnknownTag { kind: "type", .. })),
            "{answer:?}"
        );
        assert!(held < 1000, "{held} bytes held for a count of {long}");
    }
}

/// What takes the most for its bytes: long lists of the smallest items.
#[test]
fn what_is_held_grows_with_the_bytes() {
    let mut most = 0;
    for (what, item) in [
        ("types", &[0][..]),
        ("statements", &[3, 0]),
        ("sizes", &[0]),
    ] {
        for count in [127_usize, 100_000] {
            let mut length = vec![];
            num_bigint::BigUint::from(count).write(&mut length);
            let items = [length, item.repeat(count)].concat();
            let bytes = match what {
                "types" => holding(1, &[&[0, 6][..], &items, &[4, 0]].concat()),
                "statements" => [&[0; 14][..], &items, &[0; 6]].concat(),
                _ => holding(1, &[&[1, 0, 0][..], &items, &[0]].concat()),
            };
            let (held, answer) = read(&bytes);
            assert!(answer.is_ok(), "{what}: {answer:?}");
            println!("{count} {what}: {} bytes held for each", held / bytes.len());
            most = most.max(held / bytes.len());
        }
    }
    assert!(most <= 1000, "{most} bytes held for each byte");
}

/// The canonical bytes of a natural.
fn stored(value: u128) -> Vec<u8> {
    let mut bytes = vec![];
    num_bigint::BigUint::from(value).write(&mut bytes);
    bytes
}

/// A refusal is printed in a line, however long the natural is that it holds.
#[test]
fn a_refusal_is_printed_in_a_line() {
    let long = digits(1_000_000);
    let version = decode::<Resolved>(&long).expect_err("another version");
    let tag = decode::<Resolved>(&holding(1, &long)).expect_err("no such tag");
    assert!(matches!(version, ReadError::Version(_)));
    assert!(matches!(tag, ReadError::UnknownTag { .. }));
    for refusal in [version, tag] {
        for text in [refusal.to_string(), format!("{refusal:?}")] {
            assert!(text.len() < 100, "{} letters", text.len());
            assert!(text.contains("7000000 bits"), "{text}");
        }
    }
    let short = ReadError::Version(1_000_000_u32.into());
    assert_eq!(short.to_string(), "the bytes are of the version 1000000");
}

/// The refusals that no damaged copy of the cases is sure to show, by the names that Lean gives.
#[test]
fn a_refusal_says_why() {
    let least = decode::<Resolved>(&holding(0, &[]));
    assert!(least.is_ok());
    let least_after_version = holding(0, &[])[1..].to_vec();
    let cases = [
        (vec![], ReadError::Truncated),
        (vec![0], ReadError::Truncated),
        (vec![128, 0], ReadError::LongNatural),
        (vec![128, 128], ReadError::Truncated),
        (vec![1], ReadError::Version(1_u8.into())),
        // Versions of any size, before the least definition.
        (
            [stored(1_000_000), least_after_version.clone()].concat(),
            ReadError::Version(1_000_000_u32.into()),
        ),
        (
            [stored(1 << 100), least_after_version].concat(),
            ReadError::Version((1_u128 << 100).into()),
        ),
        // As many statements as bytes left, and one more: a count is refused before an item is
        // read.
        (
            [&[0; 14][..], &[1, 99]].concat(),
            ReadError::UnknownTag {
                kind: "statement",
                tag: 99_u8.into(),
            },
        ),
        ([&[0; 14][..], &[2, 99]].concat(), ReadError::Truncated),
        (
            [holding(0, &[]), vec![7, 7]].concat(),
            ReadError::Trailing(2),
        ),
        (
            holding(1, &[3, 2]),
            ReadError::UnknownTag {
                kind: "exit",
                tag: 2_u8.into(),
            },
        ),
        (
            holding(1, &[128, 2]),
            ReadError::UnknownTag {
                kind: "statement",
                tag: 256_u16.into(),
            },
        ),
    ];
    for (bytes, why) in cases {
        assert_eq!(decode::<Resolved>(&bytes), Err(why.clone()), "{bytes:?}");
        assert!(!why.to_string().is_empty());
    }
    assert!(
        !file("read.txt").contains("notText"),
        "Lean refuses code for its text"
    );
}
