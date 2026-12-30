//! The repeated round, as `repeated_round.quod` says and deploys it: a claim is a Boolean, which
//! holds where it is true. In each round the prover says a natural up to some top, the verifier
//! draws one, and a false claim becomes true where the two are the same.

use crate::line::{Line, frame};
use std::hint::black_box;

/// The purpose that the text gives the line.
const PURPOSE: &[u8] = &[2];

/// The bytes that a coin is read from.
const SLOT: usize = 1;

/// The size of an instance.
#[derive(Clone, Copy, Debug)]
pub struct Rounds {
    /// How many rounds there are.
    pub count: usize,
    /// The greatest natural that is said or drawn.
    pub top: usize,
}

/// The claim that some bytes are, if they are one.
fn claimed(bytes: &[u8]) -> Option<bool> {
    match bytes {
        [0] => Some(false),
        [1] => Some(true),
        _ => None,
    }
}

/// The frame at the front of some bytes and what comes after it, if the frame has fewer than 128
/// bytes. A longer one is no natural that a round could have.
fn message(proof: &[u8]) -> Option<(&[u8], &[u8])> {
    match proof {
        [count @ ..128, rest @ ..] => rest.split_at_checked(usize::from(*count)),
        _ => None,
    }
}

impl Rounds {
    /// The natural up to the top that some bytes are, if they are one: its digits in base 128, the
    /// lowest first, with 128 added to each but the last. The last is 0 only where it is alone.
    fn natural(self, bytes: &[u8]) -> Option<usize> {
        let (last, front) = bytes.split_last()?;
        if *last > 127 || *last == 0 && !front.is_empty() {
            return None;
        }
        let mut value = usize::from(*last);
        for digit in front.iter().rev() {
            let digit = digit.checked_sub(128)?;
            value = value.checked_mul(128)?.checked_add(usize::from(digit))?;
        }
        (value <= self.top).then_some(value)
    }

    /// The natural that is drawn after what was said, if a byte gives each one alike or nearly.
    fn drawn(self, line: &Line) -> Option<usize> {
        let size = self.top + 1;
        let given = 256 % size == 0 || size <= 16;
        given.then(|| usize::from(line.reply(1)[0]) % size)
    }

    fn line(self, instance: &[u8; 32], claim: &[u8]) -> Line {
        Line::new(PURPOSE, SLOT, instance, &[self.count, self.top], claim)
    }

    /// A proof of a claim, which is accepted where the claim is true. In each round it says the
    /// witness. There is no proof where the claim or the witness is no value.
    pub fn prove(self, instance: &[u8; 32], claim: &[u8], witness: &[u8]) -> Option<Vec<u8>> {
        let mut running = claimed(claim)?;
        let guess = self.natural(witness)?;
        let mut line = self.line(instance, claim);
        let mut proof = vec![];
        for _ in 0..self.count {
            frame(witness, &mut proof);
            line.hear(witness);
            running |= self.drawn(&line)? == guess;
        }
        // The prover of the text hears each coin and has the claim that comes out of each round,
        // and says nothing of them. This one works them out too, and the compiler is not to see
        // that nobody asks.
        black_box(running);
        Some(proof)
    }

    /// Whether a proof of a claim is accepted. There is no verdict where the claim is no value.
    pub fn verify(self, instance: &[u8; 32], claim: &[u8], proof: &[u8]) -> Option<bool> {
        let claimed = claimed(claim)?;
        let accepted = || {
            let (mut running, mut rest) = (claimed, proof);
            let mut line = self.line(instance, claim);
            for _ in 0..self.count {
                let (said, after) = message(rest)?;
                let value = self.natural(said)?;
                line.hear(said);
                running |= self.drawn(&line)? == value;
                rest = after;
            }
            Some(running && rest.is_empty())
        };
        Some(accepted().unwrap_or(false))
    }
}
