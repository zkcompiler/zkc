//! The line of a proof, and the bytes that a coin is read from: the unit `transport` of version 1
//! with SHA-256, under the key `line`.

use sha2::{Digest, Sha256};

/// Append a natural in base 128, the lowest digit first.
pub fn natural(mut value: usize, to: &mut Vec<u8>) {
    while value >= 128 {
        to.push((value % 128) as u8 + 128);
        value /= 128;
    }
    to.push(value as u8);
}

/// Append the number of some bytes, and the bytes.
pub fn frame(bytes: &[u8], to: &mut Vec<u8>) {
    natural(bytes.len(), to);
    to.extend(bytes);
}

/// The bytes that say which instance and claim a proof is for, and then each message so far. No
/// question goes through the full pieces of an earlier one again.
pub struct Line {
    /// How many bytes a coin is read from.
    pub slot: usize,
    /// The most coins of the instance that are drawn with no message between them.
    coins: usize,
    /// The hash of a question up to the last full piece of the line.
    front: Sha256,
    /// What the line has after that piece.
    left: Vec<u8>,
}

impl Line {
    /// The line before the first message, for a purpose and a slot, which is the number of bytes
    /// that a coin is read from. The instance draws one coin at a time.
    pub fn new(
        purpose: &[u8],
        slot: usize,
        instance: &[u8; 32],
        naturals: &[usize],
        claim: &[u8],
    ) -> Self {
        let tag = Sha256::new().chain_update([0, 6]).chain_update(instance);
        let (mut numbers, mut given, mut left) = (vec![], vec![], vec![]);
        for value in naturals {
            let mut digits = vec![];
            natural(*value, &mut digits);
            frame(&digits, &mut numbers);
        }
        frame(&tag.finalize(), &mut given);
        frame(&numbers, &mut given);
        frame(claim, &mut given);
        frame(purpose, &mut left);
        frame(&given, &mut left);

        let (mut operation, mut front) = (vec![], vec![]);
        frame(b"line", &mut operation);
        frame(b"transport", &mut operation);
        // The version of the unit, and the number of its arguments, which is the slot alone.
        operation.extend([1, 1]);
        natural(slot, &mut operation);
        // The operation is one that the unit declares.
        operation.push(0);
        frame(b"line.hash", &mut operation);
        frame(&operation, &mut front);
        let front = Sha256::new().chain_update(front);
        let mut line = Self {
            slot,
            coins: 1,
            front,
            left,
        };
        line.hash_full_pieces();
        line
    }

    /// The line of an instance that draws up to so many coins with no message between them.
    pub fn in_blocks(self, coins: usize) -> Self {
        Self { coins, ..self }
    }

    fn hash_full_pieces(&mut self) {
        let (full, left) = self.left.as_chunks::<127>();
        for piece in full {
            self.front.update([127]);
            self.front.update(piece);
        }
        self.left = left.to_vec();
    }

    /// Put a message at the end.
    pub fn hear(&mut self, message: &[u8]) {
        frame(message, &mut self.left);
        self.hash_full_pieces();
    }

    /// The bytes that so many coins are read from here, one after the other. The hash is asked for
    /// as many bytes as the most coins need, and gives the same first ones for each number of
    /// coins.
    pub fn reply(&self, coins: usize) -> Vec<u8> {
        let mut rest = vec![];
        // The last piece of the line.
        frame(&self.left, &mut rest);
        // No static naturals and no static types.
        rest.extend([0, 0]);
        natural(self.slot * self.coins, &mut rest);
        let asked = self.front.clone().chain_update(rest);
        let block = |at: u32| asked.clone().chain_update(at.to_be_bytes()).finalize();
        (0..).flat_map(block).take(self.slot * coins).collect()
    }
}
