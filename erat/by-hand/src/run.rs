//! The two sides of a run over the line, where each message is some elements of a field and each
//! coin is one.

use crate::field::{ELEMENT, Field};
use crate::line::{Line, frame, natural};

/// The elements that some bytes are, one after the other, if they are elements.
pub fn elements<F: Field>(bytes: &[u8]) -> Option<Vec<F>> {
    bytes.chunks(ELEMENT).map(F::read).collect()
}

/// The coin after what was said.
fn coin<F: Field>(line: &Line) -> F {
    F::coin(&line.reply())
}

/// The side of the prover.
pub struct Prover {
    line: Line,
    proof: Vec<u8>,
}

impl Prover {
    /// The prover before its first message.
    pub fn new(line: Line) -> Self {
        Self {
            line,
            proof: vec![],
        }
    }

    /// Say some elements in one message.
    pub fn say<F: Field>(&mut self, elements: &[F]) {
        let mut message = vec![];
        elements.iter().for_each(|one| one.write(&mut message));
        self.line.hear(&message);
        frame(&message, &mut self.proof);
    }

    /// The coin here.
    pub fn coin<F: Field>(&self) -> F {
        coin(&self.line)
    }

    /// The proof, which is what was said.
    pub fn proof(self) -> Vec<u8> {
        self.proof
    }
}

/// The side of the verifier.
pub struct Verifier<'p> {
    line: Line,
    /// What the proof has left.
    rest: &'p [u8],
}

impl<'p> Verifier<'p> {
    /// The verifier of a proof before the first message.
    pub fn new(line: Line, proof: &'p [u8]) -> Self {
        Self { line, rest: proof }
    }

    /// The next message, if it is so many elements.
    pub fn hear<F: Field>(&mut self, count: usize) -> Option<Vec<F>> {
        let mut front = vec![];
        natural(count * ELEMENT, &mut front);
        let said = self.rest.strip_prefix(&front[..])?;
        let (message, rest) = said.split_at_checked(count * ELEMENT)?;
        self.line.hear(message);
        self.rest = rest;
        elements(message)
    }

    /// The coin here.
    pub fn coin<F: Field>(&self) -> F {
        coin(&self.line)
    }

    /// Whether the proof has no message more.
    pub fn is_at_the_end(&self) -> bool {
        self.rest.is_empty()
    }
}
