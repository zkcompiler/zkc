//! The two sides of a run over the line, where the claim is some elements of a field, there is no
//! witness, each message is some elements and each coin is one.

use crate::field::{ELEMENT, Field};
use crate::line::{Line, SLOT, frame, natural};

/// A protocol whose claim is some elements of a field, at an instance of its scheme.
pub trait Protocol: Copy {
    /// What a claim says.
    type Claim<F: Field>;

    /// What some elements say, if they are a claim.
    fn claim<F: Field>(self, elements: Vec<F>) -> Option<Self::Claim<F>>;

    /// The line before the first message.
    fn line(self, instance: &[u8; 32], claim: &[u8]) -> Line;

    /// What the prover does.
    fn prove<F: Field>(self, claim: Self::Claim<F>, run: &mut Prover);

    /// Whether the verifier accepts what it hears. There is no answer where a message is missing
    /// or has another form.
    fn verify<F: Field>(self, claim: Self::Claim<F>, run: &mut Verifier<'_>) -> Option<bool>;
}

/// A proof of a claim, which is accepted where the claim is true. The witness has no bytes. There
/// is no proof where the claim or the witness is no value.
pub fn prove<F: Field>(
    protocol: impl Protocol,
    instance: &[u8; 32],
    claim: &[u8],
    witness: &[u8],
) -> Option<Vec<u8>> {
    let said = protocol.claim::<F>(elements(claim)?)?;
    if !witness.is_empty() {
        return None;
    }
    let mut run = Prover {
        line: protocol.line(instance, claim),
        proof: vec![],
    };
    protocol.prove(said, &mut run);
    Some(run.proof)
}

/// Whether a proof of a claim is accepted. There is no verdict where the claim is no value.
pub fn verify<F: Field>(
    protocol: impl Protocol,
    instance: &[u8; 32],
    claim: &[u8],
    proof: &[u8],
) -> Option<bool> {
    let said = protocol.claim::<F>(elements(claim)?)?;
    let mut run = Verifier {
        line: protocol.line(instance, claim),
        rest: proof,
    };
    let accepted = protocol.verify(said, &mut run).unwrap_or(false);
    Some(accepted && run.rest.is_empty())
}

/// The elements that some bytes are, one after the other, if they are elements.
fn elements<F: Field>(bytes: &[u8]) -> Option<Vec<F>> {
    bytes.chunks(ELEMENT).map(F::read).collect()
}

/// The coin after what was said.
fn coin<F: Field>(line: &Line) -> F {
    F::coin(&line.reply(1))
}

/// So many coins after what was said, with no message between them.
fn coins<F: Field>(line: &Line, count: usize) -> Vec<F> {
    let given = line.reply(count);
    given.chunks(SLOT).map(F::coin).collect()
}

/// The side of the prover.
pub struct Prover {
    line: Line,
    /// What was said.
    proof: Vec<u8>,
}

impl Prover {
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

    /// So many coins here, one after the other.
    pub fn coins<F: Field>(&self, count: usize) -> Vec<F> {
        coins(&self.line, count)
    }
}

/// The side of the verifier.
pub struct Verifier<'p> {
    line: Line,
    /// What the proof has left.
    rest: &'p [u8],
}

impl Verifier<'_> {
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

    /// So many coins here, one after the other.
    pub fn coins<F: Field>(&self, count: usize) -> Vec<F> {
        coins(&self.line, count)
    }
}
