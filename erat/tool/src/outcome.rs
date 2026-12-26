//! How a command ends: the code of its exit and what it says.

use crate::refusal::Refusal;
use erat_run::{End, Refused};
use std::fmt::Display;

/// How a command ended, with what it says of that where it is not done.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// The proof is accepted, or what else was asked for is done, and it is said.
    Done,
    /// The verifier rejected the proof, or of the claim and the witness there comes no proof that
    /// it accepts.
    Rejected(String),
    /// Nothing was decided: what was given is not served here, or is above a limit.
    Refused(String),
    /// A file was not read or not written, what was done was not said, the system gave no random
    /// bytes, or a program stopped or faulted, as none of a published instance does.
    Failed(String),
}

impl Outcome {
    /// The code of the exit, which no two outcomes share.
    pub fn code(&self) -> u8 {
        match self {
            Self::Done => 0,
            Self::Rejected(_) => 1,
            Self::Refused(_) => 2,
            Self::Failed(_) => 3,
        }
    }

    /// The refusal for a reason.
    pub fn refused(why: impl Display) -> Self {
        Self::Refused(format!("refused: {why}"))
    }

    /// The failure for a reason.
    pub fn failed(why: impl Display) -> Self {
        Self::Failed(format!("failed: {why}"))
    }

    /// The outcome of a run that gave nothing. The program took the tag, the claim, and a proof or
    /// a witness, of which the first and any proof are strings of bytes.
    pub fn of_run(end: End) -> Self {
        match end {
            End::Reject => Self::Rejected("rejected".into()),
            End::Refused(Refused::Argument(1)) => {
                Self::refused("the claim is no value of its type")
            }
            End::Refused(Refused::Argument(_)) => {
                Self::refused("the witness is no value of its type")
            }
            end => Refusal::Run(end).into(),
        }
    }
}

impl From<Refusal> for Outcome {
    /// A program that stops or faults where its types are read fails as one that does in its run.
    /// A sample that the system does not give is nothing that the command refuses.
    fn from(why: Refusal) -> Self {
        match why {
            Refusal::Run(end @ (End::Stop | End::Fault(_))) => {
                Self::failed(format_args!("the program {end}"))
            }
            Refusal::Run(End::NoSample(why)) => Self::failed(why),
            why => Self::refused(why),
        }
    }
}
