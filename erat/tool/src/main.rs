//! The command `erat`: a proof made, a proof verified, an instance shown, and a release checked.
//!
//! The code of the exit is the answer: 0 accepted or done, 1 rejected, 2 refused, which is no
//! verdict, and 3 failed, as any other code is.

#![forbid(unsafe_code)]

use erat::{Outcome, run};
use std::io::Write as _;
use std::process::ExitCode;

fn main() -> ExitCode {
    let words = std::env::args_os()
        .skip(1)
        .map(std::ffi::OsString::into_string);
    let mut outcome = match words.collect::<Result<Vec<_>, _>>() {
        Ok(words) => run(&words),
        Err(_) => Outcome::refused("a word of the command is no text"),
    };
    // What is done is done where it is said. Any other outcome is its code, also where nothing is
    // written.
    if let Outcome::Done(said) = &outcome
        && let Err(why) = writeln!(std::io::stdout(), "{said}")
    {
        outcome = Outcome::failed(format_args!("what is said is not written: {why}"));
    }
    let _ = match &outcome {
        Outcome::Done(_) => Ok(()),
        Outcome::Rejected(said) => writeln!(std::io::stdout(), "{said}"),
        Outcome::Refused(why) | Outcome::Failed(why) => writeln!(std::io::stderr(), "{why}"),
    };
    ExitCode::from(outcome.code())
}
