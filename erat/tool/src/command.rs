//! The command: what its words ask for.

use crate::file;
use crate::instance::Instance;
use crate::outcome::Outcome;
use crate::refusal::Refusal;
use crate::release::{Goal, ITEMS, MOST_TEXT, Release, THEOREMS, Theorem, theorems};
use crate::sample::System;
use crate::show;
use erat_code::Digest;
use erat_run::Limit;
use std::fmt::Display;
use std::io::Write;
use std::path::Path;

/// How the command is called.
const USAGE: &str = "\
erat verify --release DIR --instance 0x… --claim FILE --proof FILE [--limit BYTES]
erat prove  --release DIR --instance 0x… --prover 0x… --claim FILE --witness FILE --proof FILE \
[--limit BYTES]
erat show   --release DIR --instance 0x…
erat check  --release DIR
erat help";

/// What a user of the command is to know of it: what stands before [`UNASKED`] and what after it.
const HELP: [&str; 2] = [
    "\
verify  says whether the verifier of an instance accepts a proof of a claim
prove   writes a proof of a claim to a new file, where the verifier accepts it
show    says what an instance is, and which theorems the release names for it
check   asks that each theorem of a release leads to an instance that is served

The code of the exit is 0 where a proof is accepted or a command is done, 1 where a proof is
rejected, 2 where nothing is decided, and 3 where a file is not read or written, what is done is not
said, the system gives no random bytes, or a program fails. Any other code is no answer.

A digest says which program is run, and what an accepted proof says. Give one that stands in the
statement of a theorem: the command does not know whether a digest does, and the theorems that a
release names are not looked up. A theorem asks more of an instance than any command does. Not
asked here is",
    "\
An instance where one of these does not hold is run all the same, and may accept anything.

That a program is run here as Lean means it is compared on cases and not proved. That SHA-256 is as
good as the random function of a theorem is assumed.

A prover is given the witness, which may be a secret key. A theorem of completeness does not say
what a proof tells of it. How long `prove` runs and what stands in its memory tell of the witness
and of the samples: the arithmetic here does not take the same time for each value, neither for a
product nor for a power by a secret scalar. Run it where nobody else can measure the one or read
the other.

The limit bounds each natural of an instance and each argument of its units, and the numbers and the
strings of a run. It is 1 MiB where none is given. How long an instance takes to open and to run,
and how much memory, rests on what its digest leads to. The digests that `check` starts from are
those that the release names.",
];

/// What `check` says before [`UNASKED`].
const BEFORE_UNASKED: &str = "\
not asked here of an instance, which may accept anything where one of these does not hold:";

/// What a theorem asks of an instance and no command does. The guide has it beside all that a
/// theorem asks (`docs/development.md`).
const UNASKED: &str = "\
- that the programs are code which Lean's check takes;
- that the deployment carries the verifier: that it is what the line makes of some programs, with
  the purpose, the format and the checks of the commitments that the deployment names;
- that Lean's library has the units, each for its part, at its arguments and with its meaning, and
  that they declare what the release says;
- that what the units declare is one vocabulary with the kinds of messages, where each kind gives
  the function that reads it the static arguments that it takes and has the types that it has there,
  all of them declared and well formed over its own numbers and types, an answer that has a value,
  and no handle, and that Lean's library gives it a model;
- that each run of the verifier ends with an acceptance or a rejection.";

/// The limit of an instance and its runs where the command names none: 1 MiB.
const LIMIT: Limit = Limit(1 << 20);

/// The options of a command, each with its value.
struct Options<'a>(Vec<(&'a str, &'a str)>);

impl<'a> Options<'a> {
    /// The options that words are: each of those that a command needs once, and each of those that
    /// it may have at most once.
    fn read(words: &'a [String], needs: &[&str], may: &[&str]) -> Result<Self, Outcome> {
        let mut options = vec![];
        let (pairs, rest) = words.as_chunks::<2>();
        let mut known = rest.is_empty();
        for [name, value] in pairs {
            let name = name.strip_prefix("--").unwrap_or_default();
            known &= needs.contains(&name) || may.contains(&name);
            known &= options.iter().all(|(other, _)| *other != name);
            options.push((name, value.as_str()));
        }
        let given = |name: &&str| options.iter().any(|(other, _)| other == name);
        if known && needs.iter().all(given) {
            Ok(Self(options))
        } else {
            Err(usage())
        }
    }

    fn find(&self, name: &str) -> Option<&'a str> {
        let found = self.0.iter().find(|(other, _)| *other == name);
        found.map(|(_, value)| *value)
    }

    fn value(&self, name: &str) -> Result<&'a str, Outcome> {
        self.find(name).ok_or_else(usage)
    }

    fn digest(&self, name: &str) -> Result<Digest, Outcome> {
        let form = "`0x` and 64 hexadecimal digits in lower case";
        Digest::named(self.value(name)?)
            .ok_or_else(|| Outcome::refused(format_args!("--{name} is to be a digest, {form}")))
    }

    fn limit(&self) -> Result<Limit, Outcome> {
        match self.find("limit").map(str::parse) {
            None => Ok(LIMIT),
            Some(Ok(limit)) => Ok(Limit(limit)),
            Some(Err(_)) => Err(Outcome::refused("--limit is to be a number of bytes")),
        }
    }

    /// The text of a file of the release.
    fn text(&self, name: &str) -> Result<String, Outcome> {
        file::text(&Path::new(self.value("release")?).join(name), MOST_TEXT)
    }

    fn release(&self) -> Result<Release, Outcome> {
        Ok(Release::read(&self.text(ITEMS)?)?)
    }

    fn theorems(&self) -> Result<Vec<Theorem>, Outcome> {
        Ok(theorems(&self.text(THEOREMS)?)?)
    }

    /// The bytes of the file that an option names, no more than the limit of the run.
    fn file(&self, name: &str, limit: Limit) -> Result<Vec<u8>, Outcome> {
        file::read(Path::new(self.value(name)?), limit.0)
    }
}

fn usage() -> Outcome {
    Outcome::refused(format_args!(
        "the words are none of these commands\n{USAGE}"
    ))
}

/// Say what is done. It is done only where it is said. It is said in one write, so that an output
/// that takes the first line takes the others.
fn say(out: &mut dyn Write, said: impl Display) -> Result<(), Outcome> {
    let said = format!("{said}\n");
    let told = out.write_all(said.as_bytes()).and_then(|()| out.flush());
    told.map_err(|why| Outcome::failed(format_args!("what is said is not written: {why}")))
}

/// Do what the words of a command ask for, and say on the output what is done. What any other
/// outcome says is left to the caller.
pub fn run(words: &[String], out: &mut dyn Write) -> Outcome {
    let done = match words.split_first() {
        Some((command, rest)) => match command.as_str() {
            "verify" => verify(rest, out),
            "prove" => prove(rest, out),
            "show" => shown(rest, out),
            "check" => check(rest, out),
            "help" if rest.is_empty() => {
                let [before, after] = HELP;
                let told = format!("{USAGE}\n\n{before}\n\n{UNASKED}\n\n{after}");
                say(out, told)
            }
            _ => Err(usage()),
        },
        None => Err(usage()),
    };
    done.err().unwrap_or(Outcome::Done)
}

fn verify(words: &[String], out: &mut dyn Write) -> Result<(), Outcome> {
    let needs = ["release", "instance", "claim", "proof"];
    let options = Options::read(words, &needs, &["limit"])?;
    let (digest, limit) = (options.digest("instance")?, options.limit()?);
    let instance = Instance::open(&options.release()?, digest, limit)?;
    let (claim, proof) = (options.file("claim", limit)?, options.file("proof", limit)?);
    let verdict = instance.verify(&claim, &proof);
    verdict.map_err(Outcome::of_run)?;
    say(out, format_args!("accepted\ninstance {digest}"))
}

fn prove(words: &[String], out: &mut dyn Write) -> Result<(), Outcome> {
    let needs = ["release", "instance", "prover", "claim", "witness", "proof"];
    let options = Options::read(words, &needs, &["limit"])?;
    let (digest, limit) = (options.digest("instance")?, options.limit()?);
    let prover = options.digest("prover")?;
    let path = Path::new(options.value("proof")?);
    file::can_be_made(path)?;
    let release = options.release()?;
    let instance = Instance::open(&release, digest, limit)?;
    let code = instance.prover(&release, &prover)?;
    let (claim, witness) = (
        options.file("claim", limit)?,
        options.file("witness", limit)?,
    );
    let proof = instance
        .prove(&code, &mut System, [&claim, &witness])
        .map_err(Outcome::of_run)?;
    // A proof that the verifier does not accept is not given out: the prover makes one of a claim
    // that is false as well.
    let verdict = instance.verify(&claim, &proof);
    verdict.map_err(Outcome::of_run)?;
    file::write(path, &proof)?;
    let proved = format!("proved\ninstance {digest}\nprover {prover}");
    say(out, proved).inspect_err(|_| file::take_back(path))
}

fn shown(words: &[String], out: &mut dyn Write) -> Result<(), Outcome> {
    let options = Options::read(words, &["release", "instance"], &[])?;
    let digest = options.digest("instance")?;
    let instance = Instance::open(&options.release()?, digest, LIMIT)?;
    let theorems = options.theorems()?;
    say(out, show::instance(&instance, &theorems)?)
}

fn check(words: &[String], out: &mut dyn Write) -> Result<(), Outcome> {
    let options = Options::read(words, &["release"], &[])?;
    let (release, theorems) = (options.release()?, options.theorems()?);
    if theorems.is_empty() {
        return Err(Refusal::NoTheorem.into());
    }
    for theorem in &theorems {
        let instance = Instance::open(&release, theorem.instance, LIMIT)?;
        if let Goal::Complete(prover) = &theorem.goal {
            instance.prover(&release, prover)?;
        }
    }
    if let Some(digest) = release.unused() {
        return Err(Refusal::Unused(digest).into());
    }
    let instances = theorems.iter().map(|theorem| theorem.instance);
    let named = show::named(instances, theorems.iter());
    let whole = format!("whole\n{BEFORE_UNASKED}\n{UNASKED}\n{named}");
    say(out, whole)
}
