//! A command run as a program of its own on the files of a test.

use crate::Instance;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The code of the exit of a command, and what it said. It says what is done or rejected on its
/// output, and what is refused or failed among the errors: the other of the two has nothing.
pub fn ran(command: &mut Command) -> (i32, String) {
    let ran = command.output().expect("the command runs");
    let code = ran.status.code().expect("a code");
    let (said, nothing) = match code {
        0 | 1 => (ran.stdout, ran.stderr),
        _ => (ran.stderr, ran.stdout),
    };
    let text = |bytes| String::from_utf8(bytes).expect("text");
    let (said, nothing) = (text(said), text(nothing));
    assert_eq!(nothing, "", "beside {said}");
    (code, said)
}

/// The words that name what a proof is of: a release, an instance, a claim and the proof.
#[derive(Clone, Copy)]
pub struct Of<'a> {
    /// The folder of the release.
    pub release: &'a str,
    /// The digest of the instance.
    pub instance: &'a str,
    /// The file of the claim.
    pub claim: &'a str,
    /// The file of the proof.
    pub proof: &'a str,
}

impl<'a> Of<'a> {
    /// The words of some command.
    fn words(self, command: &'a str) -> Vec<&'a str> {
        let (release, instance) = (["--release", self.release], ["--instance", self.instance]);
        let (claim, proof) = (["--claim", self.claim], ["--proof", self.proof]);
        [&[command][..], &release, &instance, &claim, &proof].concat()
    }

    /// The words that verify the proof.
    pub fn verify(self) -> Vec<&'a str> {
        self.words("verify")
    }

    /// The words that make the proof with a prover from the file of a witness.
    pub fn prove(self, prover: &'a str, witness: &'a str) -> Vec<&'a str> {
        let more = ["--prover", prover, "--witness", witness];
        [&self.words("prove")[..], &more].concat()
    }
}

/// Make the proof of a case from files with the command `erat` on a release, and verify it. The
/// verdict is that of Lean, and the proof is the one that Lean has, but where the prover samples.
/// One with a byte more or a byte less is rejected. A proof that the verifier rejects is not given
/// out.
pub fn as_in_lean(
    erat: impl Fn(&[&str]) -> (i32, String),
    release: &str,
    files: &Files,
    case: &Instance,
) {
    let Instance { digest, prover, .. } = case;
    let (claim, proof) = (files.with("claim", &case.claim), files.at("proof"));
    let of = Of {
        release,
        instance: digest,
        claim: &claim,
        proof: &proof,
    };
    let verdict = |bytes: &[u8]| {
        let given = files.with("given", bytes);
        erat(
            &Of {
                proof: &given,
                ..of
            }
            .verify(),
        )
    };
    let made = erat(&of.prove(prover, &files.with("witness", &case.witness)));
    let rejected = (1, "rejected\n".into());
    if case.accepted {
        let proved = format!("proved\ninstance {digest}\nprover {prover}\n");
        assert_eq!(made, (0, proved), "{release}");
        let accepted = (0, format!("accepted\ninstance {digest}\n"));
        assert_eq!(erat(&of.verify()), accepted, "{release}");
        assert_eq!(verdict(&case.proof), accepted, "{release}");
        let made = fs::read(&proof).expect("a proof");
        assert_eq!(made == case.proof, !case.samples, "{release}: {digest}");
        assert_eq!(verdict(&[&made[..], &[0]].concat()), rejected, "{release}");
        assert_eq!(verdict(&made[..made.len() - 1]), rejected, "{release}");
    } else {
        assert_eq!(made, rejected, "{release}");
        assert_eq!(verdict(&case.proof), rejected, "{release}");
        assert!(!fs::exists(&proof).expect("a folder"), "{release}");
    }
}

/// The files of a test, in a folder of its own.
pub struct Files(PathBuf);

impl Files {
    /// The folder of a test in the one that Cargo has for files of tests, with nothing in it.
    pub fn new(tests: &str, test: &str) -> Self {
        let folder = Path::new(tests).join(test);
        let _ = fs::remove_dir_all(&folder);
        fs::create_dir_all(&folder).expect("a folder");
        Self(folder)
    }

    /// Where a file stands that may not be there.
    pub fn at(&self, name: &str) -> String {
        self.0.join(name).to_str().expect("a path of text").into()
    }

    /// The names of what stands in the folder, in their order.
    pub fn names(&self) -> Vec<String> {
        let found = fs::read_dir(&self.0).expect("a folder");
        let name = |one: std::io::Result<fs::DirEntry>| one.expect("a file").file_name();
        let text = |name: std::ffi::OsString| name.into_string().expect("a name of text");
        let mut names: Vec<_> = found.map(name).map(text).collect();
        names.sort();
        names
    }

    /// A file with some bytes.
    pub fn with(&self, name: &str, bytes: &[u8]) -> String {
        fs::write(self.0.join(name), bytes).expect("a file is written");
        self.at(name)
    }

    /// A release with some items and theorems, each a line.
    pub fn release(&self, name: &str, items: &str, theorems: &str) -> String {
        let folder = self.0.join(name);
        fs::create_dir_all(&folder).expect("a folder");
        fs::write(folder.join("items.txt"), items).expect("a file is written");
        fs::write(folder.join("theorems.txt"), theorems).expect("a file is written");
        self.at(name)
    }
}
