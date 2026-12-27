//! What the command reads and writes, on instances of a few statements: the bytes of its files,
//! files that are too long or not regular, the file of a proof, and what it says.

use erat_cases::build::{
    body, called, compute, doing, empty, literal, positions, program, rows, size, tuple,
};
use erat_cases::command::{Files, Of, ran};
use erat_cases::release::{Items, instance};
use erat_cases::runs::key;
use erat_code::{
    BranchForm, Bytes, Canonical, Exit, OperationKey, Resolved, Statement, StaticArgs, Ty,
    natural_prefix,
};
use std::collections::BTreeSet;
use std::fs::{self, File};
#[cfg(unix)]
use std::os::{fd::OwnedFd, unix::net::UnixDatagram};
use std::process::{Command, Stdio};

fn command() -> Command {
    Command::new(env!("CARGO_BIN_EXE_erat"))
}

fn erat(words: &[&str]) -> (i32, String) {
    ran(command().args(words))
}

fn files(test: &str) -> Files {
    Files::new(env!("CARGO_TARGET_TMPDIR"), test)
}

/// The format of a string of bytes.
fn string(bytes: &[u8]) -> Vec<u8> {
    let mut out = vec![];
    Bytes(bytes.to_vec()).write(&mut out);
    out
}

/// A verifier of a claim that does something and accepts.
fn verifier(claim: Ty, statements: Vec<Statement>) -> Resolved {
    let mut code = doing(Ty::Bytes, 0, statements);
    code.code.signature.parameters = vec![Ty::Bytes, claim, Ty::Bytes];
    code
}

/// A prover of a claim whose proof is what its last statement gives, or else its witness, which is
/// a string of bytes.
fn prover(claim: Ty, statements: Vec<Statement>) -> Resolved {
    let mut code = program(Ty::Bytes, 0, statements);
    code.code.signature.parameters = vec![Ty::Bytes, claim, Ty::Bytes];
    code
}

fn exit(which: Exit) -> Statement {
    Statement::Exit { which }
}

/// The statements that reject where the proof is not the claim.
fn same() -> Vec<Statement> {
    let equal = called("data.eq", vec![], vec![Ty::Bytes], &[0, 1]);
    let branch = Statement::Branch {
        r#type: empty(),
        form: BranchForm::Boolean,
        subject: 0_u8.into(),
        arms: vec![
            body(vec![exit(Exit::Reject)]),
            body(vec![compute(empty(), tuple(&[]))]),
        ],
    };
    vec![compute(Ty::Bool, equal), branch]
}

/// The statement that asks for a sample of a type.
fn sample(ty: Ty) -> Statement {
    Statement::Op {
        r#type: ty.clone(),
        key: OperationKey::Declared { key: key("sample") },
        statics: StaticArgs {
            naturals: vec![],
            families: vec![ty],
        },
        arguments: positions(&[]),
    }
}

/// A release of one instance and a prover, with their digests.
struct Made {
    release: String,
    instance: String,
    prover: String,
}

impl Made {
    fn new(files: &Files, verifier: &Resolved, prover: &Resolved) -> Self {
        let mut items = Items::default();
        let verifier = items.program(verifier, vec![]);
        let instance = items.instance(&instance(&[], verifier)).to_string();
        let prover = items.program(prover, vec![]).to_string();
        let theorems = format!("sound a {instance}\ncomplete b {instance} {prover}\n");
        Self {
            release: files.release("release", &items.text(), &theorems),
            instance,
            prover,
        }
    }

    fn of<'a>(&'a self, claim: &'a str, proof: &'a str) -> Of<'a> {
        Of {
            release: &self.release,
            instance: &self.instance,
            claim,
            proof,
        }
    }
}

/// The instance whose verifier accepts the proof that is the claim, a string of bytes, with the
/// prover that gives its witness.
fn echo(files: &Files) -> Made {
    let prover = prover(Ty::Bytes, vec![]);
    Made::new(files, &verifier(Ty::Bytes, same()), &prover)
}

/// The instance whose verifier accepts every proof, with the prover that gives its witness.
fn willing(files: &Files) -> Made {
    let prover = prover(Ty::Bytes, vec![]);
    Made::new(files, &verifier(Ty::Bytes, vec![]), &prover)
}

/// Each byte of a claim, a witness and a proof is what it is, those at the end of a file too.
#[test]
fn a_file_is_taken_byte_for_byte() {
    let files = files("bytes");
    let made = echo(&files);
    let long = [&[0x80; 5000][..], b"\n"].concat();
    let texts: [&[u8]; 9] = [
        b"",
        b"\n",
        b" a b ",
        b"a\r\n",
        &[0],
        &[0xff; 127],
        &[0; 128],
        "é\u{feff}".as_bytes(),
        &long,
    ];
    for (place, text) in texts.into_iter().enumerate() {
        let [claim, witness] = ["claim", "witness"].map(|name| files.with(name, &string(text)));
        let proof = files.at(&format!("proof {place}"));
        let of = made.of(&claim, &proof);
        let (code, said) = erat(&of.prove(&made.prover, &witness));
        assert_eq!(code, 0, "{said}");
        assert_eq!(fs::read(&proof).expect("a proof"), text);
        assert_eq!(erat(&of.verify()).0, 0);

        let mut others = vec![[text, b"\n"].concat(), [text, &[0]].concat()];
        if let [first, middle @ .., last] = text {
            others.push([&[first ^ 1], middle, &[*last]].concat());
            others.push([&[*first], middle, &[last ^ 1]].concat());
        }
        if let [start @ .., _] = text {
            others.push(start.to_vec());
        }
        for other in others.into_iter().filter(|other| other != text) {
            let proof = files.with("other", &other);
            let (code, said) = erat(&made.of(&claim, &proof).verify());
            assert_eq!((code, &*said), (1, "rejected\n"), "{text:?} by {other:?}");
        }
        let more = files.with("more", &[&string(text)[..], b"\n"].concat());
        let (code, said) = erat(&made.of(&more, &proof).verify());
        let refused = "refused: the claim is no value of its type\n";
        assert_eq!((code, &*said), (2, refused));
    }
}

/// No file of a claim, a witness or a proof has more bytes than the limit of the run, which is
/// 1 MiB where the command gives none.
#[test]
fn a_file_is_within_the_limit_of_the_run() {
    let files = files("limit");
    let made = willing(&files);
    let short = files.with("claim", &string(b"c"));
    let limited = |words: Vec<&str>, limit: Option<&str>| match limit {
        Some(limit) => erat(&[&words[..], &["--limit", limit]].concat()),
        None => erat(&words),
    };
    let above = |file: &str, most: &str| {
        let why = format!("refused: the file {file:?} has more than {most} bytes\n");
        (2, why)
    };
    let accepted = (0, format!("accepted\ninstance {}\n", made.instance));

    // Of a file above the limit no more is read than says so.
    let long = files.at("long");
    let sparse = File::create(&long).and_then(|file| file.set_len(1 << 33));
    sparse.expect("a file of zeros");
    let mebibyte = files.with("mebibyte", &vec![7; 1 << 20]);
    let more = files.with("more", &vec![7; (1 << 20) + 1]);
    let verify = |proof: &str, limit| limited(made.of(&short, proof).verify(), limit);
    assert_eq!(verify(&mebibyte, None), accepted);
    assert_eq!(verify(&long, None), above(&long, "1048576"));
    fs::remove_file(&long).expect("a file");
    assert_eq!(verify(&more, None), above(&more, "1048576"));
    assert_eq!(verify(&more, Some("1048576")), above(&more, "1048576"));
    for limit in ["1048577", "18446744073709551615"] {
        assert_eq!(verify(&more, Some(limit)), accepted);
    }
    for limit in ["18446744073709551616", "-1", "", "1.5", "0x10"] {
        let why = "refused: --limit is to be a number of bytes\n".into();
        assert_eq!(verify(&short, Some(limit)), (2, why), "{limit}");
    }

    // Each file is looked at, whatever its bytes are.
    let [three, nothing] = [&[0xff; 3][..], &[]].map(|bytes| {
        let name = format!("of {}", bytes.len());
        files.with(&name, bytes)
    });
    assert_eq!(verify(&nothing, Some("1")), above(&short, "1"));
    // The width of a slot of the line has a byte, so nothing is run within none.
    let none = "refused: a value above the limit of the run\n";
    assert_eq!(verify(&nothing, Some("0")), (2, none.into()));
    let verify = made.of(&three, &nothing).verify();
    assert_eq!(limited(verify, Some("2")), above(&three, "2"));
    let proof = files.at("proof");
    let prove = |claim: &str, witness: &str, limit| {
        let words = made.of(claim, &proof).prove(&made.prover, witness);
        limited(words, limit)
    };
    assert_eq!(prove(&three, &short, Some("2")), above(&three, "2"));
    assert_eq!(prove(&short, &three, Some("2")), above(&three, "2"));
    // The verifier of a proof that is made hears the limit too: this one has more than 1 MiB.
    let witness = files.with("witness", &string(&vec![7; (1 << 20) + 1]));
    assert_eq!(prove(&short, &witness, None), above(&witness, "1048576"));
    assert_eq!(prove(&short, &witness, Some("2000000")).0, 0);
    assert_eq!(fs::read(&proof).expect("a proof").len(), (1 << 20) + 1);
}

/// An instance is opened within the limit of its runs, which is 1 MiB where the command gives none.
/// Here a claim is below a power of two, which has a bit more than its exponent says.
#[test]
fn an_instance_is_opened_within_the_limit_of_the_command() {
    let mebibyte: u64 = 1 << 20;
    for (name, exponent, least) in [
        ("within", 8 * mebibyte - 1, mebibyte),
        ("above", 8 * mebibyte, mebibyte + 1),
    ] {
        let files = files(name);
        let below = || Ty::Bounded {
            bound: size(vec![(1, vec![], literal(exponent))]),
        };
        let prover = prover(below(), vec![]);
        let made = Made::new(&files, &verifier(below(), vec![]), &prover);
        let ended = |words: &[&str], limit: u64| {
            let (code, said) = erat(words);
            if limit < least {
                let above = "refused: a value above the limit of the run\n";
                assert_eq!((code, &*said), (2, above), "{words:?}");
            } else {
                assert_eq!(code, 0, "{words:?}: {said}");
            }
        };
        let release = ["--release", &made.release];
        let show = [&["show"], &release[..], &["--instance", &made.instance]];
        ended(&show.concat(), mebibyte);
        ended(&[&["check"], &release[..]].concat(), mebibyte);
        let claim = files.with("claim", &[1]);
        let witness = files.with("witness", &string(b"w"));
        for limit in [None, Some(mebibyte - 1), Some(mebibyte), Some(mebibyte + 1)] {
            let proof = files.at(&format!("proof {limit:?}"));
            let given = limit.map(|limit| limit.to_string());
            let more = given.iter().flat_map(|limit| ["--limit", limit]);
            let limit = limit.unwrap_or(mebibyte);
            let of = made.of(&claim, &proof);
            for mut words in [of.prove(&made.prover, &witness), of.verify()] {
                words.extend(more.clone());
                ended(&words, limit);
            }
        }
    }
}

/// A file of a release has no more than 64 MiB, and it is text.
#[test]
fn a_file_of_a_release_is_a_text_of_some_length() {
    let files = files("release");
    for name in ["items.txt", "theorems.txt"] {
        let release = files.release("long", "", "");
        let path = format!("{release}/{name}");
        let checked = || erat(&["check", "--release", &release]);
        let refused = |why: String| (2, format!("refused: {why}\n"));
        let long = |bytes| {
            let file = File::options().write(true).open(&path);
            let made = file.and_then(|file| file.set_len(bytes));
            made.expect("a file of zeros");
        };
        long(1 << 26);
        let line = format!("the line 1 of {name} is no such line");
        assert_eq!(checked(), refused(line));
        long((1 << 26) + 1);
        let above = format!("the file {path:?} has more than 67108864 bytes");
        assert_eq!(checked(), refused(above));
        fs::write(&path, b"sound \xff").expect("a file is written");
        assert_eq!(checked(), refused(format!("the file {path:?} is no text")));
        fs::remove_file(&path).expect("no file");
        let (code, said) = checked();
        let failed = format!("failed: the file {path:?} is not read: ");
        assert!(code == 3 && said.starts_with(&failed), "{said}");
    }
}

/// Only a regular file is read: another may have no end, or none that comes.
#[cfg(unix)]
#[test]
fn a_file_that_is_not_regular_is_not_read() {
    let files = files("regular");
    let made = willing(&files);
    let claim = files.with("claim", &string(b"c"));
    let proof = files.with("proof", b"");
    // A pipe with an end, so that one that is read is no wait.
    let pipe = files.at("pipe");
    let making = Command::new("mkfifo").arg(&pipe).status();
    assert!(making.expect("a pipe").success());
    let end = pipe.clone();
    std::thread::spawn(move || {
        loop {
            fs::write(&end, string(b"c")).expect("a pipe is written");
        }
    });
    let folder = files.release("folder", "", "");
    let no_file = |words: &[&str], path: &str| {
        let why = format!("failed: the file {path:?} is not read: it is no regular file\n");
        assert_eq!(erat(words), (3, why));
    };
    for path in [&*pipe, &folder, "/dev/zero"] {
        no_file(&made.of(path, &proof).verify(), path);
        no_file(&made.of(&claim, path).verify(), path);
        let made_anew = files.at("new");
        let prove = made.of(&claim, &made_anew).prove(&made.prover, path);
        no_file(&prove, path);
    }
    // A link is what it leads to.
    let link = |to: &str, at: &str| std::os::unix::fs::symlink(to, at).expect("a link");
    let items = format!("{folder}/items.txt");
    fs::remove_file(&items).expect("no items");
    link(&pipe, &items);
    no_file(&["check", "--release", &folder], &items);
    let linked = files.at("linked");
    link(&claim, &linked);
    assert_eq!(erat(&made.of(&linked, &proof).verify()).0, 0);
    // One that leads nowhere has its name: this is seen before the prover runs, which stops.
    let nowhere = files.at("nowhere");
    link(&files.at("none"), &nowhere);
    let made = stopping(&files);
    let (code, said) = erat(&made.of(&claim, &nowhere).prove(&made.prover, &claim));
    let failed = format!("failed: the file {nowhere:?} is not written: ");
    assert!(code == 3 && said.starts_with(&failed), "{said}");
    assert!(!fs::exists(files.at("none")).expect("a folder"));
}

/// A file whose bytes the system does not give is not one of no bytes.
#[cfg(target_os = "linux")]
#[test]
fn an_error_of_a_read_is_a_failure() {
    let files = files("error");
    let made = willing(&files);
    let claim = files.with("claim", &string(b"c"));
    // The memory of the command itself, of which nothing stands at the first address.
    let memory = "/proc/self/mem";
    let (code, said) = erat(&made.of(&claim, memory).verify());
    let failed = format!("failed: the file {memory:?} is not read: ");
    assert!(code == 3 && said.starts_with(&failed), "{said}");
}

/// The prover that stops before it gives a proof, so that what is looked at before it runs is told
/// from what is looked at later.
fn stopping(files: &Files) -> Made {
    let stops = prover(Ty::Bytes, vec![exit(Exit::Stop)]);
    Made::new(files, &verifier(Ty::Bytes, vec![]), &stops)
}

/// The file of a proof is made for it. What stands there is left, the witness among it.
#[test]
fn a_proof_is_written_to_a_new_file() {
    let files = files("new");
    let made = willing(&files);
    let claim = files.with("claim", &string(b"c"));
    let witness = files.with("witness", &string(b"w"));
    let theorems = format!("{}/theorems.txt", made.release);
    let there = files.with("proof", b"another");
    for path in [&witness, &claim, &theorems, &there] {
        let before = fs::read(path).expect("a file");
        let (code, said) = erat(&made.of(&claim, path).prove(&made.prover, &witness));
        let failed = format!("failed: the file {path:?} is not written: ");
        assert!(code == 3 && said.starts_with(&failed), "{said}");
        assert_eq!(fs::read(path).expect("the file"), before);
    }

    // The path is looked at before the prover runs, whose work would be lost.
    let made = stopping(&files);
    let before = files.names();
    let ended = |path: &str| erat(&made.of(&claim, path).prove(&made.prover, &witness));
    let paths = ["proof", "nowhere/proof", "", "free/"].map(|name| files.at(name));
    for path in paths.iter().map(String::as_str).chain([""]) {
        let (code, said) = ended(path);
        let failed = format!("failed: the file {path:?} is not written: ");
        assert!(code == 3 && said.starts_with(&failed), "{said}");
    }
    let stopped = (3, "failed: the program stopped\n".into());
    assert_eq!(ended(&files.at("free")), stopped);
    assert_eq!(files.names(), before);
}

/// A part of a proof does not stand at the path, and the command takes it away where it fails.
#[cfg(unix)]
#[test]
fn a_part_of_a_proof_is_not_at_its_path() {
    let files = files("part");
    let made = willing(&files);
    let claim = files.with("claim", &string(b"c"));
    let witness = files.with("witness", &string(&[7; 100_000]));
    let proof = files.at("proof");
    let words = made.of(&claim, &proof).prove(&made.prover, &witness);
    // The file that the command writes may have a block or two and no more. With the trap a longer
    // write is refused; without it the system stops the command.
    let mut limited = Command::new("sh");
    let script = "trap '' XFSZ; ulimit -f 1; exec \"$@\"";
    limited.args(["-c", script, "sh", env!("CARGO_BIN_EXE_erat")]);
    let before = files.names();
    let (code, said) = ran(limited.args(&words));
    let failed = format!("failed: the file {proof:?} is not written: ");
    assert!(code == 3 && said.starts_with(&failed), "{said}");
    assert_eq!(files.names(), before);
}

/// The names in the folder of a test that were not there before.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn new_names(files: &Files, before: &[String]) -> Vec<String> {
    let mut names = files.names();
    names.retain(|name| !before.contains(name));
    names
}

/// The command with a function in the place of the one of the system that has its name. The linker
/// that Rust builds with here builds it.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn command_with(files: &Files, function: &str) -> Command {
    let source = files.with("function.c", function.as_bytes());
    let library = files.at("function.so");
    let mut building = Command::new("cc");
    building.args(["-shared", "-fPIC", "-o", &library, &source]);
    assert!(building.status().expect("a compiler of C").success());
    let mut command = command();
    command.env("LD_PRELOAD", library);
    command
}

/// Where the command is stopped, while it writes a proof or before the system has kept it, a part
/// stays beside the path and nothing stands at it, and the next command does its work. The signal
/// that stops it is one after which the system keeps no core of the program: a core can take the
/// system seconds.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn a_command_that_is_stopped_leaves_no_proof() {
    let files = files("stopped");
    let made = willing(&files);
    let claim = files.with("claim", &string(b"c"));
    let witness = files.with("witness", &string(b"whole"));
    let proof = files.at("proof");
    let words = made.of(&claim, &proof).prove(&made.prover, &witness);
    let writes = "#include <signal.h>\n#include <sys/syscall.h>\n#include <unistd.h>\n\
                  ssize_t write(int file, const void *bytes, size_t length) {\n\
                      syscall(SYS_write, file, bytes, 1);\n\
                      return raise(SIGKILL);\n\
                  }\n";
    let keeps = "#include <signal.h>\nint fsync(int file) { return raise(SIGKILL); }\n";
    let stops = [
        (writes, "erat-0.part", "w"),
        (keeps, "erat-1.part", "whole"),
    ];
    for (function, name, part) in stops {
        let mut stopping = command_with(&files, function);
        let before = files.names();
        let stopped = stopping.args(&words).output().expect("the command runs");
        assert_eq!(stopped.status.code(), None, "{stopped:?}");
        assert_eq!(new_names(&files, &before), [name]);
        assert_eq!(fs::read(files.at(name)).expect("a part"), part.as_bytes());
    }
    let before = files.names();
    assert_eq!(erat(&words).0, 0);
    assert_eq!(new_names(&files, &before), ["proof"]);
    assert_eq!(fs::read(&proof).expect("a proof"), b"whole");
}

/// Where the system does not keep a proof, or something comes to its path while it is written, the
/// command fails and leaves nothing that it made.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn a_proof_that_is_not_kept_is_a_failure() {
    let files = files("kept");
    let made = willing(&files);
    let claim = files.with("claim", &string(b"c"));
    let proof = files.at("proof");
    let words = made.of(&claim, &proof).prove(&made.prover, &claim);
    let failed = |mut command: Command, words: &[&str], why: &str| {
        let before = files.names();
        let failed = format!("failed: the file {proof:?} is not written: {why}");
        let (code, said) = ran(command.args(words));
        assert!(code == 3 && said.starts_with(&failed), "{said}");
        new_names(&files, &before)
    };
    let none: [&str; 0] = [];
    let unkept = "#include <errno.h>\nint fsync(int file) { errno = EIO; return -1; }\n";
    let unkept = command_with(&files, unkept);
    assert_eq!(failed(unkept, &words, "Input/output error"), none);

    // What comes to the path is left as it is.
    let mut coming = command_with(
        &files,
        "#include <fcntl.h>\n#include <stdlib.h>\n#include <unistd.h>\n\
         int fsync(int file) {\n\
             int other = open(getenv(\"OTHER\"), O_CREAT | O_WRONLY, 0600);\n\
             return write(other, \"other\", 5) == 5 ? close(other) : -1;\n\
         }\n",
    );
    coming.env("OTHER", &proof);
    assert_eq!(failed(coming, &words, "File exists"), ["proof"]);
    assert_eq!(fs::read(&proof).expect("another file"), b"other");
    fs::remove_file(&proof).expect("a file");

    // A folder that takes no second name of a file is found before the prover runs.
    let made = stopping(&files);
    let words = made.of(&claim, &proof).prove(&made.prover, &claim);
    let single = "#include <errno.h>\n\
                  int linkat(int from, const char *old, int to, const char *new, int flags) {\n\
                      errno = EPERM;\n\
                      return -1;\n\
                  }\n";
    let single = command_with(&files, single);
    assert_eq!(failed(single, &words, "Operation not permitted"), none);
}

/// Where the system gives no random bytes, a prover that draws samples makes no proof, and that is
/// no verdict and no refusal. What draws none is not touched: a verdict asks for no random byte.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn only_a_sample_needs_random_bytes() {
    let files = files("random");
    let claim = files.with("claim", &string(b"c"));
    let [good, bad] = ["c", "d"].map(|text| files.with(text, text.as_bytes()));
    let proof = files.at("proof");
    let ended = |words: &[&str]| {
        let none = "#include <errno.h>\n#include <stddef.h>\n\
                    long getrandom(void *bytes, size_t length, unsigned flags) {\n\
                        errno = EIO;\n\
                        return -1;\n\
                    }\n";
        ran(command_with(&files, none).args(words))
    };
    let write = called("format.write", vec![literal(0)], vec![Ty::Bool], &[0]);
    let statements = vec![sample(Ty::Bool), compute(Ty::Bytes, write)];
    let drawing = prover(Ty::Bytes, statements);
    let made = Made::new(&files, &verifier(Ty::Bytes, vec![]), &drawing);
    let words = made.of(&claim, &proof).prove(&made.prover, &claim);
    let failed = "failed: the operating system gives no random bytes\n";
    assert_eq!(ended(&words), (3, failed.into()));
    assert!(!fs::exists(&proof).expect("a folder"));

    let made = echo(&files);
    assert_eq!(ended(&["check", "--release", &made.release]).0, 0);
    assert_eq!(ended(&made.of(&claim, &good).verify()).0, 0);
    assert_eq!(ended(&made.of(&claim, &bad).verify()).0, 1);
    let words = made.of(&claim, &proof).prove(&made.prover, &claim);
    assert_eq!(ended(&words).0, 0);
}

/// How the verifier ends is the verdict on a proof, and only a proof that it accepts is written.
#[test]
fn a_proof_is_written_where_the_verifier_accepts_it() {
    let files = files("ends");
    let claim = files.with("claim", &string(b"c"));
    let witness = files.with("witness", &string(b"w"));
    let sent = files.with("sent", b"w");
    let proof = files.at("proof");
    let rounds = Statement::Search {
        r#type: Ty::Bytes,
        // 2 to the 64.
        bound: size(vec![(1, vec![], literal(64))]),
        state: Ty::Bytes,
        initial: 0_u8.into(),
        over: vec![],
        result: Ty::Bytes,
        body: body(vec![]),
    };
    let nothing = compute(empty(), tuple(&[9]));
    for (statements, code, said) in [
        (same(), 1, "rejected\n"),
        (vec![exit(Exit::Reject)], 1, "rejected\n"),
        (vec![exit(Exit::Stop)], 3, "failed: the program stopped\n"),
        (vec![nothing], 3, "failed: the program faulted: "),
        (
            vec![sample(Ty::Bool)],
            2,
            r#"refused: nothing answers "sample""#,
        ),
        (vec![rounds], 2, "refused: more rounds than this machine"),
    ] {
        let prover = prover(Ty::Bytes, vec![]);
        let made = Made::new(&files, &verifier(Ty::Bytes, statements), &prover);
        for words in [
            made.of(&claim, &sent).verify(),
            made.of(&claim, &proof).prove(&made.prover, &witness),
        ] {
            let ended = erat(&words);
            assert!(ended.0 == code && ended.1.starts_with(said), "{ended:?}");
        }
        assert!(!fs::exists(&proof).expect("a folder"), "{said}");
    }
}

/// The samples of a prover are the random bytes of the system: they differ from one run to another
/// and in a run, and so do the bytes of one.
#[test]
fn a_proof_has_fresh_samples() {
    let files = files("fresh");
    // Each of eight samples is a natural of 64 bits.
    let bound = size(vec![(1, vec![], literal(64))]);
    let drawn = rows(Ty::Bounded { bound }, 8);
    let write = called("format.write", vec![literal(0)], vec![drawn.clone()], &[0]);
    let statements = vec![sample(drawn), compute(Ty::Bytes, write)];
    let prover = prover(Ty::Bytes, statements);
    let made = Made::new(&files, &verifier(Ty::Bytes, vec![]), &prover);
    let empty = files.with("empty", &string(b""));
    let mut samples = BTreeSet::new();
    for run in 0..2 {
        let proof = files.at(&format!("proof {run}"));
        let (code, said) = erat(&made.of(&empty, &proof).prove(&made.prover, &empty));
        assert_eq!(code, 0, "{said}");
        let bytes = fs::read(proof).expect("a proof");
        let mut left = &bytes[..];
        while let Some((sample, rest)) = natural_prefix(left) {
            let bytes = sample.to_bytes_le();
            assert!(bytes.iter().any(|byte| *byte != bytes[0]), "{sample}");
            samples.insert(sample);
            left = rest;
        }
        assert!(left.is_empty());
    }
    assert_eq!(samples.len(), 16);
}

/// What is asked for is done where it is said: a proof of which that is not said is taken away, and
/// can be made again. Of a proof that is rejected the code says enough.
#[cfg(target_os = "linux")]
#[test]
fn what_is_not_said_is_not_done() {
    let files = files("said");
    let made = echo(&files);
    let claim = files.with("claim", &string(b"c"));
    let [good, bad] = ["c", "d"].map(|text| files.with(text, text.as_bytes()));
    let (good, bad) = (made.of(&claim, &good), made.of(&claim, &bad));
    let release = ["--release", &made.release];
    let show = [&["show"], &release[..], &["--instance", &made.instance]].concat();
    let proof = files.at("proof");
    let prove = made.of(&claim, &proof).prove(&made.prover, &claim);
    let before = files.names();
    for (words, code) in [
        (good.verify(), 3),
        (prove.clone(), 3),
        (show, 3),
        ([&["check"], &release[..]].concat(), 3),
        (vec!["help"], 3),
        (bad.verify(), 1),
        (vec!["nothing"], 2),
    ] {
        let full = File::options().write(true).open("/dev/full");
        let mut ran = command();
        ran.args(&words).stdout(full.expect("a device"));
        let status = ran.stderr(Stdio::null()).status();
        let status = status.expect("the command runs");
        assert_eq!(status.code(), Some(code), "{words:?}");
    }
    assert_eq!(files.names(), before);
    assert_eq!(erat(&prove).0, 0);
}

/// What is done is said in one write. Here each write to the output is a message of its own.
#[cfg(unix)]
#[test]
fn what_is_done_is_said_at_once() {
    let files = files("once");
    let made = echo(&files);
    let claim = files.with("claim", &string(b"c"));
    let good = files.with("good", b"c");
    let proof = files.at("proof");
    let release = ["--release", &made.release];
    for words in [
        made.of(&claim, &good).verify(),
        made.of(&claim, &proof).prove(&made.prover, &claim),
        [&["show"], &release[..], &["--instance", &made.instance]].concat(),
        [&["check"], &release[..]].concat(),
        vec!["help"],
    ] {
        let (code, said) = erat(&words);
        assert!(code == 0 && said.lines().count() > 1, "{said}");
        // The path of a proof is to be free again.
        let _ = fs::remove_file(&proof);
        let (heard, out) = UnixDatagram::pair().expect("two sockets");
        let ended = command().args(&words).stdout(OwnedFd::from(out)).status();
        assert!(ended.expect("the command runs").success());
        let mut message = vec![0; said.len() + 1];
        let length = heard.recv(&mut message).expect("a message");
        assert_eq!(String::from_utf8_lossy(&message[..length]), said);
    }
}

/// The path of a file is said in quotes with what is not seen in it written out, so that it says
/// nothing in the place of the command.
#[test]
fn a_path_says_nothing() {
    let files = files("paths");
    let made = willing(&files);
    let claim = files.with("claim", &string(b"c"));
    for (name, written) in [
        ("\u{1b}[2K\raccepted\n", r"\u{1b}[2K\raccepted\n"),
        ("\u{202e}detpecca", r"\u{202e}detpecca"),
        ("a\u{200b}\u{a0}b", r"a\u{200b}\u{a0}b"),
        ("a\" is accepted", r#"a\" is accepted"#),
    ] {
        let (code, said) = erat(&made.of(&claim, &files.at(name)).verify());
        let end = format!("/{written}\" is not read: ");
        assert!(code == 3 && said.contains(&end), "{said:?}");
        assert!(
            !said.contains(name) && said.lines().count() == 1,
            "{said:?}"
        );
    }
}

/// A word that is no text is refused as a word, whatever stands beside it.
#[cfg(unix)]
#[test]
fn a_word_is_text() {
    use std::os::unix::ffi::OsStrExt as _;
    let word = std::ffi::OsStr::from_bytes(b"\xff");
    for before in [&[][..], &["help"], &["check", "--release"]] {
        let ended = ran(command().args(before).arg(word));
        let refused = "refused: a word of the command is no text\n";
        assert_eq!(ended, (2, refused.into()));
    }
}
