#!/usr/bin/env python3
"""Check that the cases of the native side were written by the Lean definitions of this tree.

The files in `erat/cases` say what Lean's reader and writer of code do and how code runs in Lean's
meaning, and the tests in `erat/` compare the native ones with them. The examples of each release
(`releases/<name>/examples.txt`) are among the cases. They are right for the definitions that wrote
them. This check finds a definition that changed after them, with no build: the index of the cases,
`erat/cases/sources.txt`, holds the SHA-256 of the definitions of each module that the cases rest
on, of the files of the package, and of each file of cases, and the check computes them again.

The command that writes the cases says which modules these are, and no list is kept by hand
(`QuodSchemesTests.Support.Sources`). The index is of texts and not of terms, and Lean may make
another term of a text that is as it was. How the modules are found, and what the index does not
tell, stands in the guide (`docs/development.md`, "Tests of the native side").

The files of the package are the version of Lean, which derives the text of a tree from the
definitions, the options under which Lean reads them, and the versions of the libraries from
elsewhere, whose functions some definitions take. The index also holds the digest of the language
that the audit of the schemes pins. It is of the terms of the declarations that the verdict of an
instance goes through, so where it moves the cases are asked for again.

The digest of a program says whether it is the scheme's: the check asks that the verifier and the
prover of each scheme are among the cases with the digests that the tests of the scheme pin
(`schemes/QuodSchemesTests/<scheme>/Digest.lean`, which every scheme has). Where the text of a
folder says more schemes than one, its tests pin the two programs of each, below the name of the
scheme. A pin is read where it is what a theorem or an example says, and one in a comment is none.
The check asks the same of each digest that stands in a source of a scheme, where its theorems name
the instance that they speak of and its programs. So no digest is published whose verdicts no test
compares. The one digest of another thing that stands there is that of a text, in the module of its
data, and `check_texts.py` compares it with the text.

Of a module the definitions count: the text without comments, imports, theorems, examples and
guards. A change of a proof or of a comment is no change here. Text that is not known to be one
of these counts, so a mistake about it asks for the cases once too often and not too seldom. So do
the blanks in a line and the ends of the lines, since some are in strings, and Lean reads from
others where a block ends.

`just cases` runs this script with `--write`: it builds the command that writes the cases, puts the
files that the command writes in the place of those that are there, and writes the index of them.
Nothing that the command is built of pins the digest of a program or of an instance, so where a
program changes, the cases can be written before the pins move, and the check says which they are.
No recipe writes the index in another way, so a file of cases that is changed, left out or added by
hand is refused, and `--write` brings back Lean's. An index that is computed by hand to fit such a
file is not refused, since the check builds no Lean. The last line of the index is the SHA-256 of
the others. So a line that is changed or left out alone is refused, and two branches that each wrote
the cases do not merge without a conflict there: no tree had the definitions of both when the cases
were written.

    python3 scripts/check_native_cases.py            check the cases
    python3 scripts/check_native_cases.py --write    write them and their index, then check
"""

from __future__ import annotations

from collections.abc import Iterable
from hashlib import sha256
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory

from check_digests import (
    AUDIT, EXAMPLES, RELEASES, Refused, SCHEMES, TESTS, in_code, taken, text_of as text_in)
from check_layers import SOURCE_FOLDERS
from check_lean_hygiene import ROOT
from check_texts import DIGEST as DIGEST_OF_TEXT, MODULE as MODULE_OF_DATA
from run_main import run_main

CASES = ROOT / "erat" / "cases"
INDEX = CASES / "sources.txt"

# The command that writes the files of cases and the modules that it rests on.
COMMAND = "QuodSchemesTests.Support.WriteNativeCases"
# The files of the package: its options for Lean, the versions of the libraries that it takes from
# elsewhere, and the version of Lean.
PACKAGE = tuple(ROOT / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"))
# The audit that pins the digest of the language, and what the index calls that digest.
LANGUAGE = "language"
# The test of a scheme that pins its digests, the programs that they are of, and the folder of what
# holds of the scheme of every record: no one scheme, so it has no such test.
PINNING = "Digest.lean"
PROGRAMS = ("verifier", "prover")
EVERY_RECORD = "Record"

# A comment, or a literal in which the marks of a comment are none.
LITERAL_OR_COMMENT = re.compile(
    r"""(?P<open>/-)|(?P<line>--[^\n]*)|"(?:\\.|[^"\\])*"|(?<![\w'!?])'(?:\\[^']+|[^\\'\n])'""",
    re.S)
# What may stand before the word that says what a command is.
BEFORE = re.compile(
    r"\s*(?:@\[[^\]]*\]|(?:public|private|protected|meta|noncomputable|local|scoped)\b)")
# Commands that define nothing that an answer is computed with.
NOT_DEFINING = re.compile(r"\s*(?:theorem|lemma|example|import|module)\b|\s*#guard\b")
# A numeral in hexadecimal, in lower case and with no `_`.
HEXADECIMAL = re.compile(r"\b0x([0-9a-f]+)\b")
# A digest that is told of a program and of an instance in the files of cases.
TOLD = re.compile(r"^(?:digest |instance 0x)([0-9a-f]{64})$", re.M)
# A line in the first column that goes on with the command before it.
GOES_ON = re.compile(r"termination_by\b|decreasing_by\b|where\b|[|·)\]}]")


def without_comments(text: str) -> str:
    """The text with a blank for each comment between marks, with no other comment, and with each
    string on one line."""
    kept: list[str] = []
    at = 0
    while found := LITERAL_OR_COMMENT.search(text, at):
        kept.append(text[at:found.start()])
        at = found.end()
        if found["open"]:
            depth = 1
            while depth and (mark := re.compile(r"/-|-/").search(text, at)):
                depth += 1 if mark[0] == "/-" else -1
                at = mark.end()
            kept.append(" ")
        elif not found["line"]:
            kept.append(found[0].replace("\n", "\0"))
    return "".join([*kept, text[at:]])


def definitions(text: str) -> list[str]:
    """The commands of a source that count, each without the blank lines in it and the blanks at
    the ends of its lines."""
    commands: list[str] = []
    unfinished = False  # whether the last command is as yet attributes and modifiers alone
    for line in without_comments(text).split("\n"):
        inside = not line.strip() or line[0].isspace() or GOES_ON.match(line)
        if commands and (inside or unfinished):
            commands[-1] += "\n" + line
        elif line.strip():
            commands.append(line)
        if commands:
            rest = commands[-1]
            while found := BEFORE.match(rest):
                rest = rest[found.end():]
            unfinished = not rest.strip()
    kept = []
    for command in commands:
        rest = command
        while found := BEFORE.match(rest):
            rest = rest[found.end():]
        if not NOT_DEFINING.match(rest):
            kept.append("\n".join(
                line.rstrip() for line in command.split("\n") if line.strip()))
    return kept


def path_of(module: str) -> str:
    """The path of the source of a module of this repository."""
    folder, = (folder for folder, roots in SOURCE_FOLDERS.items() if module.split(".")[0] in roots)
    return Path(folder, *module.split(".")).with_suffix(".lean").as_posix()


def languages(audit: str) -> list[str]:
    """The digests of the language that an audit pins."""
    return re.findall(r"\binfo: language \d+: 0x([0-9a-f]{64}),", audit)


def files() -> list[Path]:
    """The files of cases that are there, with the examples of each release."""
    cases = [path for path in CASES.rglob("*.txt") if path != INDEX]
    return sorted([*cases, *RELEASES.glob(f"*/{EXAMPLES}")])


def write_files() -> list[str]:
    """Let Lean write the files of cases, put them in the place of those that are there, and give
    the paths of the modules that they rest on."""
    with TemporaryDirectory() as folder:
        cases, releases, modules = (Path(folder, name) for name in ("cases", "releases", "modules"))
        cases.mkdir()
        if run_main(COMMAND, str(cases), str(releases), str(modules)) != 0:
            raise SystemExit("error: Lean does not write the native cases")
        for path in files():
            path.unlink()
        shutil.copytree(cases, CASES, dirs_exist_ok=True)
        shutil.copytree(releases, RELEASES, dirs_exist_ok=True)
        return sorted(map(path_of, modules.read_text(encoding="utf-8").split()))


def digest_of(path: str, content: bytes) -> str:
    """The digest that an index has of a file: of a module that of its definitions."""
    if path.endswith(".lean"):
        content = "\n".join(definitions(content.decode("utf-8"))).encode()
    return sha256(content).hexdigest()


def index(language: str, sources: Iterable[str]) -> dict[str, str]:
    """What an index of these modules is to hold: that digest of the language, and a digest for each
    path at which there is a file."""
    paths = [*sources, *(path.relative_to(ROOT).as_posix() for path in (*PACKAGE, *files()))]
    return {LANGUAGE: language, **{
        path: digest_of(path, (ROOT / path).read_bytes())
        for path in paths if (ROOT / path).is_file()}}


def text_of(digests: dict[str, str]) -> str:
    """The text of an index: a line for each path, and the digest of these lines in the last."""
    lines = "".join(f"{digest} {path}\n" for path, digest in digests.items())
    return f"{lines}{sha256(lines.encode()).hexdigest()} {INDEX.relative_to(ROOT).as_posix()}\n"


def digests_in(text: str) -> dict[str, str] | None:
    """The digest for each path of an index, or none where its lines were not written together."""
    lines = [line.partition(" ") for line in text.splitlines()[:-1]]
    digests = {path: digest for digest, _, path in lines}
    return digests if text_of(digests) == text else None


def not_as_written(written: dict[str, str], computed: dict[str, str]) -> list[str]:
    """The paths that two indices do not have with one digest."""
    paths = sorted(written.keys() | computed.keys())
    return [path for path in paths if written.get(path) != computed.get(path)]


def told_stale(changed: str, computed: dict[str, str]) -> list[str]:
    """The paths that are told where one file of this tree has a definition more than it had when
    the cases were written: none where the index does not have the file."""
    more = (ROOT / changed).read_bytes() + b"\ndef more : Nat := 1\n"
    return not_as_written(computed, {
        path: digest_of(path, more) if path == changed else digest
        for path, digest in computed.items()})


def sources_in(digests: dict[str, str]) -> list[str]:
    """The modules of an index, by their paths."""
    return [path for path in digests if path.endswith(".lean")]


def pin_in(text: str, program: str) -> str:
    """The digest of a program that a theorem or an example of a test says."""
    found = in_code(rf"\b(?P<word>theorem|example)( \w+)? : {re.escape(program)}\.digestNumber =\s+"
                    r"0x(?P<digest>[0-9a-f]{64}) := by", text)
    if len(found) != 1:
        raise Refused(f"{len(found)} digests of the {program}")
    return found[0]["digest"]


def programs_of(data: str) -> list[str]:
    """The programs whose digests the tests of a folder pin, by the module of its data: a verifier
    and a prover, and where a text says more schemes than one, those of each below its name."""
    schemes = in_code(r"(?m)^(?P<word>def) (?P<name>\w+)\.scheme : Scheme\b", data)
    places = [f"{scheme['name']}." for scheme in schemes] if len(schemes) > 1 else [""]
    return [place + program for place in places for program in PROGRAMS]


def pinned() -> dict[str, str]:
    """The digests that the tests of the schemes pin, by the names that the cases have for the
    programs: the folder, and the name of the program in it."""
    found = {}
    for folder in sorted(path for path in SCHEMES.iterdir() if path.is_dir()):
        if folder.name == EVERY_RECORD:
            continue
        test = TESTS / folder.name / PINNING
        try:
            text = text_in(test)
            for program in programs_of(text_in(folder / MODULE_OF_DATA)):
                found[f"{folder.name}.{program}"] = pin_in(text, program)
        except Refused as error:
            raise Refused(f"{test.relative_to(ROOT)}: {error}") from error
    return found


def not_as_pinned(trees: str, digests_pinned: dict[str, str]) -> dict[str, str]:
    """The programs with a pinned digest that are not among the cases with that digest, each with
    the one that it has there, and with nothing where it is not there."""
    lines = [line.split(" ", 1) for line in trees.splitlines()]
    names, digests = (
        [value for word, value in lines if word == kind] for kind in ("program", "digest"))
    told = dict(zip(names, digests, strict=True))
    return {name: told.get(name, "") for name, pin in digests_pinned.items()
            if told.get(name) != pin}


def published() -> dict[str, str]:
    """The digests that the sources of the schemes have, each with the first source that has it."""
    found: dict[str, str] = {}
    for path in sorted(SCHEMES.rglob("*.lean")):
        for digest in digests_of(path.name, path.read_text(encoding="utf-8")):
            found.setdefault(digest, path.relative_to(ROOT).as_posix())
    return found


def digests_of(name: str, source: str) -> list[str]:
    """The digests that a source has outside its comments, but for that of a text in the module of
    its data: the numerals in hexadecimal of more than 128 bits and no more than 256. Lean reads
    digits of either case, `_` between them, and as many zeros before them as there are."""
    if name == MODULE_OF_DATA:
        source = DIGEST_OF_TEXT.sub("", source)
    read = without_comments(source).replace("_", "").lower()
    numbers = [int(digits, 16) for digits in HEXADECIMAL.findall(read)]
    return [f"{number:064x}" for number in numbers if 128 < number.bit_length() <= 256]


def in_no_case(asked: Iterable[str], cases: str) -> list[str]:
    """The digests that are told of no program and of no instance in the text of some cases."""
    told = set(TOLD.findall(cases))
    return [digest for digest in asked if digest not in told]


# Two sources, and whether the index tells them apart.
SAME, OTHER = False, True
OWN_CASES: tuple[tuple[str, str, bool], ...] = (
    ("def a : Nat :=\n  1\n", "/-- One. -/\ndef a : Nat :=\n\n  -- One.\n  1  -- one\n", SAME),
    ("def a : Nat := 1\n", "def a : Nat := 2\n", OTHER),
    ("def a : Nat := 1\n", "import B\n\ndef a : Nat := 1\n\ntheorem b : a = 1 := by\n  rfl\n",
     SAME),
    ("def a : Nat := 1\n", "@[simp]\ntheorem b : 1 = 1 := rfl\n\ndef a : Nat := 1\n", SAME),
    ("@[simp] theorem b : 1 = 1 := rfl\n", "private theorem c (n : Nat) : n = n\n| _ => rfl\n",
     SAME),
    ("theorem b : p := by\n  exact q\ntermination_by n\n", "", SAME),
    ("def a : Nat := 1\n", "@[simp]\ndef a : Nat := 1\n", OTHER),
    ("def a := \"a tag\"\n", "def a := \"another tag\"\n", OTHER),
    ("def a := \"b c\"\n", "def a := \"b  c\"\n", OTHER),
    ("def a := \"b\n\"\n", "def a := \"b \n\"\n", OTHER),
    ("def a := \"\ntheorem b\"\n", "def a := \"\ntheorem c\"\n", OTHER),
    ("def a := do\n  if b then\n    c\n  d\n", "def a := do\n  if b then\n    c\n    d\n", OTHER),
    ("def a := \"--\" ++ x\n", "def a := \"--\" ++ y\n", OTHER),
    ("def a := '\"' -- \"\ndef b := 1\n", "def a := '\"' -- \"\ndef b := 2\n", OTHER),
    ("def a := 1\n/- /- -/ def b := 1 -/\n", "def a := 1\n", SAME),
    ("def a := x' - 1\n", "def a := x' - 2\n", OTHER),
    ("def a := 1\n\n#guard a == 1\n", "def a := 1\n", SAME),
    ("inductive A where\n  | b\n  | c\n", "inductive A where\n  | c\n  | b\n", OTHER),
    ("mutual\ntheorem a : p := q\nend\n", "mutual\nend\n", SAME),
)


# The programs of a file of cases, and those that are not found there with the digest 12, each with
# the digest that it has.
OWN_TREES: tuple[tuple[str, dict[str, str]], ...] = (
    ("program a\nbytes 00\ndigest 12\nwords b\nprogram c\nbytes 01\ndigest 12\n", {}),
    ("program a\nbytes 00\ndigest 12\nwords b\nprogram c\nbytes 01\ndigest 13\n", {"c": "13"}),
    ("program c\nbytes 00\ndigest 12\nwords program a\n", {"a": ""}),
)


# The text of a test, a program, and whether a digest of the program is pinned there.
PIN = f"verifier.digestNumber =\n    0x{'1' * 64} := by"
OWN_PINS: tuple[tuple[str, str, bool], ...] = (
    (f"theorem one : {PIN} decide", "verifier", True),
    (f"theorem one : One.{PIN} decide", "One.verifier", True),
    (f"-- theorem one : {PIN} decide", "verifier", False),
    (f"theorem one (_ : {PIN} decide) : 1 = 1 := rfl", "verifier", False),
    (f"example : {PIN} decide\n" * 2, "verifier", False),
    (f"theorem one : One.{PIN} decide", "verifier", False),
    (f"theorem one : One.{PIN} decide", "Two.verifier", False),
    (f"theorem one : {PIN} decide", "One.verifier", False),
)


# The module of the data of a text, and the programs of its schemes.
ONE, TWO = (f"def {name}.scheme : Scheme where\n" for name in ("One", "Two"))
OWN_PROGRAMS: tuple[tuple[str, list[str]], ...] = (
    ("def one : Nat := 1\n", [*PROGRAMS]), (ONE, [*PROGRAMS]), (f"{ONE}-- {TWO}", [*PROGRAMS]),
    (ONE + TWO, ["One.verifier", "One.prover", "Two.verifier", "Two.prover"]),
)


# The name of a source of a scheme with its text, the text of some cases, and the digests of the
# source that no case has.
OF_TEXT = f"/-- The SHA-256 of the file `a`. -/\ndef fileDigest : Nat := 0x{'5a' * 32}\n"
OWN_DIGESTS: tuple[tuple[str, str, str, list[str]], ...] = (
    ("A.lean", f"theorem a : Sound b\n    0x{'5a' * 32} c\n",
     f"instance 0x{'5a' * 32}\nclaim 00\n", []),
    ("A.lean", f"theorem a : b.number =\n    ⟨0x{'5a' * 32}, c⟩\n",
     f"bytes 00\ndigest {'5a' * 32}\n", []),
    ("A.lean", f"theorem a : Sound b 0x{'5a' * 32} c\n",
     f"instance 0x{'5b' * 32}\nproof {'5a' * 32}\n", ["5a" * 32]),
    ("A.lean", f"/-- At 0x{'5a' * 32}. -/\ntheorem a : b = 0x5a\n", "", []),
    ("A.lean", f"theorem a : Sound b 0x{'5A' * 32} c\n", "", ["5a" * 32]),
    ("A.lean", f"theorem a : Sound b 0X{'5a_' * 31}5a c\n", "", ["5a" * 32]),
    ("A.lean", f"theorem a : Sound b 0x{'5a' * 31} c\n", "", ["00" + "5a" * 31]),
    ("A.lean", f"theorem a : Sound b 0x{'5A' * 32} c\n", f"digest {'5a' * 32}\n", []),
    ("A.lean", f"theorem a : b = 0x{'5a' * 33} + 0x{'5a' * 16}\n", "", []),
    (MODULE_OF_DATA, OF_TEXT, "", []),
    ("A.lean", OF_TEXT, "", ["5a" * 32]),
    (MODULE_OF_DATA, OF_TEXT.replace("fileDigest", "other"), "", ["5a" * 32]),
)


# The digests of an index, and changes of its text after which its lines were not written together:
# a line left out, one more, another digest, and what a merge leaves of two indices.
OWN_INDEX = {"language": "12", "a.lean": "34", "b.txt": "56"}
OWN_CHANGES = (
    ("34 a.lean\n", ""),
    ("56 b.txt\n", "56 b.txt\n78 c.txt\n"),
    ("34 a.lean\n", "78 a.lean\n"),
    ("34 a.lean\n", "<<<<<<< a\n34 a.lean\n=======\n78 a.lean\n>>>>>>> b\n"),
)


# Files that the cases rest on: a file of cases, and one of a release; the command that writes them;
# the data of a text, a unit, a module of the reader of code and one of the model, to which the
# terms of the command lead; and the files of the package. Where one of them is not as it was when
# the cases were written, it is told, and no other.
OWN_STALE = (
    "erat/cases/read.txt", "releases/equal-logarithm/examples.txt",
    "schemes/QuodSchemesTests/Support/WriteNativeCases.lean",
    "schemes/QuodSchemes/EqualLogarithm/Datum.lean", "library/QuodLibrary/HashTree/Datum.lean",
    "quod/Quod/Codec/Resolved.lean", "demonstrandum/Demonstrandum/Statement/Sampling.lean",
    "lakefile.toml", "lake-manifest.json", "lean-toolchain")


# An audit, and the digests of the language that it pins.
OWN_AUDITS: tuple[tuple[str, list[str]], ...] = (
    (f"/--\ninfo: language 0: 0x{'5a' * 32},\nover 7 declarations\n-/\n", ["5a" * 32]),
    (f"/-- info: 0x{'5a' * 32} -/\n/-- info: language 0: 0x5a, over 7 declarations -/\n", []),
)


def self_test() -> list[str]:
    failures = [
        f"self-test {number}: {first!r} and {second!r} are read as "
        f"{definitions(first)} and {definitions(second)}"
        for number, (first, second, apart) in enumerate(OWN_CASES, start=1)
        if (definitions(first) != definitions(second)) != apart]
    text = text_of(OWN_INDEX)
    if (found := digests_in(text)) != OWN_INDEX:
        failures.append(f"self-test of the index: in {text!r} it finds {found}")
    failures += [
        f"self-test of the index: with {new!r} for {old!r} it is taken as one"
        for old, new in OWN_CHANGES if digests_in(text.replace(old, new)) is not None]
    gone = "no/such.lean"
    if (found := not_as_written({**index("", []), gone: "12"}, index("", [gone]))) != [gone]:
        failures.append(f"self-test of the index: where {gone} is not there, {found} is told")
    failures += [
        f"self-test of the language: in {audit!r} it finds {found}"
        for audit, right in OWN_AUDITS if (found := languages(audit)) != right]
    failures += [
        f"self-test of what is published: of {source!r} in {name} it finds {found} in no case"
        for name, source, cases, right in OWN_DIGESTS
        if (found := in_no_case(digests_of(name, source), cases)) != right]
    failures += [
        f"self-test of the pins: a digest of the {program} is {'not ' * right}found in {text!r}"
        for text, program, right in OWN_PINS if taken(pin_in, text, program) != right]
    failures += [
        f"self-test of the pins: of {data!r} it finds the programs {found}"
        for data, right in OWN_PROGRAMS if (found := programs_of(data)) != right]
    return failures + [
        f"self-test of the pins: of {trees!r} it finds {found}"
        for trees, right in OWN_TREES
        if (found := not_as_pinned(trees, {"a": "12", "c": "12"})) != right]


def refused(errors: Iterable[str]) -> int:
    """Say what is not as it is to be, and what writes the cases again, and give the exit code."""
    print("".join(f"error: {error}\n" for error in errors), file=sys.stderr, end="")
    print("where the cases are not those of this tree, `just cases` writes them again, with a "
          "build of Lean", file=sys.stderr)
    return 1


def main() -> int:
    arguments = sys.argv[1:]
    if arguments not in ([], ["--write"]):
        print(__doc__, file=sys.stderr)
        return 2
    if failures := self_test():
        print("\n".join(failures), file=sys.stderr)
        return 1
    pinned_languages = languages(AUDIT.read_text(encoding="utf-8"))
    if len(pinned_languages) != 1:
        print(f"error: {AUDIT.relative_to(ROOT)}: pins {len(pinned_languages)} digests of the "
              "language and not one", file=sys.stderr)
        return 1
    language, = pinned_languages
    if arguments:
        INDEX.write_text(text_of(index(language, write_files())), encoding="utf-8")
    written = digests_in(INDEX.read_text(encoding="utf-8"))
    if written is None:
        return refused([
            f"{INDEX.relative_to(ROOT)}: its last line is not the digest of the others, so they "
            "were not written together"])
    computed = index(language, sources_in(written))
    errors = [
        f"{path}: not as it was when the native cases were written"
        for path in not_as_written(written, computed)]
    try:
        programs = pinned()
    except Refused as error:
        return refused([*errors, str(error)])
    trees, tried = (
        (CASES / name).read_text(encoding="utf-8") for name in ("tree.txt", "instances.txt"))
    errors += [
        f"{name}: the native cases have " + (f"it with the digest\n    0x{digest}\n  and the tests "
        "of the scheme pin another one" if digest else "no such program")
        for name, digest in not_as_pinned(trees, programs).items()]
    stated = published()
    errors += [
        f"{stated[digest]}: 0x{digest} is in no native case; QuodSchemesTests.Support.ReleaseCases "
        "names the instances of the cases"
        for digest in in_no_case(stated, trees + tried)]
    if errors:
        return refused(errors)
    if failures := [
            f"control: where {path} is changed, {found} is told; OWN_STALE names files of the index"
            for path in OWN_STALE if (found := told_stale(path, computed)) != [path]]:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print(f"native cases: written by the definitions of this tree, {len(computed) - 1} files and "
          f"the digest of the language; {len(programs)} programs of the schemes have the digests "
          f"that their tests pin, and {len(stated)} digests that the schemes publish are there")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
