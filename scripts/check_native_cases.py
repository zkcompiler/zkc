#!/usr/bin/env python3
"""Check that the cases of the native side were written by the Lean definitions of this tree.

The files in `erat/cases` say what Lean's reader and writer of code do and how code runs in Lean's
meaning, and the tests in `erat/` compare the native ones with them. They are right for the
definitions that wrote them. This check finds a definition that changed after them, with no
build: the index of the cases, `erat/cases/sources.txt`, holds the SHA-256 of the definitions of
each module that an answer rests on, of the version of Lean and of each file of cases, and the
check computes them again.

The modules are those that the reader of code in hand, the digests, the closing of a deployment and
the meaning of code reach through their imports; the modules that say what a hash is asked and
answers; those that say what a use of a unit is, which units the library has, what a unit of the
cases declares there and what its functions compute; those that say in which library a scheme is
run, which gives the meaning of code its formats and its ranks; and those of the tests that choose
the programs and write the files. The units are listed here by name, and the check asks that each
module that the catalogue of the library imports is among the modules, so no unit of the library is
left out. The version of Lean counts, since Lean derives the text of a tree from the definitions. A
program of a scheme and what its author chooses of a deployment are among the cases as bytes that
are read and run: what Lean says of them does not rest on how they are made, so no module that
writes them is here. The digest of a program says whether it is the scheme's: the check asks that
the verifier and the prover of each scheme are among the cases with the digests that the tests of
the scheme pin. It asks the same of each digest that stands in a source of a scheme, where its
theorems name the instance that they speak of and its programs. So no digest is published whose
verdicts no test compares. The one digest of another thing that stands there is that of a text, in
the module of its data, and `check_texts.py` compares it with the text.

The verdict of an instance goes through many modules that say much else, and no list here has them.
The audit of the schemes pins the digest of the language, which is of every declaration that a
verdict goes through, and its build refuses another. The index holds that digest as well, so where
it moves the cases are asked for again.

Of a module the definitions count: the text without comments, imports, theorems, examples and
guards. A change of a proof or of a comment is no change here. Text that is not known to be one
of these counts, so a mistake about it asks for the cases once too often and not too seldom.

`just cases` runs this script with `--write`: it builds the command that writes the cases, puts the
files that the command writes in the place of those that are there, and writes the index of them.
The index is written in no other way, so it is of what Lean wrote: a file of cases that is changed,
left out or added by hand is refused, and `--write` brings back Lean's.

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

from check_digests import PROGRAMS as PROGRAMS_PINNED, SCHEMES, TESTS, pins
from check_layers import SOURCE_FOLDERS, imports_of
from check_lean_hygiene import ROOT
from check_texts import DIGEST as DIGEST_OF_TEXT, MODULE as MODULE_OF_DATA
from run_main import run_main

CASES = ROOT / "erat" / "cases"
INDEX = CASES / "sources.txt"

# What an answer is computed with, with all that it imports: the reader of code in hand, the
# digests of a program and of an instance, the closing of a deployment, and the meaning of code.
ANSWERS = ("Quod.Codec.Instance", "Demonstrandum.Semantics.Spec.Eval")
# What a hash is asked and answers, alone.
HASHES = ("Demonstrandum.Statement.Rule", "Demonstrandum.Statement.Rule.Answer")
# The units of the library.
CATALOGUE = "QuodLibrary.Catalogue"
# What a use of a unit is, and what the units of the library and of the cases declare and compute,
# alone. The last is the tests' own unit.
UNITS = (
    "Quod.Datum.Selection", "QuodLibrary.Arithmetic.Datum", "QuodLibrary.Arithmetic.Spec",
    "QuodLibrary.Arithmetic.Spec.Presented", "QuodLibrary.Arithmetic.Spec.Residues",
    "QuodLibrary.Arithmetic.Unit", CATALOGUE, "QuodLibrary.Catalogue.Datum",
    "QuodLibrary.Clear.Datum", "QuodLibrary.Clear.Unit", "QuodLibrary.Digest.Datum",
    "QuodLibrary.Digest.Spec", "QuodLibrary.Digest.Unit", "QuodLibrary.Flat.Datum",
    "QuodLibrary.Flat.Spec", "QuodLibrary.Flat.Unit", "QuodLibrary.HashTree.Datum",
    "QuodLibrary.HashTree.Spec", "QuodLibrary.HashTree.Unit", "QuodLibrary.PrimeGroup.Datum",
    "QuodLibrary.PrimeGroup.Spec", "QuodLibrary.PrimeGroup.Unit", "QuodLibrary.Transport.Datum",
    "QuodLibrary.Transport.Opening.Spec", "QuodLibrary.Transport.Spec",
    "QuodLibrary.Transport.Unit", "DemonstrandumTests.Support.Kinds")
# What a library of units is, with the meaning that it gives code, and the libraries that the
# schemes of the cases are run in, alone. That of equal ratio is with its instance.
LIBRARIES = (
    "Demonstrandum.Statement.Catalogue", "Demonstrandum.Statement.Ownership",
    "Demonstrandum.Statement.Supplied", "QuodSchemes.EqualRatioLine.Instance",
    "QuodSchemes.EqualRatioLine.Spec", "QuodSchemes.OpenedEntry.Spec",
    "QuodSchemes.OpenedEntry.Spec.Units", "QuodSchemes.RepeatedRound.Spec")
# The programs that the cases take from other tests, the fields of the tests, and the words of a
# tree, alone.
PROGRAMS = (
    "QuodLibraryTests.Support.Primes", "QuodTests.Codec.Forms", "QuodTests.Codec.Words",
    "QuodTests.Datum.Check.Holding")
# The command that writes the files, with what it imports of its own folder.
COMMAND = "QuodSchemesTests.Support.WriteNativeCases"
# The version of Lean, which derives the words of a tree from the definitions.
TOOLCHAIN = ROOT / "lean-toolchain"
# The audit that pins the digest of the language, and what the index calls that digest.
AUDIT = TESTS / "Axioms.lean"
LANGUAGE = "language"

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
            kept.append(found[0])
    return "".join([*kept, text[at:]])


def definitions(text: str) -> list[str]:
    """The commands of a source that count, each with one space between two words."""
    commands: list[str] = []
    unfinished = False  # whether the last command is as yet attributes and modifiers alone
    for line in without_comments(text).splitlines():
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
            kept.append(" ".join(command.split()))
    return kept


def path_of(module: str) -> Path | None:
    """The source of a module of this repository; none for a module of the toolchain."""
    for folder, roots in SOURCE_FOLDERS.items():
        if module.split(".")[0] in roots:
            return ROOT / folder / Path(*module.split(".")).with_suffix(".lean")
    return None


def reached(roots: tuple[str, ...], within: str = "") -> set[str]:
    """Some modules of this repository with all that they import, of the names that begin so."""
    found: set[str] = set()
    waiting = list(roots)
    while waiting:
        module = waiting.pop()
        path = path_of(module)
        if path is None or module in found or not module.startswith(within):
            continue
        found.add(module)
        waiting += [name for name, _ in imports_of(path.read_text(encoding="utf-8"))]
    return found


def modules() -> list[str]:
    """The modules that the index is of."""
    writers = reached((COMMAND,), COMMAND.rpartition(".")[0])
    return sorted({
        *reached(ANSWERS), *HASHES, *UNITS, *LIBRARIES, *PROGRAMS, *writers})


def units_left_out(catalogue: str, listed: set[str]) -> list[str]:
    """The modules that a catalogue of units imports and that are not listed."""
    return [name for name, _ in imports_of(catalogue) if name not in listed]


def languages(audit: str) -> list[str]:
    """The digests of the language that an audit pins."""
    return re.findall(r"\binfo: language \d+: 0x([0-9a-f]{64}),", audit)


def files() -> list[Path]:
    """The files of cases that are there."""
    return sorted(path for path in CASES.rglob("*.txt") if path != INDEX)


def write_files() -> None:
    """Let Lean write the files of cases, and put them in the place of those that are there."""
    with TemporaryDirectory() as folder:
        if run_main(COMMAND, folder) != 0:
            raise SystemExit("error: Lean does not write the native cases")
        for path in files():
            path.unlink()
        shutil.copytree(folder, CASES, dirs_exist_ok=True)


def index(language: str) -> dict[str, str]:
    """What the index is to hold: that digest of the language, and a digest for each path."""
    digests = {LANGUAGE: language}
    for module in modules():
        path = path_of(module)
        assert path is not None
        text = "\n".join(definitions(path.read_text(encoding="utf-8")))
        digests[path.relative_to(ROOT).as_posix()] = sha256(text.encode()).hexdigest()
    for path in (TOOLCHAIN, *files()):
        digests[path.relative_to(ROOT).as_posix()] = sha256(path.read_bytes()).hexdigest()
    return digests


def pinned() -> dict[str, str]:
    """The digests that the tests of the schemes pin, by the names that the cases have for the
    programs."""
    found = {}
    for scheme in sorted(path.name for path in SCHEMES.iterdir() if path.is_dir()):
        for program, pin in zip(PROGRAMS_PINNED, pins(TESTS / scheme / "Digest.lean"), strict=True):
            found[f"{scheme}.{program}"] = pin.hex()
    return found


def not_as_pinned(trees: str, digests_pinned: dict[str, str]) -> list[str]:
    """The programs with a pinned digest that are not among the cases with that digest."""
    lines = [line.split(" ", 1) for line in trees.splitlines()]
    names, digests = (
        [value for word, value in lines if word == kind] for kind in ("program", "digest"))
    told = dict(zip(names, digests, strict=True))
    return [name for name, pin in digests_pinned.items() if told.get(name) != pin]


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
    ("def a : Nat := 1\n", "/-- One. -/\ndef a : Nat :=\n  1 -- one\n", SAME),
    ("def a : Nat := 1\n", "def a : Nat := 2\n", OTHER),
    ("def a : Nat := 1\n", "import B\n\ndef a : Nat := 1\n\ntheorem b : a = 1 := by\n  rfl\n",
     SAME),
    ("def a : Nat := 1\n", "@[simp]\ntheorem b : 1 = 1 := rfl\n\ndef a : Nat := 1\n", SAME),
    ("@[simp] theorem b : 1 = 1 := rfl\n", "private theorem c (n : Nat) : n = n\n| _ => rfl\n",
     SAME),
    ("theorem b : p := by\n  exact q\ntermination_by n\n", "", SAME),
    ("def a : Nat := 1\n", "@[simp]\ndef a : Nat := 1\n", OTHER),
    ("def a := \"a tag\"\n", "def a := \"another tag\"\n", OTHER),
    ("def a := \"--\" ++ x\n", "def a := \"--\" ++ y\n", OTHER),
    ("def a := '\"' -- \"\ndef b := 1\n", "def a := '\"' -- \"\ndef b := 2\n", OTHER),
    ("def a := 1\n/- /- -/ def b := 1 -/\n", "def a := 1\n", SAME),
    ("def a := x' - 1\n", "def a := x' - 2\n", OTHER),
    ("def a := 1\n\n#guard a == 1\n", "def a := 1\n", SAME),
    ("inductive A where\n  | b\n  | c\n", "inductive A where\n  | c\n  | b\n", OTHER),
    ("mutual\ntheorem a : p := q\nend\n", "mutual\nend\n", SAME),
)


# The programs of a file of cases, and those that are not found there with the digest 12.
OWN_TREES: tuple[tuple[str, list[str]], ...] = (
    ("program a\nbytes 00\ndigest 12\nwords b\nprogram c\nbytes 01\ndigest 12\n", []),
    ("program a\nbytes 00\ndigest 12\nwords b\nprogram c\nbytes 01\ndigest 13\n", ["c"]),
    ("program c\nbytes 00\ndigest 12\nwords program a\n", ["a"]),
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


# A catalogue, the modules of an index, and those that the index leaves out.
OWN_UNITS: tuple[tuple[str, set[str], list[str]], ...] = (
    ("module\n\npublic import A.Unit\npublic import B.Unit\n", {"A.Unit", "B.Unit"}, []),
    ("module\n\npublic import A.Unit\npublic import B.Unit\n", {"A.Unit", "B.Datum"}, ["B.Unit"]),
)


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
    failures += [
        f"self-test of the units: of {catalogue!r} it finds {found}"
        for catalogue, listed, right in OWN_UNITS
        if (found := units_left_out(catalogue, listed)) != right]
    failures += [
        f"self-test of the language: in {audit!r} it finds {found}"
        for audit, right in OWN_AUDITS if (found := languages(audit)) != right]
    failures += [
        f"self-test of what is published: of {source!r} in {name} it finds {found} in no case"
        for name, source, cases, right in OWN_DIGESTS
        if (found := in_no_case(digests_of(name, source), cases)) != right]
    return failures + [
        f"self-test of the pins: of {trees!r} it finds {found}"
        for trees, right in OWN_TREES
        if (found := not_as_pinned(trees, {"a": "12", "c": "12"})) != right]


def main() -> int:
    arguments = sys.argv[1:]
    if arguments not in ([], ["--write"]):
        print(__doc__, file=sys.stderr)
        return 2
    if failures := self_test():
        print("\n".join(failures), file=sys.stderr)
        return 1
    catalogue = path_of(CATALOGUE)
    assert catalogue is not None
    if units := units_left_out(catalogue.read_text(encoding="utf-8"), set(modules())):
        print(f"error: a unit of the library is in no list here: {', '.join(units)}",
              file=sys.stderr)
        return 1
    pinned_languages = languages(AUDIT.read_text(encoding="utf-8"))
    if len(pinned_languages) != 1:
        print(f"error: {AUDIT.relative_to(ROOT)}: pins {len(pinned_languages)} digests of the "
              "language and not one", file=sys.stderr)
        return 1
    if arguments:
        write_files()
    computed = index(*pinned_languages)
    if arguments:
        INDEX.write_text(
            "".join(f"{digest} {path}\n" for path, digest in computed.items()), encoding="utf-8")
    lines = INDEX.read_text(encoding="utf-8").splitlines()
    written = {path: digest for digest, path in (line.split(" ", 1) for line in lines)}
    errors = [
        f"{path}: not as it was when the native cases were written"
        for path in sorted(written.keys() | computed.keys())
        if written.get(path) != computed.get(path)]
    programs = pinned()
    trees = (CASES / "tree.txt").read_text(encoding="utf-8")
    errors += [
        f"{name}: not in the native cases with the digest that the tests of the scheme pin"
        for name in not_as_pinned(trees, programs)]
    stated, verdicts = published(), (CASES / "verdicts.txt").read_text(encoding="utf-8")
    errors += [
        f"{stated[digest]}: 0x{digest} is in no native case; QuodSchemesTests.Support.ReleaseCases "
        "names the instances of the cases"
        for digest in in_no_case(stated, trees + verdicts)]
    if errors:
        print("".join(f"error: {error}\n" for error in errors), file=sys.stderr, end="")
        print("`just cases` writes them again, with a build of Lean", file=sys.stderr)
        return 1
    print(f"native cases: written by the definitions of this tree, {len(computed) - 1} files and "
          f"the digest of the language; {len(programs)} programs of the schemes have the digests "
          f"that their tests pin, and {len(stated)} digests that the schemes publish are there")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
