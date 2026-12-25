#!/usr/bin/env python3
"""Check that the cases of the native side were written by the Lean definitions of this tree.

The files in `erat/cases` say what Lean's reader and writer of code do and how code runs in Lean's
meaning, and the tests in `erat/` compare the native ones with them. They are right for the
definitions that wrote them. This check finds a definition that changed after them, with no
build: the index of the cases, `erat/cases/sources.txt`, holds the SHA-256 of the definitions of
each module that an answer rests on, of the version of Lean and of each file of cases, and the
check computes them again.

The modules are those that the reader of code in hand, the digest and the meaning of code reach
through their imports; the modules that say what a use of a unit is, what a unit of the cases
declares there and what its functions compute; those that say in which library a scheme is run,
which gives the meaning of code its formats and its ranks; and those of the tests that choose the
programs and write the files. The version of Lean counts, since Lean derives the text of a tree
from the definitions. A program of a scheme is among the cases as bytes that are read and run: what
Lean says of them does not rest on how the scheme's code is made, so no module that writes it is
here.

Of a module the definitions count: the text without comments, imports, theorems, examples and
guards. A change of a proof or of a comment is no change here. Text that is not known to be one
of these counts, so a mistake about it asks for the cases once too often and not too seldom.

`just cases` writes the cases with a build of Lean, and then the index with `--write`. An index
that is written without the cases passes this check: it finds what was forgotten, and nothing
else.
"""

from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import re
import sys

from check_layers import SOURCE_FOLDERS, imports_of
from check_lean_hygiene import ROOT

CASES = ROOT / "erat" / "cases"
INDEX = CASES / "sources.txt"
FILES = (
    "fields.txt", "forms.txt", "hashes.txt", "read.txt", "runs.txt", "schemes.txt", "tree.txt")

# What an answer is computed with, with all that it imports: the reader of code in hand, the
# digest, and the meaning of code.
ANSWERS = ("Quod.Codec.Digest", "Demonstrandum.Semantics.Spec.Eval")
# What a use of a unit is, and what the units of the cases declare and compute, alone. The last is
# the tests' own unit.
UNITS = (
    "Quod.Datum.Selection", "Quod.Datum.Unit", "Quod.Datum.Deployment", "Quod.Codec.Deployment",
    "QuodLibrary.Arithmetic.Datum", "QuodLibrary.Arithmetic.Spec",
    "QuodLibrary.Arithmetic.Spec.Presented", "QuodLibrary.Arithmetic.Spec.Residues",
    "QuodLibrary.Catalogue", "QuodLibrary.HashTree.Datum", "QuodLibrary.HashTree.Spec",
    "QuodLibrary.Transport.Datum", "QuodLibrary.Transport.Opening.Spec",
    "QuodLibrary.Transport.Spec", "QuodLibrary.Transport.Unit",
    "QuodSchemesTests.OpenedEntry.Catalogue", "DemonstrandumTests.Support.Kinds")
# What a library of units is, with the meaning that it gives code, and the libraries that the
# schemes of the cases are run in, alone.
LIBRARIES = (
    "Demonstrandum.Statement.Catalogue", "Demonstrandum.Statement.Ownership",
    "QuodSchemes.EqualRatioLine.Spec", "QuodSchemes.OpenedEntry.Spec",
    "QuodSchemes.RepeatedRound.Spec")
# The programs that the cases take from other tests, the fields of the tests, and the words of a
# tree, alone.
PROGRAMS = (
    "QuodLibraryTests.Support.Primes", "QuodTests.Codec.Forms", "QuodTests.Codec.Words",
    "QuodTests.Datum.Check.Holding")
# The command that writes the files, with what it imports of its own folder.
COMMAND = "QuodSchemesTests.Support.WriteNativeCases"
# The version of Lean, which derives the words of a tree from the definitions.
TOOLCHAIN = ROOT / "lean-toolchain"

# A comment, or a literal in which the marks of a comment are none.
LITERAL_OR_COMMENT = re.compile(
    r"""(?P<open>/-)|(?P<line>--[^\n]*)|"(?:\\.|[^"\\])*"|(?<![\w'!?])'(?:\\[^']+|[^\\'\n])'""",
    re.S)
# What may stand before the word that says what a command is.
BEFORE = re.compile(
    r"\s*(?:@\[[^\]]*\]|(?:public|private|protected|meta|noncomputable|local|scoped)\b)")
# Commands that define nothing that an answer is computed with.
NOT_DEFINING = re.compile(r"\s*(?:theorem|lemma|example|import|module)\b|\s*#guard\b")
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
    return sorted({*reached(ANSWERS), *UNITS, *LIBRARIES, *PROGRAMS, *writers})


def index() -> dict[str, str]:
    """What the index is to hold: a digest for each path."""
    digests = {}
    for module in modules():
        path = path_of(module)
        assert path is not None
        text = "\n".join(definitions(path.read_text(encoding="utf-8")))
        digests[path.relative_to(ROOT).as_posix()] = sha256(text.encode()).hexdigest()
    for path in (TOOLCHAIN, *(CASES / name for name in FILES)):
        digests[path.relative_to(ROOT).as_posix()] = sha256(path.read_bytes()).hexdigest()
    return digests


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


def self_test() -> list[str]:
    return [
        f"self-test {number}: {first!r} and {second!r} are read as "
        f"{definitions(first)} and {definitions(second)}"
        for number, (first, second, apart) in enumerate(OWN_CASES, start=1)
        if (definitions(first) != definitions(second)) != apart]


def main() -> int:
    if failures := self_test():
        print("\n".join(failures), file=sys.stderr)
        return 1
    computed = index()
    if sys.argv[1:] == ["--write"]:
        INDEX.write_text(
            "".join(f"{digest} {path}\n" for path, digest in computed.items()), encoding="utf-8")
        print(f"native cases: the index of {len(computed)} files is written")
        return 0
    lines = INDEX.read_text(encoding="utf-8").splitlines()
    written = {path: digest for digest, path in (line.split(" ", 1) for line in lines)}
    changed = sorted(
        path for path in written.keys() | computed.keys()
        if written.get(path) != computed.get(path))
    if changed:
        for path in changed:
            print(f"error: {path}: not as it was when the native cases were written",
                  file=sys.stderr)
        print("`just cases` writes them again, with a build of Lean", file=sys.stderr)
        return 1
    print(f"native cases: written by the definitions of this tree, {len(computed)} files")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
