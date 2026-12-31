#!/usr/bin/env python3
"""Run `just path` and `just instance` on the texts of the schemes and on others, and compare how
each run ends.

    python3 scripts/check_path.py

Each of the four results is reached at the text of the opened entry, whose deployment has a
commitment beside the line. It is proved from its own text. With another commitment it is another
instance and is incomplete. Three texts could be taken for the released one: that with a smaller
bound, that with another relation and that with no goal have the digests of its instance, and are
incomplete. Three native tools could be taken for `erat`: one takes every proof and spoils the one
that it makes, one rejects every proof, and one spoils its proof and then rejects it, as Lean does.
The command fails with each. It runs the tool that Cargo names. The file of the witness is gone when
the native tool verifies.

The equality of two logarithms is proved from its text at a claim that has a witness, and is refused
at a claim of two logarithms that differ. With a bound that reads the size of its field and the
slot of its line it is the same instance, and is incomplete: the published form of a goal reads the
static naturals alone.

One text has four schemes: sum-check of a table, and what calls it, a tree of products and a circuit
of gates, by the value of its outputs at a point and by the outputs. Each is proved at a claim that
holds, and a claim of another result is refused. With relations that hold of every claim the native
tool makes a proof of no such claim. The first scheme is the same instance in a text that ends
before the second one, and is proved there too. With a difference and an inverse in the check of its
verifier it is another instance, which no theorem is about. These schemes have static naturals: a
word that is no list of numbers is refused, and so are more columns than any run has.

A claim and a witness in files give what they give as expressions. Three schemes, whose text stands
here, have a claim of any size. One is over a table, and is run up to 65,536 parts of its types
together. A table with an entry that is false is refused, and so are bytes that are no table. The
second one takes a string that is longer than the native tool takes by itself, and its verifier can
be made as slow as is wanted. The third one takes a natural, and is run up to 16,384 digits of it to
the base 128. The command fails where Lean is not done in the time that is given.
A file of 64 MiB is read, and with one of a byte more the command fails. An error that is longer
than what a pipe holds is written whole.

Under a theorem stands how large its bound is at 2^64 and at 2^80 queries. Each such line is
computed here as well, from the bound of the text, with fractions of Python.

`just instance` writes the folder of the instance that `just path` runs at the same naturals, with
no static natural and with two, and `erat` proves and verifies with it. It ends as `just path` does
where a goal has no theorem, writes nothing of a text that is refused or where Lean is not done in
time, and leaves a folder that is there as it is.

An error of a program is no result: the command fails where a build fails, where a program is not
found and where what it says is not written.

Texts other than the released ones, and these tools, are written to a folder for temporary files.
The folder that `just path` makes there is gone after each run, also after one that a signal ends,
and the work tree is as it was.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from fractions import Fraction
from functools import partial
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from run_path import COMMAND, RESULTS, SIGNALS, native_tool
from sources import ROOT

# Its deployment has a tree of hashes as a commitment beside the line.
TEXT = ROOT / "schemes" / "QuodSchemes" / "OpenedEntry" / "opened_entry.quod"
RELEASED = ("-", "true", "[0, 0, 0, 0]")
THEOREMS = "QuodSchemes.OpenedEntry.Published."
NONE = "no theorem of the library publishes"
# What is said of the two goals, where no theorem is about the instance.
NO_GOAL = f"soundness: {NONE} this goal\ncompleteness: {NONE} this goal\n"
# What is said after the goals, where one of them has a theorem.
ABOUT = "The theorems are about the instance, and none is about one claim.\n"
# How many seconds a run is waited for.
LONGEST = 900
# The passage of the text that says its goals, with the numbers that they are written with, and what
# its relation gives.
GOALS = re.compile(r"    lines = .*    goal completeness <= 0\n", re.DOTALL)
RELATION = "return if claim then zeros else false"


def elements(*numbers: int, size: int = 32) -> str:
    """The expression of the type `bytes` for elements of a field, each of 32 bytes, or for numbers
    of another size. A string has a character of ASCII that is shown as itself, but for two."""
    written = b"".join(number.to_bytes(size, "little") for number in numbers)
    shown = set(range(0x20, 0x7f)) - set(b'"\\')
    return '"' + "".join(chr(byte) if byte in shown else f"\\x{byte:02x}" for byte in written) + '"'


def bound(value: Callable[[int], Fraction], *classes: str) -> str:
    """The line on the bound of a goal, whose value is a function of the queries of each class: at
    these numbers of queries one between zero and one half. A number is at most a power of two where
    its tenth power is at most the tenth power of this."""
    def said(queries: int) -> str:
        worth = value(queries)
        tenths = 0
        while worth ** 10 * 2 ** (tenths + 1) <= 1:
            tenths += 1
        return f"at most 2^-{tenths // 10}.{tenths % 10}"
    names = " = ".join(f"`{name}::queries`" for name in classes)
    return f"  bound: {said(2 ** 64)} at {names} = 2^64, {said(2 ** 80)} at 2^80\n"


def opened(queries: int) -> Fraction:
    """The bound of the soundness of the opened entry, where a player asks as many hashes of the
    tree as lines."""
    hashes = queries + 6
    return ((queries + 4) * Fraction((2 ** 128 + 1) ** 3, 2 ** (384 + 128))
            + hashes * (3 * hashes + 2 * queries + 2) * Fraction(1, 2 ** 256))


OPENED_BOUND = bound(opened, "line", "entries")
# The line on the bound of a completeness.
NOTHING = "  bound: 0\n"

LOGARITHM_THEOREMS = "QuodSchemes.EqualLogarithm.Published."
# Its soundness with a number that no program reads and with the size of its field.
COUNTED = """    share = 2 ^ (4 * line::slot)
    goal soundness <= (line::queries + 1) * ((share + 1) / share * (1 / size<field>))
"""
LOGARITHM = ROOT / "schemes" / "QuodSchemes" / "EqualLogarithm" / "equal_logarithm.quod"
MODULUS, ORDER = (int(re.search(rf"{name} = (\d+)", LOGARITHM.read_text(encoding="utf-8"))[1])
                  for name in ("modulus", "order"))
LOGARITHM_BOUND = bound(
    lambda queries: (queries + 1) * Fraction(2 ** 256 + 1, 2 ** 256 * ORDER), "line")


def logarithms(other: int = 0) -> tuple[str, str, str]:
    """The words of a claim of the equality of two logarithms and of its witness, at the group of
    the text: two elements of the order, and their multiples by seven, or the second by seven and
    another number."""
    g, h = (pow(base, (MODULUS - 1) // ORDER, MODULUS) for base in (2, 3))
    claim = (g, h, pow(g, 7, MODULUS), pow(h, 7 + other, MODULUS))
    return ("-", elements(*claim, size=512), elements(7))


# Sum-check, a tree of products whose layers are checked by it, and a circuit: a text of four
# schemes, of which the second begins at this line. Their relations stand as the first of each pair,
# and hold of every claim as the second.
SUMS = ROOT / "schemes" / "QuodSchemes" / "SumCheck" / "sum_check.quod"
TREE = "// The tree of products."
# The equation of the verifier of the first, and one that says the same.
EQUATION = "product<d, n>(table, last.0) == last.1"
OTHERWISE = "(product<d, n>(table, last.0) - last.1) * field::inv(field::of(2)) == field::of(0)"
RELATIONS = (
    ("relation Adds of Sum: total<d, 2 ^ n>(table) == sum\n", "relation Adds of Sum: true\n"),
    ("relation Multiplies of Product: multiplied<2 ^ n>(inputs) == output\n",
     "relation Multiplies of Product: true\n"),
    ("relation ComputesAt of OutputAt: evaluate<w>(through<w, n>(circuit, inputs), point) == output"
     "\n", "relation ComputesAt of OutputAt: true\n"),
    ("relation Computes of Output: agree<2 ^ w>(through<w, n>(circuit, inputs), outputs)\n",
     "relation Computes of Output: true\n"),
)


# What the command says of the goals of each, at the sizes of the claims below. A coin is a block of
# 64 bytes, whose value is an element of the field, and at these sizes the verifier draws one at a
# time. A query and a turn of coins add the same: a degree over the order of the field, times a
# power of the bias of a coin. The power is one, and `w + 1` in the goal of a circuit by its
# outputs.
SUMS_THEOREMS = "QuodSchemes.SumCheck.Published."
BIAS, FIELD = Fraction(2 ** 256 + 1, 2 ** 256), 2 ** 255 - 19
SUMS_PROVED, PRODUCTS_PROVED, VALUE_PROVED, OUTPUTS_PROVED = (
    f"soundness: {SUMS_THEOREMS}{name}.sound_goal at {sizes}\n"
    f"{bound(lambda queries: (queries + turns) * BIAS ** power * Fraction(degree, FIELD), 'line')}"
    f"completeness: {SUMS_THEOREMS}{name}.complete_goal at {sizes}\n{NOTHING}proved:"
    for name, sizes, turns, power, degree in (
        ("Table", "d = 2, n = 2", 2, 1, 2), ("Tree", "n = 2", 2 * 3 // 2, 1, 3),
        ("CircuitAt", "w = 1, n = 1", 4, 1, 3), ("Circuit", "w = 1, n = 1", 1 + 4, 1 + 1, 1 + 3)))


def numbers_of(*numbers: int) -> str:
    """The expression of a sequence of elements of a field."""
    return f"[{', '.join(f'field::of({number})' for number in numbers)}]"


def added(total: int) -> tuple[str, str, str]:
    """The words of the claim that this is the sum of the products of the rows of a table."""
    rows = ", ".join(numbers_of(*row) for row in ((3, 5), (4, 6), (7, 8), (9, 10)))
    return ("2,2", f"([{rows}], field::of({total}))", "()")


def multiplied(product: int) -> tuple[str, str, str]:
    """The words of the claim that this is the product of four numbers."""
    return ("2", f"({numbers_of(3, 4, 5, 6)}, field::of({product}))", "()")


# A layer of two gates and its inputs: the first gate adds them, and the second one multiplies them.
GATES = ", ".join(f"(field::of({kind}), {numbers_of(0)}, {numbers_of(1)})" for kind in (0, 1))
LAYER = f"[[{GATES}]], {numbers_of(3, 5)}"


def computed(product: int) -> tuple[str, str, str]:
    """The words of the claim that the outputs of the layer are eight and this number."""
    return ("1,1", f"({LAYER}, {numbers_of(8, product)})", "()")


def computed_at(value: int) -> tuple[str, str, str]:
    """The words of the claim that the outputs of the layer have this value at the point two."""
    return ("1,1", f"({LAYER}, {numbers_of(2)}, field::of({value}))", "()")


# Three schemes with a claim of any size. The types of the first have five parts together, and one
# for each entry of the table.
CLAIMS = """module claims

def whole<size: nat>(table: [bool; size]) -> bool:
    mut found = true
    for i in 0..size:
        found := found and table[i]
    return found

def slowly<count: nat>() -> bool:
    mut found = true
    for i in 0..count:
        for j in 0..count:
            found := not found
    return found

pub protocol Look<size: nat> roles(P, public V)(table: [bool; size] @(P, V), nothing: () @P):
    said <- send whole<size>(table) from P to V
    drawn <- draw index<2> from V to P
    guard @V said and whole<size>(table)

pub protocol Hear<count: nat> roles(P, public V)(said: bytes @(P, V), nothing: () @P):
    drawn <- draw index<2> from V to P
    guard @V slowly<count>()

pub protocol Count roles(P, public V)(number: nat @(P, V), nothing: () @P):
    drawn <- draw index<2> from V to P
    guard @V number == number

relation Whole of Look: whole<size>(table)
relation Any of Hear: true
relation Every of Count: true

scheme Table of Look:
    relation = Whole
    deployment = line(purpose = "table", format = 0):
        line = transport 1 (slot = 1, hash = "sha2-256.mgf1")
    goal soundness <= 0
    goal completeness <= 0

scheme String of Hear:
    relation = Any
    deployment = line(purpose = "string", format = 0):
        line = transport 1 (slot = 1, hash = "sha2-256.mgf1")
    goal soundness <= 0
    goal completeness <= 0

scheme Number of Count:
    relation = Every
    deployment = line(purpose = "number", format = 0):
        line = transport 1 (slot = 1, hash = "sha2-256.mgf1")
    goal soundness <= 0
    goal completeness <= 0
"""


def accepted(claim: int, witness: int) -> str:
    """The line on a proof that both verdicts accept, of a claim and a witness of some bytes. The
    limit is twice these, and 1,024 bytes for each part of the largest scheme."""
    limit = LARGEST + 2 * (claim + witness)
    return (f"accepted: `erat verify --limit {limit}` takes the proof of `erat prove`, and so does "
            "the instance in Lean\n")


# The most bytes of a file that is read, and a name that is longer than what a pipe holds of what is
# written to it and not read yet.
LARGEST = 1024 * 65536
LONG = "x" * 120000
# The entries of the largest table that is taken, each of one byte.
MOST = 65536 - 5
# Each table by its number of entries and by its last one, as a byte of the file, with the code that
# the command ends with and what it says. No theorem is about this scheme.
TABLES = (
    (MOST, 1, 1, accepted(MOST, 0)),
    (MOST, 0, 2, "refused: the relation Whole does not hold of the claim and the witness"),
    (MOST, 2, 2, "refused: the claim: these bytes are the canonical bytes of no value"),
    (MOST + 1, 1, 2, "refused: the claim, the witness and the transcript of Table have more than "
     "65536 parts at these static naturals"),
)
# A string of 1 MiB with its length before it, as the digits of the natural to the base 128.
STRING = bytes([0x80, 0x80, 0x40]) + bytes(2 ** 20)
# The most digits of a natural in a claim. Each byte is one, and all but the last have their high
# bit set. None is run here that is much longer: where it was not refused, Lean would take all
# memory.
DIGITS = 2 ** 14
LATE = "at these static naturals\n"

# Native tools that are not `erat`, each with the code that the command ends with and what it says.
# The claim of the released scheme is true, so any coins accept it, and a proof with a byte more is
# rejected for that byte. The last tool is `erat` where it is asked to verify and finds no witness.
TOOLS = (
    ("a tool that takes every proof", """[ "$1" = verify ] && exit 0
"$ERAT" "$@" && printf 0 >> "$9"
""", 3, "failed: the verdicts on the proof differ: `erat verify` gives accepted, and the instance "
     "in Lean gives rejected"),
    ("a tool that rejects every proof", """[ "$1" = verify ] && exit 1
"$ERAT" "$@"
""", 3, "failed: the verdicts on the proof differ: `erat verify` gives rejected, and the instance "
     "in Lean gives accepted"),
    ("a tool that spoils its proof", """"$ERAT" "$@" || exit $?
[ "$1" = verify ] || printf 0 >> "$9"
""", 3, "failed: the proof of `erat prove` is rejected"),
    ("a tool whose proof is a pipe", """[ "$1" = verify ] && exit 0
mkfifo "$9"
""", 3, "/proof is no regular file"),
    ("a tool that looks for the witness", """[ "$1" = verify ] && [ -e "$3/witness" ] && exit 3
"$ERAT" "$@"
""", 0, "proved:"),
)


@dataclass(frozen=True)
class Case:
    """A run: its words after the file and the scheme, what is changed in the text, the code that it
    ends with, and what it says."""
    name: str
    words: tuple[str, ...]
    code: int
    said: tuple[str, ...]
    changed: tuple[str | re.Pattern[str], str] | None = None
    released: bool = False  # whether it shows the digests of the first run


CASES = (
    Case("a smaller bound", RELEASED, 1,
         (f"soundness: {NONE} this goal; {THEOREMS}sound_opening_goal is about this instance with "
          "another bound\n",
          f"completeness: {THEOREMS}complete_opening_goal\n{NOTHING}incomplete: {NONE} soundness "
          f"of this instance as the text states it\n\n{ABOUT}"
          "The bound of completeness is of the chance", "nothing is said of time"),
         ("line::queries + 4", "line::queries + 3"), True),
    Case("another relation", RELEASED, 1,
         (f"soundness: {NONE} this goal; {THEOREMS}sound_opening_goal is about this instance with "
          "another relation",
          f"completeness: {NONE} this goal; {THEOREMS}complete_opening_goal"),
         (RELATION, "return zeros"), True),
    Case("no goal", RELEASED, 1, ("incomplete: the scheme states no goal",), (GOALS, ""), True),
    Case("one goal of the two", RELEASED, 0,
         (f"soundness: {THEOREMS}sound_opening_goal\n{OPENED_BOUND}proved: every goal that "
          "the text states",
          "Where the text states no goal of a property, soundness or completeness, it is not "
          f"claimed.\n{ABOUT}The bound of soundness is of the chance",
          "witness is related to.\nIn the theorems the hash"),
         ("    goal completeness <= 0\n", ""), True),
    Case("another commitment", RELEASED, 1,
         (NO_GOAL, f"incomplete: {NONE} soundness, completeness"), ("= tree 1", "= flat 1")),
    Case("a claim that the relation does not hold of", ("-", "false", RELEASED[2]), 2,
         ("refused: the relation Zero does not hold",)),
    Case("a natural too many", ("2", *RELEASED[1:]), 2,
         ("refused: Entry has the static naturals none\n",)),
    Case("a text that is not in UTF-8", RELEASED, 2, ("refused: the text is not in UTF-8",),
         ("relation Zero of Opening:", "relation Zero\xff of Opening:")),
    Case("a word too few", RELEASED[:2], 2, ("refused: the words are not those",)),
    # The relation of this text holds of the claim, and the verifier takes a proof of a false one
    # only where the natural that it draws is the entry of the vector.
    Case("a claim that the verifier rejects", ("-", "false", RELEASED[2]), 3,
         ("failed: `erat prove` gives no proof that its verifier accepts",),
         (RELATION, "return zeros")),
)


@dataclass(frozen=True)
class Ended:
    """How a run ends: its code, and what it writes as its output and with the errors."""
    code: int
    output: str
    errors: str = ""


@dataclass(frozen=True)
class Run:
    """A run: its name, what makes it, the code that it is to end with, and what it is to say."""
    name: str
    make: Callable[[], Ended]
    code: int
    said: tuple[str, ...] = ()


class Trial:
    """What the runs share: the folder of the texts, the files and the programs that are made for
    them, the folder for their temporary files, and the native tool. It keeps the names of the runs
    that are compared, and what is wrong."""

    def __init__(self, folder: Path, erat: str) -> None:
        self.own, self.runs, self.erat = folder / "own", folder / "runs", erat
        self.ran: list[str] = []
        self.wrong: list[str] = []
        self.own.mkdir()
        self.runs.mkdir()

    def file(self, name: str, held: str | bytes) -> Path:
        """A file that holds this."""
        file = self.own / name
        file.write_bytes(held.encode() if isinstance(held, str) else held)
        return file

    def script(self, folder: str, name: str, text: str) -> Path:
        """A program of the shell, in a folder of its own."""
        file = self.own / folder / name
        file.parent.mkdir()
        file.write_text(f"#!/bin/sh\n{text}")
        file.chmod(0o755)
        return file

    def run(self, command: tuple[str, ...], output: int = subprocess.PIPE,
            ended_by: signal.Signals | None = None, **given: str) -> Ended:
        """Run a command, up to the end of all that writes for it. Where a signal is to end it, it
        is sent when the witness has been written. A command that does not end by itself is ended,
        which is another end than any that is asked for."""
        with subprocess.Popen(
                command, cwd=ROOT, env={**os.environ, "TMPDIR": str(self.runs), **given},
                text=True, stdout=output, stderr=subprocess.PIPE) as running:
            if ended_by is not None:
                while running.poll() is None and not list(self.runs.glob("*/witness")):
                    time.sleep(0.01)
                running.send_signal(ended_by)
            try:
                said, errors = running.communicate(timeout=LONGEST)
            except subprocess.TimeoutExpired:
                running.terminate()
                said, errors = running.communicate()
        return Ended(running.returncode, said or "", errors)

    def path(self, name: str, file: Path, scheme: str, words: tuple[str, ...], code: int,
             *said: str) -> Run:
        """A run of `just path`."""
        return Run(name, partial(self.run, path(file, scheme, words)), code, said)

    def compare(self, name: str, ended: Ended, code: int, *said: str) -> list[str]:
        """Compare how a run ends with how it is to end, and give the digests that it shows."""
        self.ran.append(name)
        lacking = [words for words in said if words not in ended.output + ended.errors]
        if ended.code != code or lacking:
            self.wrong.append(f"{name}: the code {ended.code} and not {code}, and not said: "
                              f"{lacking}\n{ended.output}{ended.errors}")
        return digests(ended)

    def side_by_side(self, runs: list[Run]) -> dict[str, list[str]]:
        """Make and compare some runs, four at a time, and give the digests that each shows."""
        with ThreadPoolExecutor(max_workers=4) as pool:
            ended = list(pool.map(lambda one: one.make(), runs))
        return {one.name: self.compare(one.name, result, one.code, *one.said)
                for one, result in zip(runs, ended, strict=True)}


def path(file: Path, scheme: str, words: tuple[str, ...]) -> tuple[str, ...]:
    return "just", "path", str(file), scheme, *words


def instance(file: Path, scheme: str, naturals: str, folder: Path,
             *seconds: str) -> tuple[str, ...]:
    return "just", "instance", str(file), scheme, naturals, str(folder), *seconds


def digests(ended: Ended) -> list[str]:
    """The digests of an instance and of its prover, which the output of a run begins with."""
    first = ended.output.splitlines()[:2]
    shown = [line.split(" ")[0] for line in first if len(line.split(" 0x")[-1]) == 64]
    return first if shown == ["instance", "prover"] else []


def status() -> str:
    return subprocess.run(
        ("git", "status", "--porcelain"), cwd=ROOT, check=True, capture_output=True,
        text=True).stdout


# The run of the released scheme as it is.
FIRST = path(TEXT, "Entry", RELEASED)
# The same with no `just` before it.
DIRECT = (sys.executable, "scripts/run_path.py", *FIRST[1:])


def changed_texts(trial: Trial) -> Iterator[Run]:
    """The runs of `CASES`."""
    text = TEXT.read_text(encoding="latin-1")
    for number, case in enumerate(CASES):
        file = TEXT
        if case.changed is not None:
            passage, other = case.changed
            parts = (passage if isinstance(passage, re.Pattern) else re.compile(
                re.escape(passage))).split(text)
            if len(parts) != 2:
                trial.wrong.append(f"{case.name}: `{passage}` stands {len(parts) - 1} times")
            file = trial.file(f"{number}.quod", other.join(parts).encode("latin-1"))
        yield trial.path(case.name, file, "Entry", case.words, case.code, *case.said)


def other_tools(trial: Trial) -> Iterator[Run]:
    """The command on the released scheme with each other native tool, as `just path` ends."""
    def with_tool(tool: Path) -> Ended:
        ended = trial.run((sys.executable, "scripts/run_main.py", COMMAND, "path", str(tool),
                           *FIRST[2:]), ERAT=trial.erat)
        return Ended(RESULTS.get(ended.code, ended.code), ended.output, ended.errors)

    for number, (name, text, code, said) in enumerate(TOOLS):
        yield Run(name, partial(with_tool, trial.script(f"tool-{number}", "erat", text)), code,
                  (said,))


def claim_and_witness(trial: Trial) -> tuple[Path, Path]:
    """The files of the claim and of the witness of the released scheme."""
    return trial.file("claim", b"\x01"), trial.file("witness", bytes(4))


def words_and_files(trial: Trial) -> Iterator[Run]:
    """Claims in files at the opened entry, files that are not read, and words that are none."""
    claim, witness = claim_and_witness(trial)
    longer, pipe = trial.file("longer", bytes(5)), trial.own / "pipe"
    os.mkfifo(pipe)
    # These files take no room on the disk.
    largest, large = trial.own / "largest", trial.own / "large"
    for zeros, size in ((largest, LARGEST), (large, LARGEST + 1)):
        with zeros.open("wb") as file:
            file.truncate(size)
    none, true, zero = RELEASED
    for name, file, scheme, words, code, said in (
            ("a claim and a witness in files", TEXT, "Entry", (none, f"@{claim}", f"@{witness}"),
             0, (accepted(1, 4), "proved:")),
            ("a file with a byte more", TEXT, "Entry", (none, f"@{claim}", f"@{longer}"), 2,
             ("refused: the witness: these bytes are the canonical bytes of no value",)),
            ("a file that is not there", TEXT, "Entry",
             (none, f"@{claim}", f"@{trial.own / 'none'}"), 3, ("failed:",)),
            ("a pipe that nothing writes to", TEXT, "Entry", (none, f"@{pipe}", zero), 3,
             (f"failed: {pipe} is no regular file",)),
            ("a text with no end", Path("/dev/zero"), "Entry", RELEASED, 3,
             ("failed: /dev/zero is no regular file",)),
            ("a file with a byte more than is read", TEXT, "Entry", (none, f"@{large}", zero), 3,
             (f"failed: {large} has more than {LARGEST} bytes",)),
            # The claim is read before the scheme is looked for.
            ("a file of as many bytes as are read", TEXT, "Entries", (none, f"@{largest}", zero),
             2, ("refused: the text has no scheme Entries;",)),
            ("a scheme of a long name that the text does not have", TEXT, LONG, RELEASED, 2,
             (f"{LONG}; its schemes are Entry\n",)),
            ("a claim that Lean does not read in time", TEXT, "Entry", (none, true, zero, "0"), 3,
             ("failed: Lean does not read the claim and the witness, and ask the relation of "
              f"them, within 0 seconds {LATE}",)),
            ("a time that is no number", TEXT, "Entry", (none, true, zero, "soon"), 2,
             ("refused: the words are not those",))):
        yield trial.path(name, file, scheme, words, code, *said)


def claims_of_any_size(trial: Trial) -> Iterator[Run]:
    """The runs of the three schemes that stand here, `TABLES` among them."""
    claims = trial.file("claims.quod", CLAIMS)
    for number, (size, last, code, said) in enumerate(TABLES):
        table = trial.file(f"table-{number}", b"\x01" * (size - 1) + bytes([last]))
        yield trial.path(f"a table of {size} entries, the last one {last}", claims, "Table",
                         (str(size), f"@{table}", "()"), code, said)
    string, number, digit = (trial.file(name, held) for name, held in (
        ("string", STRING), ("number", b"\xff" * (DIGITS - 1) + b"\x01"),
        ("digit", b"\xff" * DIGITS + b"\x01")))
    yield trial.path("a string that is longer than the native tool takes by itself", claims,
                     "String", ("0", f"@{string}", "()"), 1, accepted(len(STRING), 0))
    yield trial.path("a natural of as many digits as are taken", claims, "Number",
                     ("-", f"@{number}", "()"), 1, accepted(DIGITS, 0))
    yield trial.path("a natural of a digit more", claims, "Number", ("-", f"@{digit}", "()"), 2,
                     f"refused: the claim: a natural in it has more than {DIGITS} digits to the "
                     "base 128, and this command takes none so long\n")


def two_logarithms(trial: Trial) -> Iterator[Run]:
    """The equality of two logarithms, and the same with a bound that reads the size of a field."""
    text = LOGARITHM.read_text(encoding="utf-8")
    start, end = (text.index(f"    goal {name}") for name in ("soundness", "complete"))
    counted = trial.file("counted.quod", text[:start] + COUNTED + text[end:])
    yield trial.path(
        "a bound that reads the size of a field", counted, "Line", logarithms(), 1,
        f"soundness: {NONE} this goal; {LOGARITHM_THEOREMS}sound_goal is about this instance with "
        f"another bound\ncompleteness: {LOGARITHM_THEOREMS}complete_goal",
        f"incomplete: {NONE} soundness")
    yield trial.path(
        "the equality of two logarithms", LOGARITHM, "Line", logarithms(), 0,
        f"{accepted(2048, 32)}soundness: {LOGARITHM_THEOREMS}sound_goal\n{LOGARITHM_BOUND}"
        f"completeness: {LOGARITHM_THEOREMS}complete_goal\n{NOTHING}proved:")
    yield trial.path("two logarithms that differ", LOGARITHM, "Line", logarithms(1), 2,
                     "refused: the relation SameLogarithm does not hold")


def with_any_claim(trial: Trial) -> Path:
    """The text of sum-check with relations that hold of every claim."""
    text = SUMS.read_text(encoding="utf-8")
    for stated, other in RELATIONS:
        text = text.replace(stated, other)
    return trial.file("any-claim.quod", text)


def sums(trial: Trial) -> Iterator[Run]:
    """The four schemes of the text of sum-check, and other texts of it."""
    text = SUMS.read_text(encoding="utf-8")
    for passage in (TREE, EQUATION, *(stated for stated, _ in RELATIONS)):
        if (count := text.count(passage)) != 1:
            trial.wrong.append(f"`{passage}` stands {count} times in the text of sum-check")
    no_tree = trial.file("no-tree.quod", text.split(TREE)[0])
    otherwise = trial.file("otherwise.quod", text.replace(EQUATION, OTHERWISE))
    any_claim = with_any_claim(trial)
    rejected = "failed: `erat prove` gives no proof that its verifier accepts"
    for name, file, scheme, words, code, said in (
            ("sum-check of a table", SUMS, "Table", added(185), 0,
             accepted(9 * 32, 0) + SUMS_PROVED),
            ("sum-check in a text with no tree", no_tree, "Table", added(185), 0,
             accepted(9 * 32, 0) + SUMS_PROVED),
            ("sum-check with a difference and an inverse", otherwise, "Table", added(185), 1,
             f"{accepted(9 * 32, 0)}{NO_GOAL}incomplete: {NONE} soundness, completeness"),
            ("a word that is no number among the naturals", SUMS, "Table",
             ("2,x", *added(185)[1:]), 2, "refused: the static naturals: these are no numbers"),
            ("more columns than any run has", SUMS, "Table", (f"{10 ** 29},2", *added(185)[1:]),
             2, "refused: the claim, the witness and the transcript of Table have more than"),
            ("another sum", SUMS, "Table", added(186), 2,
             "refused: the relation Adds does not hold"),
            ("another sum that the relation holds of", any_claim, "Table", added(186), 3,
             rejected),
            ("a tree of products", SUMS, "Tree", multiplied(360), 0,
             accepted(5 * 32, 0) + PRODUCTS_PROVED),
            ("another product", SUMS, "Tree", multiplied(361), 2,
             "refused: the relation Multiplies does not hold"),
            ("another product that the relation holds of", any_claim, "Tree", multiplied(361), 3,
             rejected),
            ("a circuit at a point", SUMS, "CircuitAt", computed_at(22), 0,
             accepted(10 * 32, 0) + VALUE_PROVED),
            ("another value at the point", SUMS, "CircuitAt", computed_at(23), 2,
             "refused: the relation ComputesAt does not hold"),
            ("another value at the point that the relation holds of", any_claim, "CircuitAt",
             computed_at(23), 3, rejected),
            ("a circuit", SUMS, "Circuit", computed(15), 0,
             accepted(10 * 32, 0) + OUTPUTS_PROVED),
            ("another output", SUMS, "Circuit", computed(16), 2,
             "refused: the relation Computes does not hold"),
            ("another output that the relation holds of", any_claim, "Circuit", computed(16), 3,
             rejected)):
        yield trial.path(name, file, scheme, words, code, said)


def instances_differ(released: list[str], shown: dict[str, list[str]]) -> Iterator[str]:
    """What is wrong between the digests of two runs that are at one instance or at two."""
    table = shown["sum-check of a table"]
    for name, other, is_same in (
            *((case.name, released, True) for case in CASES if case.released),
            ("a claim and a witness in files", released, True),
            ("a bound that reads the size of a field", shown["the equality of two logarithms"],
             True),
            ("sum-check in a text with no tree", table, True),
            ("sum-check with a difference and an inverse", table, False)):
        if not other or not shown[name] or (shown[name] == other) != is_same:
            yield f"{name}: {'another' if is_same else 'the same'} instance"


def folders_of_instances(trial: Trial, released: list[str], table: list[str]) -> None:
    """The folder of an instance is that of the instance which is run at the same naturals, and
    `erat` runs with it. These are the digests that two runs show."""
    claim, witness = claim_and_witness(trial)
    entries = trial.file("sums", b"".join(
        number.to_bytes(32, "little") for number in (3, 5, 4, 6, 7, 8, 9, 10, 185)))
    for name, file, words, given, said, ran_as in (
            ("sums", SUMS, ("Table", "2,2"), (entries, trial.file("nothing", "")), SUMS_PROVED,
             table),
            ("entry", TEXT, ("Entry", "-"), (claim, witness),
             f"soundness: {THEOREMS}sound_opening_goal\n{OPENED_BOUND}", released)):
        folder, proof = trial.own / f"instance-of-{name}", trial.own / f"proof-of-{name}"
        shown = trial.compare(
            f"an instance that is written, {name}", trial.run(instance(file, *words, folder)), 0,
            f"written: {folder}, which `erat` takes as `--release {folder}`\n{said}", "proved:")
        if not shown or shown != ran_as:
            trial.wrong.append(f"an instance that is written, {name}: another one than that which "
                               "is run")
            continue
        whole, prover = (line.split(" ")[1] for line in shown)
        asked = ("--release", str(folder), "--instance", whole, "--claim", str(given[0]),
                 "--proof", str(proof))
        trial.compare(f"`erat prove` on the folder of an instance, {name}", trial.run(
            (trial.erat, "prove", *asked, "--prover", prover, "--witness", str(given[1]))), 0)
        trial.compare(f"`erat verify` on the folder of an instance, {name}", trial.run(
            (trial.erat, "verify", *asked)), 0)

    def files_in(folder: Path) -> dict[str, bytes]:
        return {file.name: file.read_bytes() for file in folder.iterdir()}

    there = trial.own / "instance-of-entry"
    files = files_in(there)
    if sorted(files) != ["items.txt", "theorems.txt"] or files["theorems.txt"]:
        trial.wrong.append(f"an instance that is written: the files {sorted(files)}, or a theorem")
    trial.compare("a folder that is there", trial.run(instance(TEXT, "Entry", "-", there)), 2,
                  f"refused: {there} is there")
    if files != files_in(there):
        trial.wrong.append("a folder that is there: it is not as it was")
    # With a relation that holds of every claim the goals have no theorem, and the folder is that
    # of the same instance.
    unproved = trial.own / "instance-of-any-claim"
    shown = trial.compare(
        "an instance whose goals have no theorem",
        trial.run(instance(with_any_claim(trial), "Table", "2,2", unproved)), 1, NO_GOAL,
        "incomplete:")
    if shown != table or files_in(unproved) != files_in(trial.own / "instance-of-sums"):
        trial.wrong.append("an instance whose goals have no theorem: another folder")


def no_folders(trial: Trial) -> None:
    """Runs of `just instance` that write no folder."""
    # A slot of a byte, which gives no natural below 2 ^ 128.
    narrow = trial.file("narrow.quod", TEXT.read_text(encoding="utf-8").replace(
        "slot = 32", "slot = 1"))
    for name, file, words, seconds, said in (
            ("an instance with too many columns", SUMS, ("Table", f"{10 ** 29},2"), (),
             "refused: the transcript of Table has more than"),
            ("an instance that is none", narrow, ("Entry", "-"), (),
             "refused: Entry has no instance:"),
            ("an instance that Lean does not make in time", TEXT, ("Entry", "-"), ("0",),
             "failed: Lean does not make the instance within 0 seconds\n"),
            ("an instance with a time that is no number", TEXT, ("Entry", "-"), ("soon",),
             "refused: the words are not those")):
        folder = trial.own / name.replace(" ", "-")
        trial.compare(name, trial.run(instance(file, *words, folder, *seconds)),
                      3 if said.startswith("failed") else 2, said)
        if folder.exists():
            trial.wrong.append(f"{name}: its folder is there")
    nowhere = trial.own / "none" / "instance"
    trial.compare("a folder in one that is not there",
                  trial.run(instance(TEXT, "Entry", "-", nowhere)), 3,
                  f"failed: no such file or directory (error code: 2)\n  file: {nowhere}\n")


def before_others(file: Path) -> str:
    """The folders of programs, with that of this one before the others."""
    return f"{file.parent}{os.pathsep}{os.environ['PATH']}"


def failing_programs(trial: Trial) -> None:
    """Runs in which a program fails or is another one. Each ends with 3. The build that fails gives
    the code 1 itself, as an error of a program of Python does."""
    def naming(folder: str, tool: Path) -> str:
        """The folders of programs, with a `cargo` that builds nothing and names a tool."""
        named = {"reason": "compiler-artifact", "target": {"name": "erat"},
                 "executable": str(tool)}
        return before_others(trial.script(folder, "cargo", f"echo '{json.dumps(named)}'\n"))

    trial.compare("a build that fails", trial.run(
        FIRST, PATH=before_others(trial.script("fails", "lake", "exit 1\n"))), 3,
        "failed: the command in Lean ended with the code 1, which no result has\n")
    alone = trial.own / "alone"
    alone.mkdir()
    trial.compare("a program that is not found", trial.run(DIRECT, PATH=str(alone)), 3)
    with open("/dev/full", "w", encoding="utf-8") as full:
        trial.compare("an output that is not written", trial.run(FIRST, full.fileno()), 3)
    # The first of these tools rejects every proof. The second one runs no verifier, and that of the
    # scheme takes Lean longer than a day.
    _, rejecting, _, said = TOOLS[1]
    trial.compare("the tool that Cargo names", trial.run(
        DIRECT, PATH=naming("names", trial.script("rejects", "erat", rejecting)),
        ERAT=trial.erat), 3, said)
    blind = trial.script("blind", "erat", '[ "$1" = verify ] || : > "$9"\n')
    endless = path(trial.file("claims.quod", CLAIMS), "String", ("100000", '"ab"', "()", "1"))
    trial.compare("a verifier that Lean is not done with in time", trial.run(
        (*DIRECT[:2], *endless[1:]), PATH=naming("late", blind)), 3,
        "failed: `erat verify` gives accepted, and the instance in Lean gives no verdict "
        f"within 1 seconds {LATE}")


def signals(trial: Trial) -> None:
    """Runs that a signal ends. This `lake` builds nothing. In the place of the command it runs a
    program that writes the witness for some seconds, also where the folder is gone."""
    writes = trial.script("writes", "lake", """[ "$1" = build ] && exit 0
(for _ in $(seq 30); do mkdir -p "$TMPDIR"; echo > "$TMPDIR/witness"; sleep 0.1; done) &
wait
""")
    for number in SIGNALS:
        trial.compare(f"a run that is ended by {number.name}", trial.run(
            DIRECT, ended_by=number, PATH=before_others(writes)), -number)


def main() -> int:
    # A program that runs in the background can have a signal ignored, and then so has what it runs.
    for number in SIGNALS:
        if signal.getsignal(number) == signal.SIG_IGN:
            signal.signal(number, signal.SIG_DFL)
    erat = native_tool()
    if erat is None:
        return 1
    before = status()
    with TemporaryDirectory() as folder:
        trial = Trial(Path(folder), erat)
        # The first run builds what the others run.
        released = trial.compare(
            "the released scheme", trial.run(FIRST), 0,
            f"soundness: {THEOREMS}sound_opening_goal\n{OPENED_BOUND}"
            f"completeness: {THEOREMS}complete_opening_goal\n{NOTHING}proved:")
        shown = trial.side_by_side([
            *changed_texts(trial), *other_tools(trial), *words_and_files(trial),
            *claims_of_any_size(trial), *two_logarithms(trial), *sums(trial)])
        trial.wrong += instances_differ(released, shown)
        folders_of_instances(trial, released, shown["sum-check of a table"])
        no_folders(trial)
        failing_programs(trial)
        signals(trial)
        if left := sorted(path.name for path in trial.runs.iterdir()):
            trial.wrong.append(f"files are left in the folder for temporary files: {left}")
    if status() != before:
        trial.wrong.append("the work tree is not as it was")
    for line in trial.wrong:
        print(f"error: {line}")
    if not trial.wrong:
        print(f"path: {len(trial.ran)} runs end as they are to end")
    return 1 if trial.wrong else 0


if __name__ == "__main__":
    raise SystemExit(main())
