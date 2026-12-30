#!/usr/bin/env python3
"""Run `just path` and `just instance` on the texts of the schemes and on others, and compare how
each run ends.

    python3 scripts/check_path.py

Each of the four results is reached at the text of the repeated round. It is proved at the static
naturals of the released scheme and at another count of rounds, and is incomplete where a premise of
the theorem at every size does not hold, which is said. The equal ratio over the line is proved from
its own text. With a bound that reads the size of its field and the slot of its line
it is the same instance, and is incomplete: the published form of a goal reads the static naturals
alone. With a difference in one equation of its check and an inverse in the other it is run on a
claim and a witness that are written as elements of naturals, and is incomplete: no theorem is about
that instance.

The equality of two logarithms is proved from its text at a claim that has a witness, and is refused
at a claim of two logarithms that differ. The opened entry is proved from its own text too, whose
deployment has a commitment beside the line, and with another commitment it is another instance and
is incomplete. Three texts could be taken for the released one: that with a smaller bound, that with
another relation and that with no goal have the digests of its instance, and are incomplete. Three
native tools could be taken for `erat`: one takes every proof and spoils the one that it makes, one
rejects every proof, and one spoils its proof and then rejects it, as Lean does. The command fails
with each. It runs the tool that Cargo names. The file of the witness is gone when the native tool
verifies.

One text has four schemes: sum-check of a table, and what calls it, a tree of products and a circuit
of gates, by the value of its outputs at a point and by the outputs. Each is proved at a claim that
holds, and a claim of another result is refused. With relations that hold of every claim the native
tool makes a proof of no such claim. The first scheme is the same instance in a text that ends
before the second one, and is proved there too.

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

`just instance` writes the folder of the instance that `just path` runs at the same naturals, and
`erat` proves and verifies with it. It ends as `just path` does where a goal has no theorem, writes
nothing of a text that is refused or where Lean is not done in time, and leaves a folder that is
there as it is.

An error of a program is no result: the command fails where a build fails, where a program is not
found and where what it says is not written.

Texts other than the released ones, and these tools, are written to a folder for temporary files.
The folder that `just path` makes there is gone after each run, also after one that a signal ends,
and the work tree is as it was.
"""

from __future__ import annotations

from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from check_lean_hygiene import ROOT
from run_path import COMMAND, RESULTS, SIGNALS, native_tool

TEXT = ROOT / "schemes" / "QuodSchemes" / "RepeatedRound" / "repeated_round.quod"
RELEASED = ("2,255", "true", r'"\xc8\x01"')
OTHER = ("3,255", *RELEASED[1:])
THEOREMS = "QuodSchemes.RepeatedRound.Published."
NONE = "no theorem of the library publishes"
# What is said after the goals, where one of them has a theorem.
ABOUT = "The theorems are about the instance, and none is about one claim.\n"
# How many seconds a run is waited for.
LONGEST = 900
GOALS = ("    goal soundness <= (line::queries + count) * (17 / 16 * (1 / (top + 1)))\n"
         "    goal completeness <= 0\n")


def elements(*numbers: int, size: int = 32) -> str:
    """The expression of the type `bytes` for elements of a field, each of 32 bytes, or for numbers
    of another size. A string has a character of ASCII that is shown as itself, but for two."""
    written = b"".join(number.to_bytes(size, "little") for number in numbers)
    shown = set(range(0x20, 0x7f)) - set(b'"\\')
    return '"' + "".join(chr(byte) if byte in shown else f"\\x{byte:02x}" for byte in written) + '"'


def bound(value: Callable[[int], Fraction], *classes: str) -> str:
    """The line on the bound of a goal, whose value is a function of the queries of each class. A
    number is at most a power of two where its tenth power is at most the tenth power of this."""
    def said(queries: int) -> str:
        worth = value(queries)
        if worth == 0 or worth > 1:
            return "above 1" if worth else "0"
        tenths = 0
        while worth ** 10 * 2 ** (tenths + 1) <= 1:
            tenths += 1
        return f"at most 2^-{tenths // 10}.{tenths % 10}" if tenths else "at most 1"
    names = " = ".join(f"`{name}::queries`" for name in classes)
    return f"  bound: {said(2 ** 64)} at {names} = 2^64, {said(2 ** 80)} at 2^80\n"


def rounds_bound(count: int, top: int) -> str:
    """The line on the soundness of the repeated round. One coin is a byte, so its bound is above
    one at each number of queries that is said."""
    return bound(lambda queries: (queries + count) * Fraction(17, 16 * (top + 1)), "line")


# The line on the bound of a completeness.
NOTHING = "  bound: 0\n"

RATIO = ROOT / "schemes" / "QuodSchemes" / "EqualRatioLine" / "equal_ratio_line.quod"
RELATED = ("-", elements(3, 5, 7 * 3, 7 * 5), elements(7))
RATIO_THEOREMS = "QuodSchemes.EqualRatioLine.Published."
RATIO_BOUND = bound(lambda queries: (queries + 1) * (
    Fraction(2 ** 256 + 1, 2 ** 256) * Fraction(1, 2 ** 255 - 19)), "line")
LOGARITHM_THEOREMS = "QuodSchemes.EqualLogarithm.Published."
# Its bound with two numbers that no program reads.
COUNTED = """    share = 2 ^ (4 * line::slot)
    goal soundness <= (line::queries + 1) * ((share + 1) / share * (1 / size<field>))
"""
# The two equations of its check, others that say the same where `h` is not zero, and the words of
# the claim above as expressions.
EQUATIONS = "z * g == a + c * u, z * h == b + c * v"
OTHERS = "z * g - c * u == a, z == (b + c * v) * field::inv(h)"
WRITTEN = ("-", "(field::of(3), field::of(5), field::of(21), field::of(35))", "field::of(7)")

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

# Its deployment has a tree of hashes as a commitment beside the line.
OPENED = ROOT / "schemes" / "QuodSchemes" / "OpenedEntry" / "opened_entry.quod"
VECTOR = ("-", "true", "[0, 0, 0, 0]")
OPENED_THEOREMS = "QuodSchemes.OpenedEntry.Published."


def opened(queries: int) -> Fraction:
    """The bound of its soundness, where a player asks as many hashes of the tree as lines."""
    hashes = queries + 6
    return ((queries + 4) * Fraction((2 ** 128 + 1) ** 3, 2 ** (384 + 128))
            + hashes * (3 * hashes + 2 * queries + 2) * Fraction(1, 2 ** 256))


# Native tools that are not `erat`, each with the code that the command ends with and what it says.
# The claim of the released scheme is true, so any coin accepts it, and a proof with a byte more is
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
    changed: tuple[str, str] | None = None
    released: bool = False  # whether it shows the digests of the first run


CASES = (
    Case("another count of rounds", OTHER, 0,
         (f"soundness: {THEOREMS}sound_goal at count = 3, top = 255\n{rounds_bound(3, 255)}"
          f"completeness: {THEOREMS}complete_goal at count = 3, top = 255\n{NOTHING}proved:",)),
    Case("naturals at which a premise does not hold", ("8,7", "true", r'"\x03"'), 1,
         (f"soundness: {NONE} this goal; {THEOREMS}sound_goal asks that 17 * count < 16 * (top + 1)"
          ", which does not hold at count = 8, top = 7\n"
          f"completeness: {THEOREMS}complete_goal at count = 8, top = 7\n{NOTHING}incomplete:",
          f"incomplete: {NONE} soundness of this instance as the text states it\n\n{ABOUT}"
          "The bound of completeness is of the chance", "nothing is said of time")),
    Case("a smaller bound", RELEASED, 1,
         (f"soundness: {NONE} this goal; {THEOREMS}sound_bytes_goal is about this instance with "
          f"another bound; {THEOREMS}sound_goal is about this instance with another bound\n",
          f"completeness: {THEOREMS}complete_bytes_goal"),
         ("(17 / 16 * (1 / (top + 1)))", "(1 / (top + 1))"), True),
    Case("another relation", RELEASED, 1,
         (f"soundness: {NONE} this goal; {THEOREMS}sound_bytes_goal is about this instance with "
          f"another relation; {THEOREMS}sound_goal",
          f"completeness: {NONE} this goal; {THEOREMS}complete_bytes_goal"),
         ("relation Valid of Repeated: claim", "relation Valid of Repeated: true"), True),
    Case("no goal", RELEASED, 1, ("incomplete: the scheme states no goal",), (GOALS, ""), True),
    Case("one goal of the two", RELEASED, 0,
         (f"soundness: {THEOREMS}sound_bytes_goal\n{rounds_bound(2, 255)}proved: every goal that "
          "the text states",
          "Where the text states no goal of a property, soundness or completeness, it is not "
          f"claimed.\n{ABOUT}The bound of soundness is of the chance",
          "witness is related to.\nIn the theorems the hash"),
         ("    goal completeness <= 0\n", ""), True),
    Case("a claim that the relation does not hold of", ("2,255", "false", RELEASED[2]), 2,
         ("refused: the relation Valid does not hold",)),
    Case("a word that is no number among the naturals", ("2,x,255", *RELEASED[1:]), 2,
         ("refused: the static naturals: these are no numbers",)),
    Case("more rounds than any run goes through", (f"{10 ** 29},255", *RELEASED[1:]), 2,
         ("refused: the claim, the witness and the transcript of Rounds have more than",)),
    Case("a text that is not in UTF-8", RELEASED, 2, ("refused: the text is not in UTF-8",),
         ("relation Valid of Repeated: claim", "relation Valid of Repeated: \xff")),
    Case("a word too few", RELEASED[:2], 2, ("refused: the words are not those",)),
    # The relation of this text holds of every claim, and the verifier takes a proof of a false one
    # only where a coin is the value that the prover says.
    Case("a claim that the verifier rejects", ("2,255", "false", RELEASED[2]), 3,
         ("failed: `erat prove` gives no proof that its verifier accepts",),
         ("relation Valid of Repeated: claim", "relation Valid of Repeated: true")),
)


@dataclass(frozen=True)
class Ended:
    """How a run ends: its code, and what it writes as its output and with the errors."""
    code: int
    output: str
    errors: str = ""


def run(command: tuple[str, ...], temporary: Path, output: int = subprocess.PIPE,
        ended_by: signal.Signals | None = None, **given: str) -> Ended:
    """Run a command with a folder for temporary files, up to the end of all that writes for it.
    Where a signal is to end it, it is sent when the witness has been written. A command that does
    not end by itself is ended, which is another end than any that is asked for."""
    with subprocess.Popen(
            command, cwd=ROOT, env={**os.environ, "TMPDIR": str(temporary), **given}, text=True,
            stdout=output, stderr=subprocess.PIPE) as running:
        if ended_by is not None:
            while running.poll() is None and not list(temporary.glob("*/witness")):
                time.sleep(0.01)
            running.send_signal(ended_by)
        try:
            said, errors = running.communicate(timeout=LONGEST)
        except subprocess.TimeoutExpired:
            running.terminate()
            said, errors = running.communicate()
    return Ended(running.returncode, said or "", errors)


def path(file: Path, scheme: str, words: tuple[str, ...]) -> tuple[str, ...]:
    return "just", "path", str(file), scheme, *words


def instance(file: Path, naturals: str, folder: Path, *seconds: str) -> tuple[str, ...]:
    return "just", "instance", str(file), "Rounds", naturals, str(folder), *seconds


def digests(ended: Ended) -> list[str]:
    """The digests of an instance and of its prover, which the output of a run begins with."""
    first = ended.output.splitlines()[:2]
    shown = [line.split(" ")[0] for line in first if len(line.split(" 0x")[-1]) == 64]
    return first if shown == ["instance", "prover"] else []


def status() -> str:
    return subprocess.run(
        ("git", "status", "--porcelain"), cwd=ROOT, check=True, capture_output=True,
        text=True).stdout


def main() -> int:
    # A program that runs in the background can have a signal ignored, and then so has what it runs.
    for number in SIGNALS:
        if signal.getsignal(number) == signal.SIG_IGN:
            signal.signal(number, signal.SIG_DFL)
    erat = native_tool()
    if erat is None:
        return 1
    before = status()
    wrong: list[str] = []
    ran: list[str] = []

    def compare(name: str, ended: Ended, code: int, said: tuple[str, ...] = ()) -> None:
        ran.append(name)
        lacking = [words for words in said if words not in ended.output + ended.errors]
        if ended.code != code or lacking:
            wrong.append(f"{name}: the code {ended.code} and not {code}, and not said: {lacking}\n"
                         f"{ended.output}{ended.errors}")

    with TemporaryDirectory() as folder:
        own, runs = Path(folder, "texts"), Path(folder, "runs")
        own.mkdir()
        runs.mkdir()
        # The first run builds what the others run.
        released = path(TEXT, "Rounds", RELEASED)
        whole = run(released, runs)
        compare("the released scheme", whole, 0, (
            f"soundness: {THEOREMS}sound_bytes_goal",
            f"completeness: {THEOREMS}complete_bytes_goal", "proved:"))
        if not digests(whole):
            wrong.append(f"the output does not begin with the two digests:\n{whole.output}")

        def ended(numbered: tuple[int, Case]) -> Ended:
            number, case = numbered
            file = TEXT
            if case.changed is not None:
                parts = TEXT.read_text(encoding="latin-1").split(case.changed[0])
                if len(parts) != 2:
                    return Ended(-1, f"`{case.changed[0]}` stands {len(parts) - 1} times")
                file = own / f"{number}.quod"
                file.write_text(case.changed[1].join(parts), encoding="latin-1")
            return run(path(file, "Rounds", case.words), runs)

        def script(folder: str, name: str, text: str) -> Path:
            file = own / folder / name
            file.parent.mkdir()
            file.write_text(f"#!/bin/sh\n{text}")
            file.chmod(0o755)
            return file

        def with_tool(numbered: tuple[int, tuple[str, str, int, str]]) -> Ended:
            """The command on the released scheme with another native tool, as `just path` ends."""
            number, (_, text, _, _) = numbered
            ended = run((sys.executable, "scripts/run_main.py", COMMAND, "path",
                         str(script(f"tool-{number}", "erat", text)), *released[2:]),
                        runs, ERAT=erat)
            return Ended(RESULTS.get(ended.code, ended.code), ended.output, ended.errors)

        whole_ratio = RATIO.read_text(encoding="utf-8")
        start, end = (whole_ratio.index(f"    goal {name}") for name in ("soundness", "complete"))
        counted = own / "counted.quod"
        counted.write_text(whole_ratio[:start] + COUNTED + whole_ratio[end:], encoding="utf-8")
        otherwise = own / "otherwise.quod"
        if whole_ratio.count(EQUATIONS) != 1:
            wrong.append(f"`{EQUATIONS}` does not stand once in the text")
        otherwise.write_text(whole_ratio.replace(EQUATIONS, OTHERS), encoding="utf-8")
        claims = own / "claims.quod"
        claims.write_text(CLAIMS, encoding="utf-8")
        claim, witness, longer, string = (own / name for name in (
            "claim", "witness", "longer", "string"))
        number, digit = own / "number", own / "digit"
        for file, held in ((claim, b"\x01"), (witness, b"\xc8\x01"), (longer, b"\xc8\x01\x00"),
                           (string, STRING), (number, b"\xff" * (DIGITS - 1) + b"\x01"),
                           (digit, b"\xff" * DIGITS + b"\x01")):
            file.write_bytes(held)
        pipe, largest, large = own / "pipe", own / "largest", own / "large"
        os.mkfifo(pipe)
        # These files take no room on the disk.
        for zeros, size in ((largest, LARGEST), (large, LARGEST + 1)):
            with zeros.open("wb") as file:
                file.truncate(size)

        def with_table(numbered: tuple[int, tuple[int, int, int, str]]) -> Ended:
            number, (size, last, _, _) = numbered
            file = own / f"table-{number}"
            file.write_bytes(b"\x01" * (size - 1) + bytes([last]))
            return run(path(claims, "Table", (str(size), f"@{file}", "()")), runs)

        both = SUMS.read_text(encoding="utf-8")
        any_claim, no_tree = own / "any-claim.quod", own / "no-tree.quod"
        for words, count in ((TREE, both.count(TREE)),
                             *((stated, both.count(stated)) for stated, _ in RELATIONS)):
            if count != 1:
                wrong.append(f"`{words}` stands {count} times in the text of sum-check")
        no_tree.write_text(both.split(TREE)[0], encoding="utf-8")
        for stated, other in RELATIONS:
            both = both.replace(stated, other)
        any_claim.write_text(both, encoding="utf-8")
        rejected = "failed: `erat prove` gives no proof that its verifier accepts"

        flat = own / "flat.quod"
        flat.write_text(OPENED.read_text(encoding="utf-8").replace("= tree 1", "= flat 1"),
                        encoding="utf-8")

        with ThreadPoolExecutor(max_workers=4) as pool:
            ratio = pool.submit(run, path(RATIO, "Line", RELATED), runs)
            numbers = pool.submit(run, path(counted, "Line", RELATED), runs)
            equations = pool.submit(run, path(otherwise, "Line", WRITTEN), runs)
            entry = pool.submit(run, path(OPENED, "Entry", VECTOR), runs)
            flatly = pool.submit(run, path(flat, "Entry", VECTOR), runs)
            logarithm = pool.submit(run, path(LOGARITHM, "Line", logarithms()), runs)
            differ = pool.submit(run, path(LOGARITHM, "Line", logarithms(1)), runs)
            others = [(name, pool.submit(run, path(file, scheme, words), runs), code, said)
                      for name, file, scheme, words, code, said in (
                ("a claim and a witness in files", TEXT, "Rounds",
                 (RELEASED[0], f"@{claim}", f"@{witness}"), 0, (accepted(1, 2), "proved:")),
                ("a file with a byte more", TEXT, "Rounds",
                 (RELEASED[0], f"@{claim}", f"@{longer}"), 2,
                 ("refused: the witness: these bytes are the canonical bytes of no value",)),
                ("a file that is not there", TEXT, "Rounds",
                 (RELEASED[0], f"@{claim}", f"@{own / 'none'}"), 3, ("failed:",)),
                ("a pipe that nothing writes to", TEXT, "Rounds",
                 (RELEASED[0], f"@{pipe}", RELEASED[2]), 3,
                 (f"failed: {pipe} is no regular file",)),
                ("a text with no end", Path("/dev/zero"), "Rounds", RELEASED, 3,
                 ("failed: /dev/zero is no regular file",)),
                ("a file with a byte more than is read", TEXT, "Rounds",
                 (RELEASED[0], f"@{large}", RELEASED[2]), 3,
                 (f"failed: {large} has more than {LARGEST} bytes",)),
                # The claim is read before the scheme is looked for.
                ("a file of as many bytes as are read", TEXT, "Round",
                 (RELEASED[0], f"@{largest}", RELEASED[2]), 2,
                 ("refused: the text has no scheme Round;",)),
                ("a scheme of a long name that the text does not have", TEXT, LONG, RELEASED, 2,
                 (f"{LONG}; its schemes are Rounds\n",)),
                ("a string that is longer than the native tool takes by itself", claims, "String",
                 ("0", f"@{string}", "()"), 1, (accepted(len(STRING), 0),)),
                ("sum-check of a table", SUMS, "Table", added(185), 0,
                 (accepted(9 * 32, 0) + SUMS_PROVED,)),
                ("sum-check in a text with no tree", no_tree, "Table", added(185), 0,
                 (accepted(9 * 32, 0) + SUMS_PROVED,)),
                ("another sum", SUMS, "Table", added(186), 2,
                 ("refused: the relation Adds does not hold",)),
                ("another sum that the relation holds of", any_claim, "Table", added(186), 3,
                 (rejected,)),
                ("a tree of products", SUMS, "Tree", multiplied(360), 0,
                 (accepted(5 * 32, 0) + PRODUCTS_PROVED,)),
                ("another product", SUMS, "Tree", multiplied(361), 2,
                 ("refused: the relation Multiplies does not hold",)),
                ("another product that the relation holds of", any_claim, "Tree", multiplied(361),
                 3, (rejected,)),
                ("a circuit at a point", SUMS, "CircuitAt", computed_at(22), 0,
                 (accepted(10 * 32, 0) + VALUE_PROVED,)),
                ("another value at the point", SUMS, "CircuitAt", computed_at(23), 2,
                 ("refused: the relation ComputesAt does not hold",)),
                ("another value at the point that the relation holds of", any_claim, "CircuitAt",
                 computed_at(23), 3, (rejected,)),
                ("a circuit", SUMS, "Circuit", computed(15), 0,
                 (accepted(10 * 32, 0) + OUTPUTS_PROVED,)),
                ("another output", SUMS, "Circuit", computed(16), 2,
                 ("refused: the relation Computes does not hold",)),
                ("another output that the relation holds of", any_claim, "Circuit", computed(16),
                 3, (rejected,)),
                ("a natural of as many digits as are taken", claims, "Number",
                 ("-", f"@{number}", "()"), 1, (accepted(DIGITS, 0),)),
                ("a natural of a digit more", claims, "Number", ("-", f"@{digit}", "()"), 2,
                 (f"refused: the claim: a natural in it has more than {DIGITS} digits to the base "
                  "128, and this command takes none so long\n",)),
                ("a claim that Lean does not read in time", TEXT, "Rounds", (*RELEASED, "0"), 3,
                 ("failed: Lean does not read the claim and the witness, and ask the relation of "
                  f"them, within 0 seconds {LATE}",)),
                ("a time that is no number", TEXT, "Rounds", (*RELEASED, "soon"), 2,
                 ("refused: the words are not those",)))]
            tables = pool.map(with_table, enumerate(TABLES))
            tools = pool.map(with_tool, enumerate(TOOLS))
            results = dict(zip(CASES, pool.map(ended, enumerate(CASES)), strict=True))
            for case, result in results.items():
                compare(case.name, result, case.code, case.said)
                if case.released and digests(result) != digests(whole):
                    wrong.append(f"{case.name}: other digests than those of the released scheme")
            for (name, _, code, said), result in zip(TOOLS, tools, strict=True):
                compare(name, result, code, (said,))
            for name, result, code, said in others:
                compare(name, result.result(), code, said)
            made = {name: digests(result.result()) for name, result, _, _ in others}
            if made["a claim and a witness in files"] != digests(whole):
                wrong.append("a claim and a witness in files: another instance")
            if not made["sum-check of a table"] or (
                    made["sum-check of a table"] != made["sum-check in a text with no tree"]):
                wrong.append("sum-check in a text with no tree: another instance")
            for (size, last, code, said), result in zip(TABLES, tables, strict=True):
                compare(f"a table of {size} entries, the last one {last}", result, code, (said,))
            compare("the equal ratio over the line", ratio.result(), 0, (
                f"soundness: {RATIO_THEOREMS}sound_p25519_goal\n{RATIO_BOUND}completeness: "
                f"{RATIO_THEOREMS}complete_p25519_goal\n{NOTHING}proved:",))
            compare("a bound that reads the size of a field", numbers.result(), 1, (
                f"soundness: {NONE} this goal; {RATIO_THEOREMS}sound_p25519_goal is about this "
                f"instance with another bound\ncompleteness: {RATIO_THEOREMS}complete_p25519_goal",
                f"incomplete: {NONE} soundness"))
            if digests(numbers.result()) != digests(ratio.result()):
                wrong.append("a bound that reads the size of a field: another instance")
            compare("a check with a difference and an inverse", equations.result(), 1, (
                f"{accepted(128, 32)}soundness: {NONE} this goal\ncompleteness: {NONE} this goal\n",
                f"incomplete: {NONE} soundness, completeness"))
            compare("the equality of two logarithms", logarithm.result(), 0, (
                f"{accepted(2048, 32)}soundness: {LOGARITHM_THEOREMS}sound_goal\n{LOGARITHM_BOUND}"
                f"completeness: {LOGARITHM_THEOREMS}complete_goal\n{NOTHING}proved:",))
            compare("two logarithms that differ", differ.result(), 2,
                    ("refused: the relation SameLogarithm does not hold",))
            compare("a scheme with a commitment", entry.result(), 0, (
                f"soundness: {OPENED_THEOREMS}sound_opening_goal\n"
                f"{bound(opened, 'line', 'entries')}"
                f"completeness: {OPENED_THEOREMS}complete_opening_goal\n{NOTHING}proved:",))
            compare("another commitment", flatly.result(), 1, (
                f"soundness: {NONE} this goal\ncompleteness: {NONE} this goal\n",
                f"incomplete: {NONE} soundness, completeness"))

        # The folder of an instance is that of the instance which is run at the same naturals.
        folder_of = own / "instance"
        written = run(instance(TEXT, OTHER[0], folder_of), runs)
        compare("an instance that is written", written, 0, (
            f"written: {folder_of}, which `erat` takes as `--release {folder_of}`\n"
            f"soundness: {THEOREMS}sound_goal at count = 3, top = 255", "proved:"))
        shown = digests(written)
        if not shown or shown != next(
                digests(result) for case, result in results.items() if case.words == OTHER):
            wrong.append("an instance that is written: another one than that which is run")
        else:
            proof = own / "proof"
            whole_of, prover = (line.split(" ")[1] for line in shown)
            words = ("--release", str(folder_of), "--instance", whole_of, "--claim", str(claim),
                     "--proof", str(proof))
            compare("`erat prove` on the folder of an instance", run(
                (erat, "prove", *words, "--prover", prover, "--witness", str(witness)), runs), 0)
            compare("`erat verify` on the folder of an instance", run(
                (erat, "verify", *words), runs), 0)
        files = {file.name: file.read_bytes() for file in folder_of.iterdir()}
        if sorted(files) != ["items.txt", "theorems.txt"] or files["theorems.txt"]:
            wrong.append(f"an instance that is written: the files {sorted(files)}, or a theorem")
        compare("a folder that is there", run(instance(TEXT, RELEASED[0], folder_of), runs), 2,
                (f"refused: {folder_of} is there",))
        if files != {file.name: file.read_bytes() for file in folder_of.iterdir()}:
            wrong.append("a folder that is there: it is not as it was")
        for name, naturals, seconds, code, said in (
                ("an instance at which a premise does not hold", "8,7", (), 1,
                 (f"soundness: {NONE} this goal; {THEOREMS}sound_goal asks that", "incomplete:")),
                ("an instance with too many rounds", f"{10 ** 29},255", (), 2,
                 ("refused: the transcript of Rounds has more than",)),
                ("an instance that is none", "3,254", (), 2, ("refused: Rounds has no instance:",)),
                ("an instance that Lean does not make in time", "4,255", ("0",), 3,
                 ("failed: Lean does not make the instance within 0 seconds\n",)),
                ("an instance with a time that is no number", "5,255", ("soon",), 2,
                 ("refused: the words are not those",))):
            other = own / f"instance-{naturals}"
            compare(name, run(instance(TEXT, naturals, other, *seconds), runs), code, said)
            if (other / "items.txt").exists() != (code == 1) or other.exists() != (code == 1):
                wrong.append(f"{name}: its folder is there, or is not")
        nowhere = own / "none" / "instance"
        compare("a folder in one that is not there",
                run(instance(TEXT, OTHER[0], nowhere), runs), 3,
                (f"failed: no such file or directory (error code: 2)\n  file: {nowhere}\n",))

        # Each of these ends with 3. The build that fails gives the code 1 itself, as an error of a
        # program of Python does.
        def before_others(file: Path) -> str:
            return f"{file.parent}{os.pathsep}{os.environ['PATH']}"

        compare("a build that fails",
                run(released, runs, PATH=before_others(script("fails", "lake", "exit 1\n"))), 3,
                ("failed: the command in Lean ended with the code 1, which no result has\n",))
        alone = own / "alone"
        alone.mkdir()
        direct = (sys.executable, "scripts/run_path.py", *released[1:])
        compare("a program that is not found", run(direct, runs, PATH=str(alone)), 3)
        with open("/dev/full", "w", encoding="utf-8") as full:
            compare("an output that is not written", run(released, runs, full.fileno()), 3)

        def naming(folder: str, tool: Path) -> str:
            """The folders of programs, with a `cargo` that builds nothing and names a tool."""
            named = {"reason": "compiler-artifact", "target": {"name": "erat"},
                     "executable": str(tool)}
            return before_others(script(folder, "cargo", f"echo '{json.dumps(named)}'\n"))

        # The first of these tools rejects every proof. The second one runs no verifier, and that of
        # the scheme takes Lean longer than a day.
        compare("the tool that Cargo names",
                run(direct, runs, PATH=naming("names", own / "tool-1" / "erat"), ERAT=erat), 3,
                (TOOLS[1][3],))
        blind = script("blind", "erat", '[ "$1" = verify ] || : > "$9"\n')
        endless = path(claims, "String", ("100000", '"ab"', "()", "1"))
        compare("a verifier that Lean is not done with in time",
                run((*direct[:2], *endless[1:]), runs, PATH=naming("late", blind)), 3,
                ("failed: `erat verify` gives accepted, and the instance in Lean gives no verdict "
                 f"within 1 seconds {LATE}",))
        # This `lake` builds nothing. In the place of the command it runs a program that writes the
        # witness for some seconds, also where the folder is gone.
        writes = script("writes", "lake", """[ "$1" = build ] && exit 0
(for _ in $(seq 30); do mkdir -p "$TMPDIR"; echo > "$TMPDIR/witness"; sleep 0.1; done) &
wait
""")
        for number in SIGNALS:
            compare(f"a run that is ended by {number.name}",
                    run(direct, runs, ended_by=number, PATH=before_others(writes)), -number)

        if left := sorted(path.name for path in runs.iterdir()):
            wrong.append(f"files are left in the folder for temporary files: {left}")
    if status() != before:
        wrong.append("the work tree is not as it was")
    for line in wrong:
        print(f"error: {line}")
    if not wrong:
        print(f"path: {len(ran)} runs end as they are to end")
    return 1 if wrong else 0


if __name__ == "__main__":
    raise SystemExit(main())
