#!/usr/bin/env python3
"""Run the Python of `docs/proof-bytes.md` on the examples of each release, with no build.

The page says the bytes of a proof in words, and those of the line in Python too. This script takes
the Python out of the page and runs it. This Python may import `sha256` from `hashlib` and may take
the names of `PLAIN`, and no other (`foreign`), so the page leans on nothing of this project. This
finds what is taken by its name. It is no wall against Python that hides what it takes. Beside the
page the script reads the files of `releases/` and of the release of the native cases, `CASES`.

**At each release** Lean writes `examples.txt`: claims with proofs, what the hash of the line is
asked at in the run of the verifier, what it replies, which coins are read, and the verdict. The
release of the native cases has this at more instances. The index of the cases covers each of these
files (`check_native_cases.py`), so one with an example that is changed, added or left out is
refused there. Here the Python of the page is to say what the examples say:

* the purpose, the use, the coins and the naturals of an instance are what the page reads in its
  record, and the page refuses other bytes for a record, and a record in another form or with a
  commitment at its own digest. It reads no record of a deployment with commitments, so there the
  front of the record is compared. The coins are the most of a block;
* the tag, each question, its reply and its coins are those of the page, which gives no coin past
  the end of a reply. A question is asked at the line up to its block, and a proof that is accepted
  has one for each block;
* a proof that is not frames to its end is not accepted, and nothing is asked;
* the verifier that the page writes out gives each verdict at its instance, that of `WHOLE`.

Each instance that a theorem names has examples, each of another name, and one of them is accepted
and asks a question. More of the page is compared:

* the table of naturals;
* the two drawings, each of the example that the page names last before it: the proof of one
  (`PROOF`), and the first question of another (`QUESTION`). A row of the proof draws a whole chunk:
  the number of its bytes, the first of them, at least one where it has any, and `…` where some are
  left. The answers of openings are drawn, and these rest on the coins. So where the digest of the
  instance changes, the page has to draw other rows, and what is said then has them;
* each name of the form `NAME` that stands as code. It is that of an example of some release or,
  where a paragraph or an item links a scheme of the tests (`TESTED`), of this scheme in the native
  cases.

**Each run also tries what is to be refused.** It fails where one of these is taken, and where
nothing of a kind is tried:

* wrong readings of the page (`WRONG`), each a change of its Python, such as two fields exchanged or
  a length in one byte. Each is refused at the place that stands beside it;
* Python that takes something else (`FOREIGN`), also where nothing runs it;
* a change of one file by hand (`by_hand`): the examples at one instance left out; and on the page
  another row of naturals, another digit of the question, each byte of the proof with another digit,
  each row of the proof left out, with no byte, with its number alone and without its mark, each two
  rows exchanged, another example named before a drawing, the name of no example, and an example of
  a release, of one scheme of the tests or of another where only the others can stand. Each is given
  to the whole of the comparison (`differs`), so the script fails where a part of that is not done;
* one digit changed in the examples at each instance: at the front, in the middle and at the end of
  each line that a question rests on, and of a proof in its first message (`changed`).

**What is not checked.**

* The words of the page: no sentence, no other table and no number in them, also where the Python
  says the same.
* Whether Lean wrote the examples. A change by hand of a file and of the index of the cases is found
  where the Python of the page gives something else. It need not be found otherwise, such as an
  example that is left out, or a verdict where the page has no verifier for the scheme. `just cases`
  writes what Lean gives, and `just test-native` compares each verdict with that of the crate
  `erat`.
* How far a proof that is rejected is read: a question that is left out at its end is not missed.
* The order of the openings of a commitment. The questions show that every other message comes
  before them, and the proof that the page draws shows the answers in their order. The Python of the
  page checks no opening, so the verdicts of the examples that have them in another order are
  compared by `just test-native` alone.
* What no example shows: a coin of more values than its slot can give, at which the verifier
  rejects.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace
from itertools import combinations
from pathlib import Path
from symtable import SymbolTable, symtable
from types import SimpleNamespace
import ast
import hashlib
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PAGE = ROOT / "docs" / "proof-bytes.md"
RELEASES = ROOT / "releases"
CASES = ROOT / "erat" / "cases" / "release"

# What the Python of the page may import, what it may name of the language itself, and some Python
# that it may not have.
IMPORT = "from hashlib import sha256"
PLAIN = {"ValueError", "any", "append", "bytes", "digest", "enumerate", "from_bytes", "int", "join",
         "len", "range", "sum", "to_bytes", "zip"}
FOREIGN = ("import os", "import hashlib", "from hashlib import __builtins__ as sha256", "open",
           "def unused():\n    return open", "def other(open):\n    return open\n\n\nopen",
           "int.__base__", "(one for one in bytes()).gi_frame")

# The name of an example, which tells it on the page from other code, and a row of the table of
# naturals.
NAME = "[a-z]+(?:-[a-z0-9]+)+"
ROW = r"^\| ([0-9]+) \| `([0-9a-f ]+)` \|$"

# A link to the text of a scheme of the tests, by its folder, which the cases name it by.
TESTED = r"\]\(\.\./schemes/QuodSchemesTests/Support/([A-Za-z]+)/"

# The theorem at whose instance the page writes the verifier out, and the folders of the two
# examples that it draws: of the one the proof, and of the other the first question.
WHOLE = "QuodSchemes.SumCheck.Released.Table.sound_2_3"
PROOF = "release"
QUESTION = "opened-entry"

# Wrong readings: what is misread, the Python of the page, what stands in its place, and where it is
# refused: at an example, at a line of an instance, or at the table of naturals.
WRONG = (
    ("a natural with its highest digit first",
     "[digit + 128 for digit in digits[:-1]] + digits[-1:]",
     "[digit + 128 for digit in digits[:0:-1]] + digits[:1]", "sum-check/true-claim"),
    ("the lowest digit of a natural for the whole",
     "while value := value // 128:", "while value := 0:", "sum-check/true-claim"),
    ("a natural of three digits, written by another base",
     "digits.append(value % 128)", "digits.append(value % 127)", "naturals/100000"),
    ("a natural of three digits, read as one of two",
     "unit * 128", "128", "naturals/100000"),
    ("a frame with the number after the bytes",
     "return natural(len(data)) + data", "return data + natural(len(data))",
     "sum-check/true-claim"),
    ("a list without the number of its items",
     "return natural(len(items)) + ", "return ", "sum-check/true-claim"),
    ("a natural in a longer form",
     "if digit == 0 and unit > 1:", "if digit < 0:", "sum-check/length-in-long-form"),
    ("a length that is taken modulo 2^64",
     "return value + digit * unit", "return (value + digit * unit) % 2 ** 64",
     "sum-check/length-past-a-word"),
    ("bytes that end within a frame",
     "if count > len(self.rest):", "if count < 0:", "sum-check/length-too-large"),
    ("a record that is taken at any digest",
     "if sha256(item).digest() != instance:", "if not item:", "sum-check/record"),
    ("a record in any form",
     "reader.take(5) != bytes([0, 4, 0, 0, 2])", "not reader.take(5)", "sum-check/record"),
    ("a record with a commitment that is passed over",
     "if reader.natural():", "if reader.natural() < 0:", "sum-check/record"),
    ("a record with one digest for each unit",
     "reader.take(64)", "reader.take(32)", "sum-check/record"),
    ("a tag without the two bytes before the digest",
     "sha256(bytes([0, 6]) + instance)", "sha256(instance)", "sum-check/tag"),
    ("a tag without its frame",
     "given = frame(run_tag(instance))", "given = run_tag(instance)", "sum-check/true-claim"),
    ("the naturals before the tag",
     "frame(run_tag(instance)) + frame(numbers)", "frame(numbers) + frame(run_tag(instance))",
     "sum-check/true-claim"),
    ("the naturals without a frame for each",
     "frame(natural(value)) for value", "natural(value) for value", "sum-check/true-claim"),
    ("the naturals with one byte for each", "frame(natural(value)) for value",
     "frame(bytes([value % 256])) for value", "release/true-claim"),
    ("the naturals without a frame for all",
     "frame(numbers)", "numbers", "sum-check/true-claim"),
    ("a claim without its frame", "+ frame(claim)", "+ claim", "sum-check/true-claim"),
    ("the tag, the naturals and the claim without the frame of the three",
     "frame(given) + ", "given + ", "sum-check/true-claim"),
    ("a purpose without its frame",
     "return frame(purpose)", "return purpose", "sum-check/true-claim"),
    ("the chunks without their frames",
     "frame(chunk) for chunk", "chunk for chunk", "sum-check/true-claim"),
    ("the key of each use for `line`",
     "frame(key) + frame(unit)", 'frame(b"line") + frame(unit)', "release/true-claim"),
    ("the unit before the key of its use",
     "frame(key) + frame(unit)", "frame(unit) + frame(key)", "sum-check/true-claim"),
    ("the arguments without their number",
     "listed([natural(argument) for argument in arguments])", "natural(arguments[0])",
     "sum-check/true-claim"),
    ("the slot in one byte among the arguments",
     "listed([natural(argument) for argument in arguments])",
     "listed([bytes([argument]) for argument in arguments])", "release/true-claim"),
    ("an operation without the byte before its name",
     'natural(0) + frame(b"line.hash")', 'frame(b"line.hash")', "sum-check/true-claim"),
    ("an operation without its frame",
     "return (frame(operation)", "return (operation", "sum-check/true-claim"),
    ("a question without one of the two numbers that are 0",
     "natural(0) + natural(0) +", "natural(0) +", "sum-check/true-claim"),
    ("the number of the coins for that of the bytes",
     "natural(arguments[0] * coins)", "natural(coins)", "sum-check/true-claim"),
    ("the number of the bytes of a reply in one byte",
     "natural(arguments[0] * coins)", "bytes([arguments[0] * coins % 256])", "release/true-claim"),
    ("the line in a frame", "pieces(said)", "frame(said)", "sum-check/true-claim"),
    ("the line after the number of the bytes of the reply",
     "pieces(said) + natural(0) + natural(0) +\n            natural(arguments[0] * coins))",
     "natural(0) + natural(0) +\n            natural(arguments[0] * coins) + pieces(said))",
     "sum-check/true-claim"),
    ("a line without the last of its pieces",
     "range(full + 1)", "range(full)", "sum-check/true-claim"),
    ("a line without the last of its pieces where that has no bytes",
     "for at in range(full + 1)]", "for at in range(full + 1) if data[127 * at:]]",
     "release/true-claim"),
    ("a piece without the number of its bytes",
     "bytes([len(piece)]) + piece", "piece", "sum-check/true-claim"),
    ("pieces of 126 bytes", "len(data) // 127\n    cut = [data[127 * at:127 * at + 127]",
     "len(data) // 126\n    cut = [data[126 * at:126 * at + 126]", "sum-check/true-claim"),
    ("a counter with its lowest byte first", '"big"', '"little"', "sum-check/true-claim"),
    ("a counter that begins at 1",
     "asked + at.to_bytes", "asked + (at + 1).to_bytes", "sum-check/true-claim"),
    ("a counter of eight bytes", "at.to_bytes(4", "at.to_bytes(8", "sum-check/true-claim"),
    ("a counter before the question",
     'asked + at.to_bytes(4, "big")', 'at.to_bytes(4, "big") + asked',
     "sum-check/true-claim"),
    ("a reply without its last hash where one byte of that is left",
     "(count + 31) // 32", "(count + 30) // 32", "release/true-claim"),
    ("a slot with its highest byte first",
     '"little") % size', '"big") % size', "sum-check/true-claim"),
    ("a coin of at most 16^s values, also where their number divides 256^s",
     "if 256 ** slot % size and size > 16 ** slot:", "if size > 16 ** slot:",
     "release/true-claim"),
    ("the first 32 bytes for the whole slot",
     "slot * (place + 1)", "slot * place + 32", "sum-check/true-claim"),
    ("a slot with the byte after it",
     "slot * (place + 1)", "slot * (place + 1) + 1", "release/true-claim"),
    ("each coin from the first slot",
     "slot * place:slot * (place + 1)", ":slot", "opened-entry/zero-at-0"),
    ("each coin from the slot after its own", "slot * place:slot * (place + 1)",
     "slot * (place + 1):slot * (place + 2)", "opened-entry/zero-at-0"),
    ("a coin past the end of the reply",
     "if len(found) < slot:", "if len(found) < 0:", "sum-check/true-claim"),
    ("a coin drawn before the message",
     "claim, said[:heard])", "claim, said[:heard - 1])", "sum-check/true-claim"),
    ("an element with its highest byte first",
     '32], "little")', '32], "big")', "sum-check/true-claim"),
    ("a residue that is not below the modulus",
     "any(value >= PRIME for value in values)", "any([])", "sum-check/residue-too-large"),
    ("the modulus for a residue",
     "value >= PRIME", "value > PRIME", "sum-check/claim-modulus-for-zero"),
    ("a byte that is left after a value",
     "len(data) != 32 * count", "len(data) < 32 * count", "sum-check/value-byte-added"),
    ("a value without its last byte",
     "len(data) != 32 * count", "len(data) > 32 * count", "sum-check/claim-byte-cut"),
    ("a chunk that is left at the end",
     "said = chunks(proof)", "said = chunks(proof)[:n]", "sum-check/chunk-added"),
    ("any number of messages",
     "    if len(said) != n:\n        return False\n", "", "sum-check/message-too-few"),
    ("any number of messages that is at least that of the rounds",
     "len(said) != n", "len(said) < n", "sum-check/message-too-many"),
    ("the coefficients of a message in the opposite order",
     "enumerate(polynomial)", "enumerate(polynomial[::-1])", "sum-check/true-claim"),
    ("the rows of a table without the coin",
     "(low + r * (high - low))", "low", "sum-check/true-claim"),
    ("a round whose message is not compared with the claim",
     "if (polynomial[0] + sum(polynomial) - total) % PRIME != 0:", "if n < 0:",
     "sum-check/false-claim"),
    ("a last row that is not compared with the claim",
     "return product == total", "return True", "sum-check/zeros-changed-at-message-3"),
)


class Refused(Exception):
    """Why a file does not have the form that the page says."""


@dataclass(frozen=True)
class Example:
    """An example, with a question, its reply and the coins for each block that it comes to."""
    name: str
    claim: bytes
    proof: bytes
    asked: list[tuple[bytes, bytes, list[int]]]
    verdict: str


@dataclass(frozen=True)
class Instance:
    """The lines of an instance. A block is the number of the messages before it, and that of the
    values of each of its coins."""
    digest: bytes
    purpose: bytes
    use: tuple
    coins: int
    naturals: list[int]
    tag: bytes
    blocks: list[tuple[int, list[int]]]
    examples: list[Example]

    @property
    def slot(self) -> int:
        return self.use[3][0]


@dataclass(frozen=True)
class Release:
    name: str
    theorems: str
    items: str
    examples: str


# What the script compares: the text of the page, the releases, and the one of the native cases.
Files = tuple[str, list[Release], Release]

# A change of the page: what is changed, how what is said of it is to begin, and the page after it.
Change = tuple[str, str, str]


# ----------------------------------------------------------------------------------------- the page

def scopes(table: SymbolTable) -> Iterator[SymbolTable]:
    """Some Python and each function and class in it, at any depth."""
    yield table
    for inner in table.get_children():
        yield from scopes(inner)


def foreign(code: str) -> list[str]:
    """What some Python takes beside `IMPORT` and `PLAIN`: each other import, each name that it uses
    and gives no meaning, and each attribute that it reads and neither defines nor sets."""
    nodes = list(ast.walk(ast.parse(code)))
    imports = {ast.unparse(node) for node in nodes
               if isinstance(node, (ast.Import, ast.ImportFrom))}
    page = symtable(code, str(PAGE), "exec")
    own = {name.get_name() for name in page.get_symbols()
           if name.is_assigned() or name.is_imported()}
    names = {name.get_name() for scope in scopes(page) for name in scope.get_symbols()
             if name.is_global()}
    attributes = [node for node in nodes if isinstance(node, ast.Attribute)]
    given = {node.name for node in nodes if isinstance(node, ast.FunctionDef)} | {
        node.attr for node in attributes if isinstance(node.ctx, ast.Store)}
    read = {node.attr for node in attributes}
    return sorted(imports - {IMPORT} | names - own - PLAIN | read - given - PLAIN)


def rules(code: str) -> SimpleNamespace:
    """The functions that some Python defines, which takes `IMPORT` and `PLAIN` alone."""
    if taken := foreign(code):
        raise Refused(f"the page takes {', '.join(taken)}")
    names = {"__name__": "page"}
    exec(compile(code, str(PAGE), "exec"), names)
    return SimpleNamespace(**names)


def blocks(page: str, language: str) -> list[str]:
    """The blocks of the page that are written in a language."""
    found = re.findall(rf"^```{language}\n(.*?)^```$", page, re.M | re.S)
    if not found:
        raise Refused(f"the page has nothing in {language}")
    return found


def python(page: str) -> str:
    return "\n\n".join(blocks(page, "python"))


def naturals(page: str) -> list[tuple[int, bytes]]:
    """The rows of the table of naturals of the page."""
    found = re.findall(ROW, page, re.M)
    if not found:
        raise Refused("the page has no table of naturals")
    return [(int(value), bytes.fromhex(written)) for value, written in found]


def names_on(text: str) -> list[str]:
    """The names of examples that stand as code in a part of the page."""
    return re.findall(f"`({NAME})`", text)


def last(names: list[str]) -> str:
    """The last of some names, or nothing where there is none."""
    return names[-1] if names else ""


def drawn(text: str, drawing: str) -> str:
    """The example that the page names last before a drawing."""
    return last(names_on(text[:text.index(drawing)]))


def front(line: str) -> str:
    """The bytes that a line of a drawing begins with, and `…` for others. What is said of them
    comes after two spaces or more."""
    return re.split(" {2,}", line.strip())[0]


def rows(drawing: str) -> list[list[str]]:
    """The bytes and marks of each line of a drawing."""
    return [front(line).split(" ") for line in drawing.splitlines()]


# ---------------------------------------------------------------------------------------- the files

def data(text: str) -> bytes:
    """Bytes in lower-case hexadecimal, or `-` for none."""
    if not re.fullmatch("-|([0-9a-f]{2})+", text):
        raise Refused(f"{text[:20]} is not bytes")
    return b"" if text == "-" else bytes.fromhex(text)


def digest(text: str) -> bytes:
    if not re.fullmatch("0x[0-9a-f]{64}", text):
        raise Refused(f"{text[:20]} is no digest")
    return bytes.fromhex(text[2:])


def number(text: str) -> int:
    if not re.fullmatch("0|[1-9][0-9]*", text):
        raise Refused(f"{text[:20]} is no natural")
    return int(text)


def numbers(text: str) -> list[int]:
    return [] if text == "-" else [number(word) for word in text.split(",")]


def used(text: str) -> tuple:
    """A use with one argument and one function, as the page's `read_use` gives it."""
    if len(words := text.split(" ")) != 5:
        raise Refused(f"{text} is no use of a line")
    key, unit, version, slot, function = words
    return key.encode(), unit.encode(), number(version), [number(slot)], [(0, function.encode())]


class Lines:
    """The lines of a file of examples, each a word and what it says, taken from the front."""

    def __init__(self, text: str) -> None:
        self.lines, self.place = [line.partition(" ") for line in text.splitlines()], 0
        if text != "".join(f"{word} {rest}\n" for word, _, rest in self.lines):
            raise Refused("a line is not a word and what it says")

    def next_is(self, word: str) -> bool:
        return self.place < len(self.lines) and self.lines[self.place][0] == word

    def take(self, word: str) -> str:
        if not self.next_is(word):
            raise Refused(f"no {word} on line {self.place + 1}")
        self.place += 1
        return self.lines[self.place - 1][2]

    def end(self) -> None:
        if self.place < len(self.lines):
            raise Refused(f"a line that is none of an instance or an example: {self.place + 1}")


def read_example(lines: Lines) -> Example:
    name, claim, proof = lines.take("example"), data(lines.take("claim")), data(lines.take("proof"))
    if not re.fullmatch(NAME, name):
        raise Refused(f"{name} is no name of an example")
    asked = []
    while lines.next_is("asked"):
        asked.append((data(lines.take("asked")), data(lines.take("reply")),
                      numbers(lines.take("drawn"))))
    if (verdict := lines.take("verdict")) not in ("accepted", "rejected", "none"):
        raise Refused(f"{verdict} is no verdict")
    return Example(name, claim, proof, asked, verdict)


def read_examples(text: str) -> list[Instance]:
    """The instances of a file of examples, which has no line but those that the page says."""
    lines, instances = Lines(text), []
    while lines.next_is("instance"):
        instance = Instance(
            digest(lines.take("instance")), data(lines.take("purpose")), used(lines.take("use")),
            number(lines.take("coins")), numbers(lines.take("naturals")), digest(lines.take("tag")),
            [], [])
        while lines.next_is("block"):
            heard, _, sizes = lines.take("block").partition(" ")
            instance.blocks.append((number(heard), numbers(sizes)))
        while lines.next_is("example"):
            instance.examples.append(read_example(lines))
        instances.append(instance)
    lines.end()
    return instances


def parts(examples: str) -> list[str]:
    """The lines of each instance of a file of examples."""
    return re.split("^(?=instance )", examples, flags=re.M)[1:]


def release_in(folder: Path) -> Release:
    return Release(folder.name, *((folder / name).read_bytes().decode("ascii")
                                  for name in ("theorems.txt", "items.txt", "examples.txt")))


# ----------------------------------------------------------------------------------- the comparison

def refuses(read, *arguments: object) -> bool:
    """Whether a function of the page refuses what it is given."""
    try:
        read(*arguments)
    except ValueError:
        return True
    return False


def record_differs(page: SimpleNamespace, instance: Instance, item: bytes) -> str:
    """What is wrong between the record of an instance and the lines that its examples begin with.
    The page is to read the record where no commitment stands after its front."""
    key, unit, version, arguments, functions = instance.use
    front = (bytes([0, 4, 0, 0, 2]) + page.frame(instance.purpose) + page.frame(key) +
             page.frame(unit) + page.natural(version) +
             page.listed([page.natural(argument) for argument in arguments]) +
             page.listed([page.natural(kind) + page.frame(name) for kind, name in functions]))
    if not item.startswith(front):
        return "the record begins in another way"
    read = item[len(front):len(front) + 1] == bytes(1)
    if instance.coins != max((len(sizes) for _, sizes in instance.blocks), default=0):
        return "the coins are not the most of a block"
    if not refuses(page.read_record, instance.digest, item + bytes(1)):
        return "the page takes other bytes for the record"
    # Each of the five bytes at the front changed, and one commitment where there is none.
    for at in (*range(5), len(front)) if read else ():
        other = item[:at] + bytes([item[at] ^ 1]) + item[at + 1:]
        if not refuses(page.read_record, hashlib.sha256(other).digest(), other):
            return "the page takes a record in another form or with a commitment"
    try:
        found = page.read_record(instance.digest, item)
    except ValueError as error:
        return f"the page does not read the record: {error}" if read else ""
    if not read:
        return "the page reads the record of a deployment with a commitment"
    said = (instance.purpose, instance.use, instance.coins, instance.naturals)
    return "" if found == said else "the record says something else"


def questions_differ(page: SimpleNamespace, instance: Instance, example: Example) -> str:
    """What is wrong between the questions of an example, with their replies and coins, and those of
    the page."""
    accepted = example.verdict == "accepted"
    try:
        heard = page.chunks(example.proof)
    except ValueError:
        return "it is not frames" if example.asked or accepted else ""
    if len(example.asked) > len(instance.blocks):
        return "it has a question more than the instance has blocks"
    if accepted and len(example.asked) < len(instance.blocks):
        return "it is accepted, and a block has no question"
    for (before, sizes), (asked, reply, drawn) in zip(instance.blocks, example.asked):
        if before > len(heard):
            return "a question is asked before its message"
        if asked != page.question(instance.use, instance.coins, page.line(
                instance.digest, instance.purpose, instance.naturals, example.claim,
                heard[:before])):
            return "a question is another one"
        if reply != page.reply(asked, instance.slot * instance.coins):
            return "a reply is another one"
        if not refuses(page.coin, reply, instance.slot, instance.coins, 1):
            return "a coin is given past the end of the reply"
        try:
            coins = [page.coin(reply, instance.slot, place, size)
                     for place, size in enumerate(sizes)]
        except (ValueError, ZeroDivisionError):
            return "a coin has no number of values that a slot gives"
        if drawn != coins:
            return "a coin is another one"
    return ""


def verdict(page: SimpleNamespace, instance: Instance, item: bytes, example: Example) -> str:
    """What the verifier that the page writes out says of an example."""
    try:
        accepted = page.accepts(instance.digest, item, example.claim, example.proof)
    except ValueError:
        return "none"
    return "accepted" if accepted else "rejected"


def written_out(release: Release) -> bytes:
    """The digest of the instance whose verifier the page writes out, or nothing where the release
    has not the theorem of `WHOLE`."""
    return next((digest(line.split(" ")[2]) for line in release.theorems.splitlines()
                 if line.split(" ")[1] == WHOLE), b"")


def differences(page: SimpleNamespace, release: Release) -> Iterator[tuple[str, str]]:
    """What differs between the page and a release, each after the place where it does."""
    items = {hashlib.sha256(item).digest(): item
             for item in map(bytes.fromhex, release.items.splitlines())}
    instances = read_examples(release.examples)
    named = [digest(line.split(" ")[2]) for line in release.theorems.splitlines()]
    if sorted(instance.digest for instance in instances) != sorted(set(named)):
        yield "instances", "the examples are not at the instances that the theorems name"
    for instance in instances:
        item = items.get(instance.digest, b"")
        if what := record_differs(page, instance, item):
            yield "record", what
        if page.run_tag(instance.digest) != instance.tag:
            yield "tag", "the tag is another one"
        if not any(one.asked and one.verdict == "accepted" for one in instance.examples):
            yield "examples", "no proof is accepted after a question"
        if len({one.name for one in instance.examples}) < len(instance.examples):
            yield "examples", "two have one name"
        for one in instance.examples:
            if what := questions_differ(page, instance, one):
                yield one.name, f"{what}, at 0x{instance.digest.hex()}"
            elif (instance.digest == written_out(release) and
                  one.verdict != verdict(page, instance, item, one)):
                yield one.name, "the verdict is another one"


def naturals_differ(page: SimpleNamespace, table: list[tuple[int, bytes]]) -> dict[str, str]:
    """What is wrong between the table of naturals of the page and its Python."""
    findings = {}
    for value, written in table:
        reader = page.Reader(written)
        if page.natural(value) != written:
            findings[f"naturals/{value}"] = "the page writes other bytes"
        elif refuses(reader.natural) or reader.rest or page.Reader(written).natural() != value:
            findings[f"naturals/{value}"] = "the page reads another natural"
    return findings


def compare(page: SimpleNamespace, release: Release) -> dict[str, str]:
    return {f"{release.name}/{place}": what for place, what in differences(page, release)}


def names_in(release: Release) -> list[str]:
    """The names of the examples of a release, in their order."""
    return re.findall("^example (.*)$", release.examples, re.M)


def misnamed(text: str, given: list[Release], cases: Release) -> Iterator[str]:
    """Each name on the page that is not that of an example: of a release or, where a paragraph or
    an item links a scheme of the tests, of this scheme in the native cases."""
    released = {name for release in given for name in names_in(release)}
    for part in re.split(r"\n(?=\n|- )", text):
        there, where = released, "in a release"
        if schemes := re.findall(TESTED, part):
            there = {name for one in each(cases) for name in names_in(one)
                     if any(f" Cases.{scheme}." in one.theorems for scheme in schemes)}
            where = f"among those of {' and '.join(schemes)}"
        for name in dict.fromkeys(names_on(part)):
            if name not in there:
                yield f"the page names an example that is not {where}: {name}"


def rows_differ(page: SimpleNamespace, lines: list[list[str]], proof: bytes) -> Iterator[str]:
    """What is wrong with the rows that draw a proof, one for each chunk. A row has the number of
    the bytes of its chunk, the first of them, one or more, and `…` where some are left."""
    chunks = page.chunks(proof)
    if len(lines) != len(chunks):
        yield f"the page draws {len(lines)} chunks, and the proof has {len(chunks)}"
    for row, chunk in zip(lines, chunks):
        number = page.natural(len(chunk))
        first = chunk[:max(1, sum(word != "…" for word in row) - len(number))]
        right = [*(number + first).hex(" ").split(" "), *(["…"] if len(first) < len(chunk) else [])]
        if row != right:
            yield f"the page draws `{' '.join(row)}`, and this chunk is `{' '.join(right)}`"


def misdrawn(page: SimpleNamespace, text: str, given: list[Release]) -> Iterator[str]:
    """What is wrong with the two drawings of the page."""
    if len(drawings := blocks(text, "text")) != 2:
        raise Refused("the page draws something else than one proof and one question")
    for folder, drawing in zip((PROOF, QUESTION), drawings):
        name, lines = drawn(text, drawing), rows(drawing)
        found = [(one, instance.tag) for release in given if release.name == folder
                 for instance in read_examples(release.examples)
                 for one in instance.examples if one.name == name and one.asked]
        if len(found) != 1:
            yield f"{folder}/{name}: the page draws it, and {len(found)} such examples ask"
            continue
        (one, tag), = found
        if folder == PROOF:
            yield from (f"{PROOF}/{name}: {what}" for what in rows_differ(page, lines, one.proof))
        elif one.asked[0][0] != b"".join(
                tag if word == "…" else data(word) for row in lines for word in row):
            yield f"{QUESTION}/{name}: the page draws another question than the first one"


def differs(text: str, given: list[Release], cases: Release) -> list[str]:
    """All that is wrong between the page and the releases, that of the native cases among them."""
    page = rules(python(text))
    found = [naturals_differ(page, naturals(text)),
             *(compare(page, one) for one in (*given, cases))]
    return [*misnamed(text, given, cases), *misdrawn(page, text, [*given, cases]),
            *(f"{place}: {what}" for places in found for place, what in places.items())]


# --------------------------------------------------------------------------- what is to be refused

# Each of the four functions that try something gives a string for each try: what is wrong, and an
# empty one where the thing is refused as it is to be.

def misreadings(text: str, given: list[Release]) -> Iterator[str]:
    """Tries each wrong reading of the page where it is to be refused."""
    code, named = python(text), {release.name: release for release in given}
    for what, written, wrong, place in WRONG:
        if code.count(written) != 1:
            yield f"{what}: the page has {code.count(written)} times `{written}`"
            continue
        page, (name, _, at) = rules(code.replace(written, wrong)), place.partition("/")
        found = (any(at == there for there, _ in differences(page, named[name])) if name in named
                 else place in naturals_differ(page, naturals(text)))
        yield "" if found else f"{what}: not refused at {place}"


def takings() -> Iterator[str]:
    """Tries Python that the page may not have."""
    for other in FOREIGN:
        try:
            rules(other)
        except Refused:
            yield ""
        else:
            yield f"the page may say `{other}`"


def turned(line: str, at: int) -> str:
    """A line with another digit at a place."""
    return line[:at] + ("2" if line[at] == "1" else "1") + line[at + 1:]


def by_hand(text: str, given: list[Release], cases: Release) -> Iterator[tuple[str, str, Files]]:
    """Changes of one file by hand: what is changed, how what is said of it is to begin, and the
    files after it."""
    for place, release in enumerate(everything := [*given, cases]):
        for part in parts(release.examples):
            files = [*everything]
            files[place] = replace(release, examples=release.examples.replace(part, ""))
            yield (f"an instance left out at {release.name}", f"{release.name}/instances: ",
                   (text, files[:-1], files[-1]))
    for what, said, other in (*named_by_hand(text, given, cases), *drawn_by_hand(text)):
        yield f"{what} on the page", said, (other, given, cases)


def named_by_hand(text: str, given: list[Release], cases: Release) -> Iterator[Change]:
    """Changes of the table of naturals and of the names on the page."""
    yield ("another row of naturals", "naturals/",
           re.sub(ROW, r"| \g<1>1 | `\2` |", text, count=1, flags=re.M))
    # The last name of a release's example, the last one of a scheme of the tests, which stands in
    # the item on this scheme alone, and one that another scheme of the tests has.
    released = {name for release in given for name in names_in(release)}
    ours = last([name for name in names_on(text) if name in released])
    tested = last([name for name in names_on(text) if name not in released])
    others = last([name for one in each(cases) if tested not in names_in(one)
                   for name in names_in(one) if name not in released])
    for what, where, name, other in (
            ("the name of no example", "among those of ", tested, "no-example"),
            ("a release's example for one of the tests", "among those of ", tested, ours),
            ("an example of another scheme of the tests", "among those of ", tested, others),
            ("an example of the tests for a release's", "in a release: ", ours, tested)):
        yield (what, f"the page names an example that is not {where}",
               text.replace(f"`{name}`", f"`{other}`"))
    for folder, drawing in zip((PROOF, QUESTION), blocks(text, "text")):
        name, (file,) = drawn(text, drawing), [one for one in (*given, cases) if one.name == folder]
        there, at = names_in(file), text.rindex(f"`{name}`", 0, text.index(drawing)) + 1
        other = there[(there.index(name) + 1) % len(there)]
        yield ("the next example named before a drawing", f"{folder}/{other}: the page draws ",
               text[:at] + other + text[at + len(name):])


def drawn_by_hand(text: str) -> Iterator[Change]:
    """Changes of the two drawings of the page."""
    proof, question = blocks(text, "text")
    yield ("another digit of the question", f"{QUESTION}/{drawn(text, question)}: the page draws ",
           text.replace(question, turned(question, 0)))
    lines = proof.splitlines(keepends=True)
    changes = [(f"rows {one + 1} and {other + 1} of the proof exchanged",
                [*lines[:one], lines[other], *lines[one + 1:other], lines[one], *lines[other + 1:]])
               for one, other in combinations(range(len(lines)), 2)]
    for at, line in enumerate(lines):
        # The bytes of the row, its mark, which one with all bytes of its chunk does not have, and
        # the number at its front, which ends with the first byte below 128.
        shown = front(line).removesuffix(" …")
        mark = front(line)[len(shown):]
        number = re.match("([89a-f][0-9a-f] )*[0-9a-f]{2}", shown)[0]
        others = [("left out", ""), *(
            (what, line.replace(front(line), other, 1)) for what, other in (
                ("with no byte", mark.strip()), ("with its number alone", number + mark),
                ("without its mark", shown),
                *(("with another digit", turned(shown, digit) + mark)
                  for digit in range(0, len(shown), 3))))]
        changes += [(f"row {at + 1} of the proof {what}", [*lines[:at], other, *lines[at + 1:]])
                    for what, other in others if other != line]
    for what, other in changes:
        yield (what, f"{PROOF}/{drawn(text, proof)}: the page draws ",
               text.replace(proof, "".join(other)))


def missed(text: str, given: list[Release], cases: Release) -> Iterator[str]:
    """Tries each change of a file by hand."""
    for what, said, files in by_hand(text, given, cases):
        yield "" if any(one.startswith(said) for one in differs(*files)) else (
            f"{what}: nothing is said that begins with `{said}`")


def each(release: Release) -> Iterator[Release]:
    """A release at each of its instances alone, with its theorems and its record."""
    items = {f"0x{hashlib.sha256(bytes.fromhex(item)).hexdigest()}": item
             for item in release.items.splitlines()}
    for part in parts(release.examples):
        named = part.split()[1]
        theorems = [line for line in release.theorems.splitlines(keepends=True)
                    if line.split()[2] == named]
        yield replace(
            release, theorems="".join(theorems), items=items.get(named, ""), examples=part)


def changed(alone: Release) -> Iterator[tuple[str, str, Release]]:
    """A release at one instance with one digit of its examples changed, after the line and the
    name of its example. The digit is at the front, in the middle or at the end of a line that
    a question rests on. These are the lines of the instance, where every example stays and no name
    is given; and of an example with a question, which stays alone, the claim, each question with
    its reply and its coins, and the first chunk of the proof where the last question is asked
    after a message. A line that says `-` has no digit."""
    head, *examples = re.split("^(?=example )", alone.examples, flags=re.M)
    before_blocks = [int(heard) for heard in re.findall("^block ([0-9]+)", head, flags=re.M)]
    for name, before, lines, after in (
            ("", "", head.splitlines(), "".join(examples)),
            *((one.split()[1], head, one.splitlines(), "") for one in examples
              if "\nasked " in one)):
        asked = sum(line.startswith("asked ") for line in lines)
        for place, line in enumerate(lines):
            word, _, rest = line.partition(" ")
            if word in ("example", "verdict") or rest == "-":
                continue
            if word == "proof" and not before_blocks[asked - 1]:
                continue
            end = 2 + 2 * int(rest[:2], 16) if word == "proof" else len(rest)
            for at in sorted({0, end // 2, end - 1}):
                other = [*lines[:place], f"{word} {turned(rest, at)}", *lines[place + 1:], after]
                yield line, name, replace(alone, examples=before + "\n".join(other))


def untold(text: str, given: list[Release]) -> Iterator[str]:
    """Tries each change of a digit. One in an example is to be refused there. There is to be one in
    the lines of each instance, and in each example with a question."""
    page = rules(python(text))
    untried = {(instance.digest, name) for release in given
               for instance in read_examples(release.examples)
               for name in ("", *(one.name for one in instance.examples if one.asked))}
    for line, name, other in (
            change for release in given for alone in each(release) for change in changed(alone)):
        untried.discard((digest(other.theorems.split()[2]), name))
        place = f"{other.name}/{name or 'instances'}"
        try:
            found = compare(page, other)
        except Refused:
            found = {place: "it has another form"}
        yield "" if place in found or found and not name else (
            f"{place}: `{line[:60]}` is taken with a digit changed")
    for instance, name in sorted(untried):
        yield f"{name or 'instances'}: no digit is changed at 0x{instance.hex()}"


def main() -> int:
    findings, tried = [], {}
    try:
        text, cases = PAGE.read_text(encoding="utf-8"), release_in(CASES)
        given = [release_in(folder) for folder in sorted(RELEASES.iterdir())]
        findings = differs(text, given, cases)
        if not findings:
            tried = {what: list(found) for what, found in (
                ("wrong readings of the page", misreadings(text, [*given, cases])),
                ("pieces of Python that take something else", takings()),
                ("changes of a file by hand", missed(text, given, cases)),
                ("changes of a digit of an example", untold(text, [*given, cases])))}
            findings = [finding for what, found in tried.items()
                        for finding in found or [f"no {what} are tried"] if finding]
    except (NameError, OSError, Refused) as error:
        findings.append(str(error))
    if findings:
        print("\n".join(findings), file=sys.stderr)
        return 1
    for folder, release in (*((RELEASES / one.name, one) for one in given), (CASES, cases)):
        every = [one for instance in read_examples(release.examples) for one in instance.examples]
        print(f"{(folder / 'examples.txt').relative_to(ROOT)}: {len(every)} examples, "
              f"{sum(len(one.asked) for one in every)} questions with their coins"
              f"{', and each verdict at one instance' if written_out(release) else ''}")
    print("docs/proof-bytes.md: its Python says what the examples say. Refused: "
          + ", ".join(f"{len(found)} {what}" for what, found in tried.items()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
