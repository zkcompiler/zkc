#!/usr/bin/env python3
"""Compute the digests of the schemes' programs and of what is released again, outside Lean and
with no build.

**The tests of a scheme** pin the digests of its generated verifier and prover
(`schemes/QuodSchemesTests/<scheme>/Digest.lean`), which the kernel computes from the code. Next to
them, `digest-items.txt` holds the sequences of bytes that are hashed for the two, each once, one on
a line, in hexadecimal: a definition, a package, or a node, which names by digest its definition or
package and what fills it (`Quod.Codec.Digest` says the form). Every scheme has such tests. Where
the text of a folder says more schemes than one, its tests pin the two programs of each, below the
name of the scheme, and the file has the items of all of them. The items stand in the order in which
the digests lead to them, as Lean lists them (`Quod.Datum.Resolved.inputs`): of a part first its
definition or package, then its node, then what fills it.

**A release** (`releases/<scheme>/`) holds what is needed to run what a scheme publishes, and proofs
as examples (`examples.txt`), which no digest covers and `scripts/check_proof_bytes.py` reads.
`theorems.txt` has a line for each published theorem, its form, its name and the digests that its
statement names: `sound NAME INSTANCE` or `complete NAME INSTANCE PROVER`. `items.txt` holds what
those digests lead to: beside the items of the programs, the record of an instance, which names its
verifier by digest (`Quod.Codec.Instance`), and what each unit of its deployment declares, which the
record names by digest as well (`Quod.Codec.Deployment`). The theorems of all releases are those
that the audit of the schemes reports (`#published_theorems` in
`schemes/QuodSchemesTests/Axioms.lean`).

The script hashes each item with Python's `hashlib`, starts at the digests that the tests pin or
that the theorems name, reads each record and each node in full and goes on to every item that it
names. Each digest that it comes to is that of an item of the kind that it is named as, and each
item is come to, in the order of the file. So the digests are those of the whole programs and
records in the file, and they fix it to the byte. A definition, a package and what a unit declares
name no item, and are taken by their digest. A record has the digest of what each unit means as
well. It is read and not followed, since no item is behind it.

A pin is read where it is what a theorem or an example says, and the audit's report where it is
code: one that stands in a comment is none.

Each run also checks that damaged items are refused: a byte changed in each item, each item left
out, an item that nothing names, the items in reverse order, the programs with their definitions
alone, and a node left out whose definition another node uses. So are releases whose theorems are
not the published ones.

    python3 scripts/check_digests.py            check every scheme and every release
    python3 scripts/check_digests.py --write    build the programs, write their items and print
                                                their digests, then check
"""

from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from pathlib import Path

from check_lean_hygiene import DATA_MODULE, ROOT, tokenize

SCHEMES = ROOT / "schemes" / "QuodSchemes"
# The folder of what holds of the scheme of every record: no one scheme, so it pins no digest.
EVERY_RECORD = "Record"
TESTS = ROOT / "schemes" / "QuodSchemesTests"
AUDIT = TESTS / "Axioms.lean"
RELEASES = ROOT / "releases"
RELEASED = ["examples.txt", "items.txt", "theorems.txt"]
ITEMS = "digest-items.txt"
PROGRAMS = ("verifier", "prover")

# The version of the form, which every item begins with, and the byte after it.
VERSION = 0
DEFINITION, PACKAGE, DEFINITION_NODE, PACKAGE_NODE, INSTANCE, DECLARED = range(6)
KINDS = ("definition", "package", "node of a definition", "node of a package", "instance",
         "declarations of a unit")

# A digest with the kind of what it is the digest of.
Named = tuple[bytes, int]


class Refused(Exception):
    """Why the items are not those of the digests."""


class Reader:
    """Reads values from the bytes of an item, after the version and the kind."""

    def __init__(self, data: bytes) -> None:
        self.data, self.place = data, 0

    def end(self) -> None:
        if self.place != len(self.data):
            raise Refused("bytes are left after an item")

    def take(self, count: int) -> bytes:
        taken = self.data[self.place:self.place + count]
        if len(taken) != count:
            raise Refused("an item ends inside a value")
        self.place += count
        return taken

    def natural(self) -> int:
        value = shift = 0
        while True:
            digit = self.take(1)[0]
            value |= (digit & 127) << shift
            if digit < 128:
                if digit == 0 and shift:
                    raise Refused("a natural of an item is not in its shortest form")
                return value
            shift += 7

    def many(self, item) -> list:
        return [item() for _ in range(self.natural())]

    def string(self) -> bytes:
        """Bytes with their number before them, as a key is written."""
        return self.take(self.natural())

    def case(self, *fields) -> None:
        """One of several cases, by its tag, with the readers of its fields."""
        tag = self.natural()
        if tag >= len(fields):
            raise Refused("an item holds an unknown case")
        for field in fields[tag]:
            field()


class Typed(Reader):
    """Reads the types and the sizes of an item too, which name no digest."""

    def size(self) -> None:
        self.many(self.term)

    def sizes(self) -> None:
        self.many(self.size)

    def types(self) -> None:
        self.many(self.type)

    def term(self) -> None:
        self.natural()
        self.many(self.atom)
        self.size()

    def atom(self) -> None:
        self.case((self.natural,), (self.natural,),
                  (lambda: self.many(self.natural), self.size), (self.size, self.size))

    def type(self) -> None:
        self.case((), (), (self.size,), (), (self.string,), (self.type, self.size), (self.types,),
                  (self.types,), (self.natural, self.sizes), (self.string, self.sizes, self.types))


class Node(Typed):
    """A node: the digests that it names."""

    def __init__(self, data: bytes) -> None:
        super().__init__(data)
        self.part = self.take(32)
        self.natural()
        self.many(self.type)
        self.many(lambda: self.many(self.operation))
        self.slots = self.many(self.filler)
        self.packages = self.many(self.filler)
        self.end()

    def operation(self) -> None:
        # Of a unit, or one of the three of a kind of oracle message.
        self.case((self.string,), (self.string, lambda: self.case((), (), ())))

    def filler(self) -> bytes:
        digest = self.take(32)
        self.sizes()
        return digest


class Record(Typed):
    """The record of an instance: the digests of what its units declare, and of its verifier."""

    def __init__(self, data: bytes) -> None:
        super().__init__(data)
        self.natural()  # the language
        self.natural()  # the profile of the formats
        self.case((), (), (self.string, self.use))  # how the proof is carried
        self.many(self.commitment)
        self.many(self.use)  # the units of the protocol
        self.natural()  # the capacity of a block of coins
        self.declared = self.many(self.pin)
        self.many(self.natural)  # the naturals of a run
        self.verifier = self.take(32)
        self.end()

    def pin(self) -> bytes:
        """The digest of what a unit declares. That of what it means is read and dropped."""
        declared = self.take(32)
        self.take(32)
        return declared

    def use(self) -> None:
        self.string()  # its key
        self.served()

    def commitment(self) -> None:
        """The kind of messages, whose key is that of the use, and then the use without its key."""
        self.string()  # the key of the kind
        self.natural()  # its static parameters: how many naturals, and the class of each type
        self.many(lambda: self.case((), (), ()))
        for _ in range(3):  # the types of the payload, of an index and of an answer
            self.type()
        self.string()  # the function that reads an answer, with its static arguments
        self.sizes()
        self.types()
        self.served()

    def served(self) -> None:
        """What a use says beside its key: the unit with its version, the arguments, and what
        answers each thing that the unit leaves open."""
        self.string()
        self.natural()
        self.many(self.natural)
        self.many(lambda: self.case((self.string,)))


def named_by(item: bytes) -> list[Named]:
    """The digests of other items that an item names, each with the kind of the item."""
    kind, data = item[1], item[2:]
    if kind == INSTANCE:
        record = Record(data)
        return ([(declared, DECLARED) for declared in record.declared] +
                [(record.verifier, DEFINITION_NODE)])
    if kind not in (DEFINITION_NODE, PACKAGE_NODE):
        return []
    try:
        node = Node(data)
    except RecursionError:
        raise Refused("a node has types inside one another too deep to be read here") from None
    return ([(node.part, DEFINITION if kind == DEFINITION_NODE else PACKAGE)] +
            [(filler, DEFINITION_NODE) for filler in node.slots] +
            [(filler, PACKAGE_NODE) for filler in node.packages])


def text_of(path: Path) -> str:
    """The text of a file, in which no end of a line is read as another."""
    try:
        return path.read_bytes().decode("utf-8")
    except OSError as error:
        raise Refused(f"the file is not read: {error.strerror}") from error


def items_in(text: str) -> list[bytes]:
    """The items of a file, one on a line in lower-case hexadecimal."""
    items = [bytes.fromhex(line) for line in text.splitlines()]
    if b"" in items or text != "".join(item.hex() + "\n" for item in items):
        raise Refused("the items are not one on a line, in lower-case hexadecimal")
    return items


def taken(read, *given) -> bool:
    """Whether what is given is read, and not refused."""
    try:
        read(*given)
    except (Refused, ValueError):
        return False
    return True


def come_to(found: dict[bytes, bytes], pinned: list[Named]) -> list[bytes]:
    """The digests that some digests lead to among the items, each once, in the order in which Lean
    lists what they lead to: the record of an instance, what its units declare and its verifier, and
    of a part its definition or package, its node, and then what fills it."""
    def named_as(digest: bytes, kind: int) -> bytes:
        if digest not in found:
            raise Refused(f"no item is the {KINDS[kind]} {digest.hex()}")
        if found[digest][:2] != bytes([VERSION, kind]):
            raise Refused(f"{digest.hex()} is named as the {KINDS[kind]} and is another item")
        return found[digest]

    reached: dict[bytes, None] = {}
    named = pinned[::-1]
    while named:
        digest, kind = named.pop()
        item = named_as(digest, kind)
        if digest in reached:
            continue
        names = named_by(item)
        if kind in (DEFINITION_NODE, PACKAGE_NODE):
            part, *names = names
            named_as(*part)
            reached[part[0]] = None
        reached[digest] = None
        named += names[::-1]
    return list(reached)


def check_items(items: list[bytes], pinned: list[Named]) -> None:
    """The items are those that are hashed for the pinned digests, each once, in their order."""
    found: dict[bytes, bytes] = {}
    for item in items:
        if found.setdefault(hashlib.sha256(item).digest(), item) is not item:
            raise Refused("an item is there twice")
    reached = come_to(found, pinned)
    if len(reached) != len(items):
        raise Refused(f"{len(items) - len(reached)} items belong to no digest that is named")
    if reached != list(found):
        raise Refused("the items are not in the order in which the digests lead to them")


def damaged(items: list[bytes], pinned: list[Named]) -> list[tuple[str, list[bytes]]]:
    """Files that are not the items: each with what was done to it."""
    cases = [("an item more", items + [bytes([VERSION, DEFINITION])]),
             ("the items in reverse order", items[::-1])]
    for place, item in enumerate(items):
        before, after = items[:place], items[place + 1:]
        cases.append((f"item {place + 1} left out", before + after))
        for position in (0, 1, len(item) // 2, len(item) - 1):
            changed = item[:position] + bytes([item[position] ^ 1]) + item[position + 1:]
            cases.append((f"byte {position} of item {place + 1} changed",
                          before + [changed] + after))
    found = {hashlib.sha256(item).digest(): item for item in items}
    tops = [digest for digest, _ in pinned]
    tops += [digest for top in tops if found[top][1] == INSTANCE
             for digest, _ in named_by(found[top])]
    kept = [found[digest] for digest in dict.fromkeys(tops)]
    kept += [found[Node(top[2:]).part] for top in kept if top[1] == DEFINITION_NODE]
    if len(items) > len(kept):
        cases.append(("the programs and their definitions alone", kept))
    return cases


def self_test() -> list[str]:
    """Two nodes of one definition, of which one names the other: the file with all three items is
    taken in the order of the digests that are asked for, and the file without the named node is
    refused. The record of an instance leads to what its unit declares and then to its verifier, and
    a digest is taken only as one of its kind. A commitment in a record is read with its kind of
    messages. A file has its items in one form, and a pin is one where a theorem or an example says
    it."""
    def digest(item: bytes) -> bytes:
        return hashlib.sha256(item).digest()

    definition = bytes([VERSION, DEFINITION, 7])
    inner = bytes([VERSION, DEFINITION_NODE]) + digest(definition) + bytes(5)
    outer = (bytes([VERSION, DEFINITION_NODE]) + digest(definition) + bytes(3) +
             bytes([1]) + digest(inner) + bytes([0]) + bytes([0]))
    declared = bytes([VERSION, DECLARED, 7])

    def record_at(pinned: bytes, commitments: tuple[bytes, ...] = ()) -> bytes:
        """The language 0, the profile 0, a transcript, the commitments, no other unit, a capacity
        of 1, a pin whose digest of a meaning is no item's, the natural 5, and the verifier."""
        return (bytes([VERSION, INSTANCE, 0, 0, 0, len(commitments)]) + b"".join(commitments) +
                bytes([0, 1, 1]) + pinned + bytes(32) + bytes([1, 5]) + digest(outer))

    # Of two naturals, asked at an index below two. The sizes are the number two, and a function
    # reads an entry.
    two = bytes([1, 2, 0, 0])
    kind = (b"\x04pair\x00\x00\x05\x01" + two + b"\x02" + two + b"\x01" +
            b"\x04item\x01" + two + b"\x01\x01")
    served = b"\x04tree\x01\x01\x20\x01\x00\x04hash"
    record, wrong = record_at(digest(declared)), record_at(digest(definition))
    whole, inner_first = [definition, outer, inner], [definition, inner, outer]
    top, filler = (digest(outer), DEFINITION_NODE), (digest(inner), DEFINITION_NODE)
    findings = []
    if not taken(check_items, whole, [top]) or not taken(check_items, whole, [top, filler]):
        findings.append("two nodes of one definition are refused")
    if not taken(check_items, inner_first, [filler, top]):
        findings.append("the items of two digests are refused in the order of the two")
    if taken(check_items, inner_first, [top]) or taken(check_items, whole, [filler, top]):
        findings.append("items in another order than that of the digests are taken")
    if taken(check_items, [definition, outer], [top]):
        findings.append("a node left out is not seen where another node uses its definition")
    if not taken(check_items, [record, declared] + whole, [(digest(record), INSTANCE)]):
        findings.append("the record of an instance with its unit and its verifier is refused")
    for what, commitment, holds in (("a commitment with its kind", kind + served, True),
                                    ("a commitment with no kind", b"\x04pair" + served, False)):
        with_one = record_at(digest(declared), (commitment,))
        if taken(check_items, [with_one, declared] + whole,
                 [(digest(with_one), INSTANCE)]) != holds:
            findings.append(f"the record of an instance with {what} is "
                            f"{'refused' if holds else 'taken'}")
    if taken(check_items, whole + [record, declared], [(digest(record), INSTANCE)]):
        findings.append("the record of an instance is taken after its verifier")
    if taken(check_items, [record, declared, definition, inner], [(digest(record), INSTANCE)]):
        findings.append("a verifier left out beside its record is not seen")
    if taken(check_items, [record] + whole, [(digest(record), INSTANCE)]):
        findings.append("what a unit declares, left out beside its record, is not seen")
    if taken(check_items, [record] + whole + [declared], [(digest(record), INSTANCE)]):
        findings.append("what a unit declares is taken after the verifier")
    if taken(check_items, [wrong] + whole, [(digest(wrong), INSTANCE)]):
        findings.append("a definition is taken as what a unit declares")
    if taken(check_items, whole, [(digest(outer), INSTANCE)]):
        findings.append("a program is taken as an instance")
    nested = (bytes([VERSION, DEFINITION_NODE]) + digest(definition) + bytes([0, 1]) +
              bytes([5]) * 9999)
    if taken(check_items, [definition, nested], [(digest(nested), DEFINITION_NODE)]):
        findings.append("a node with a type that does not end is taken")
    text = "".join(item.hex() + "\n" for item in whole)
    if not taken(items_in, text) or items_in(text) != whole:
        findings.append("the items of a file are not read")
    for what, other in (("ends of lines of two characters", text.replace("\n", "\r\n")),
                        ("other ends of lines", text.replace("\n", "\r")),
                        ("no end of the last line", text[:-1]), ("an empty line", text + "\n"),
                        ("a mark before the text", "\ufeff" + text), ("capitals", text.upper())):
        if other != text and taken(items_in, other):
            findings.append(f"a file of items with {what} is taken")
    pin = f"verifier.digestNumber =\n    0x{'1' * 64} := by"
    if not taken(pin_in, f"theorem one : {pin} decide", "verifier"):
        findings.append("the digest that a theorem says is no pin")
    for what, other in (("in a comment", f"-- theorem one : {pin} decide"),
                        ("that a premise says", f"theorem one (_ : {pin} decide) : 1 = 1 := rfl"),
                        ("twice", f"example : {pin} decide\n" * 2)):
        if taken(pin_in, other, "verifier"):
            findings.append(f"a pin {what} is taken")
    if not taken(pin_in, f"theorem one : One.{pin} decide", "One.verifier"):
        findings.append("the digest of a program of one of two schemes is no pin")
    for text, other in ((f"theorem one : One.{pin} decide", "verifier"),
                        (f"theorem one : One.{pin} decide", "Two.verifier"),
                        (f"theorem one : {pin} decide", "One.verifier")):
        if taken(pin_in, text, other):
            findings.append(f"another program is taken for the {other}")
    one, two = (f"def {name}.scheme : Scheme where\n" for name in ("One", "Two"))
    both = ["One.verifier", "One.prover", "Two.verifier", "Two.prover"]
    for what, data, programs in (("with no scheme", "def one : Nat := 1\n", [*PROGRAMS]),
                                 ("with one scheme", one, [*PROGRAMS]),
                                 ("with one scheme and one in a comment", f"{one}-- {two}",
                                  [*PROGRAMS]),
                                 ("with two schemes", one + two, both)):
        if (found := programs_of(data)) != programs:
            findings.append(f"the programs of a text {what} are read as {found}")
    return findings


def check_file(path: Path, pinned: list[Named]) -> list[str]:
    """The items of a file are those of the digests, and damaged copies of it are refused."""
    where = path.relative_to(ROOT)
    if not path.is_file():
        return [f"{where}: there is no such file"]
    try:
        items = items_in(text_of(path))
        check_items(items, pinned)
    except (Refused, ValueError) as error:
        return [f"{where}: {error}"]
    findings = [f"{where}: the file with {what} is taken"
                for what, case in damaged(items, pinned) if taken(check_items, case, pinned)]
    if not findings:
        print(f"{where}: {len(pinned)} digests from {len(items)} items, "
              f"{sum(map(len, items))} bytes")
    return findings


def in_code(pattern: str, text: str) -> list[re.Match[str]]:
    """What a pattern finds in a Lean source where the word that it calls `word` is code, and is in
    no comment and no string."""
    words = {(token.line, token.col) for token in tokenize(text)}

    def place(found: re.Match[str]) -> tuple[int, int]:
        start = found.start("word")
        return text.count("\n", 0, start) + 1, start - text.rfind("\n", 0, start) - 1

    return [found for found in re.finditer(pattern, text) if place(found) in words]


# ---------------------------------------------------------------------------- the tests of a scheme

def pin_in(text: str, program: str) -> bytes:
    """The digest of a program that a theorem or an example of a test says."""
    found = in_code(rf"\b(?P<word>theorem|example)( \w+)? : {re.escape(program)}\.digestNumber =\s+"
                    r"0x(?P<digest>[0-9a-f]{64}) := by", text)
    if len(found) != 1:
        raise Refused(f"{len(found)} digests of the {program}")
    return bytes.fromhex(found[0]["digest"])


def scheme_folders() -> list[str]:
    """The folders of the schemes, by name."""
    return sorted(
        path.name for path in SCHEMES.iterdir() if path.is_dir() and path.name != EVERY_RECORD)


def programs_of(data: str) -> list[str]:
    """The programs whose digests the tests of a folder pin, by the module of its data: a verifier
    and a prover, and where a text says more schemes than one, those of each below its name."""
    schemes = in_code(r"(?m)^(?P<word>def) (?P<name>\w+)\.scheme : Scheme\b", data)
    places = [f"{scheme['name']}." for scheme in schemes] if len(schemes) > 1 else [""]
    return [place + program for place in places for program in PROGRAMS]


def programs_in(scheme: str) -> list[str]:
    """The programs of the folder of a scheme."""
    return programs_of(text_of(SCHEMES / scheme / DATA_MODULE))


def pins(scheme: str) -> dict[str, bytes]:
    """The digests that the tests of a folder pin, by the names of its programs."""
    test = TESTS / scheme / "Digest.lean"
    try:
        text = text_of(test)
        return {program: pin_in(text, program) for program in programs_in(scheme)}
    except Refused as error:
        raise Refused(f"{test.relative_to(ROOT)}: {error}") from error


def check_scheme(scheme: str) -> list[str]:
    test = TESTS / scheme / "Digest.lean"
    if not test.is_file():
        return [f"{scheme}: the scheme has no test that pins its digests ({test.name})"]
    try:
        return check_file(TESTS / scheme / ITEMS,
                          [(pin, DEFINITION_NODE) for pin in pins(scheme).values()])
    except Refused as error:
        return [str(error)]


# ------------------------------------------------------------------------------------ the releases

# How many digests the statement of a form names, and of what.
FORMS = {"sound": (INSTANCE,), "complete": (INSTANCE, DEFINITION_NODE)}

# A published theorem: its form, its name and the digests that its statement names.
Theorem = tuple[str, ...]


def theorems(words: list[str]) -> list[Theorem]:
    """The theorems that a text lists, each its form, its name and a digest for each thing that the
    form is about. A name has the characters of ASCII that are seen, so that no two names look alike
    to whoever reads a release."""
    found, rest = [], list(words)
    while rest:
        form = rest[0]
        if form not in FORMS:
            raise Refused(f"{form} is no form of a theorem")
        size = 2 + len(FORMS[form])
        line, rest = rest[:size], rest[size:]
        if len(line) != size or not all(re.fullmatch(r"0x[0-9a-f]{64}", word) for word in line[2:]):
            raise Refused(f"no theorem of the form {form} is written {' '.join(line)}")
        if not re.fullmatch("[!-~]+", line[1]):
            raise Refused(f"the name {line[1]} has characters outside ASCII")
        found.append(tuple(line))
    return found


def reported(audit: str) -> list[Theorem]:
    """The theorems that an audit reports: its one command `#published_theorems`, with the message
    that a build compares it with."""
    commands = in_code(r"(?P<word>#published_theorems)\b", audit)
    reports = in_code(r"/--\s*\ninfo: (?P<report>[^/]*)-/\n#guard_msgs \(whitespace := lax\) in\n"
                      r"(?P<word>#published_theorems) QuodSchemes at QuodLibrary\.catalogue\n",
                      audit)
    if len(commands) != 1 or len(reports) != 1:
        raise Refused(f"{len(commands)} lists of what is published, {len(reports)} of them with a "
                      "report of the schemes that is read here")
    return theorems(reports[0]["report"].split())


def folder_of(theorem: Theorem) -> str:
    """The folder that a theorem is released in, by the scheme that its name begins with:
    `equal-ratio-line` of `QuodSchemes.EqualRatioLine.Published.sound_p25519`."""
    library, scheme, *rest = [*theorem[1].split("."), "", ""]
    if library != SCHEMES.name or not scheme or not any(rest):
        raise Refused(f"{theorem[1]} is no theorem of a scheme")
    return re.sub(r"(?<!^)(?=[A-Z])", "-", scheme).lower()


def listed_in(folder: str, text: str) -> list[Theorem]:
    """The theorems of the release in a folder, by the text that lists them."""
    listed = theorems(text.split())
    ordered = sorted(set(listed), key=lambda theorem: theorem[1])
    if not listed or text != "".join(" ".join(theorem) + "\n" for theorem in ordered):
        raise Refused("the theorems are not each once, one on a line, in the order of names")
    for theorem in listed:
        if folder_of(theorem) != folder:
            raise Refused(f"{theorem[1]} belongs in the release {folder_of(theorem)}")
    return listed


def check_release(folder: Path) -> tuple[list[str], list[Theorem]]:
    """A release is the theorems that it lists with the items of their digests, and examples."""
    where = folder.relative_to(ROOT)
    names = sorted(path.name for path in folder.iterdir()) if folder.is_dir() else "a file"
    if names != RELEASED:
        return [f"{where}: a release has {', '.join(RELEASED)}, and here is {names}"], []
    try:
        listed = listed_in(folder.name, text_of(folder / "theorems.txt"))
    except (Refused, ValueError) as error:
        return [f"{where}/theorems.txt: {error}"], []
    pinned = {(bytes.fromhex(digest[2:]), kind): None
              for form, _, *digests in listed for digest, kind in zip(digests, FORMS[form])}
    return check_file(folder / "items.txt", list(pinned)), listed


def compare(published: list[Theorem], released: list[Theorem]) -> list[str]:
    """Each theorem that the audit reports is in one release, and a release has no other."""
    findings = [f"{theorem[1]}: published, and in {released.count(theorem)} releases"
                for theorem in published if released.count(theorem) != 1]
    return findings + [f"{theorem[1]}: released, and not reported by the audit with these digests"
                       for theorem in released if theorem not in published]


def check_releases() -> list[str]:
    findings, released = [], []
    if not RELEASES.is_dir():
        return [f"{RELEASES.name}: there is no such folder"]
    for folder in sorted(RELEASES.iterdir()):
        found, listed = check_release(folder)
        findings += found
        released += listed
    try:
        return findings + compare(reported(text_of(AUDIT)), released)
    except (Refused, ValueError) as error:
        return findings + [f"{AUDIT.relative_to(ROOT)}: {error}"]


def self_test_releases() -> list[str]:
    """The theorems of the releases are taken where they are those of the report, and a list with a
    theorem left out, twice there, with another digest or beside the report is refused. A report is
    taken where it is code and the only one. A list is that of the scheme of its folder."""
    one, other = (("sound", "a", "0x" + digit * 64) for digit in "12")
    findings = []
    if compare([one], [one]):
        findings.append("the releases of what is published are refused")
    for what, published, released in (
            ("a theorem that no release has", [one], []),
            ("a theorem that two releases have", [one], [one, one]),
            ("a theorem with another digest than the published one", [one], [other]),
            ("a theorem that is not published", [], [one])):
        if not compare(published, released):
            findings.append(f"{what} is not seen")
    for what, words in (("an unknown form", ["knows", *one[1:]]),
                        ("a digest of another length", [*one[:2], one[2][:-1]]),
                        ("a theorem of completeness with one digest", ["complete", *one[1:]]),
                        ("a name with a letter outside ASCII", ["sound", "\u0430", one[2]])):
        if taken(theorems, words):
            findings.append(f"{what} is taken")
    command = "#published_theorems QuodSchemes at QuodLibrary.catalogue\n"
    report = f"/--\ninfo: {' '.join(one)}\n-/\n#guard_msgs (whitespace := lax) in\n{command}"
    if not taken(reported, report) or reported(report) != [one]:
        findings.append("the report of an audit is not read")
    for what, audit in (("no report", ""), ("two reports", report + report),
                        ("a report in a comment", f"/-\n{report}-/\n"),
                        ("a report in a comment beside the list", f"/-\n{report}-/\n{command}"),
                        ("a list with no report", command)):
        if taken(reported, audit):
            findings.append(f"an audit with {what} is taken")
    first = ("sound", "QuodSchemes.EqualRatio.Published.a", one[2])
    second = ("sound", "QuodSchemes.EqualRatio.Published.b", one[2])
    lines = [" ".join(theorem) + "\n" for theorem in (first, second)]
    whole = "".join(lines)
    if not taken(listed_in, "equal-ratio", whole):
        findings.append("the theorems of a release are refused")
    for what, folder, text in (("of another scheme", "equal-ratio-line", whole),
                               ("with no theorem", "equal-ratio", ""),
                               ("out of order", "equal-ratio", lines[1] + lines[0]),
                               ("with a theorem twice", "equal-ratio", lines[0] + lines[0]),
                               ("with two on a line", "equal-ratio", whole.replace("\n", " ")),
                               ("with other ends of lines", "equal-ratio",
                                whole.replace("\n", "\r\n")),
                               ("of no scheme", "equal-ratio", " ".join(one) + "\n")):
        if taken(listed_in, folder, text):
            findings.append(f"a release {what} is taken")
    return findings


# ------------------------------------------------------------------------------------- the command

def write(scheme: str) -> None:
    """Write the items of a scheme's programs, each once, and print the digests of the programs."""
    module = f"QuodSchemesTests.{scheme}.Programs"
    programs = programs_in(scheme)
    source = f"import {module}\nimport Quod.Codec.Digest\nopen Quod.Datum\n"
    for program in programs:
        source += (f"#eval show IO Unit from do\n"
                   f"  IO.println s!\"{program} {{{module}.{program}.digest.hex}}\"\n"
                   f"  for bytes in {module}.{program}.inputs do\n"
                   f"    IO.println (Bytes.hex ⟨bytes.toArray⟩)\n")
    run = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, cwd=ROOT, text=True,
                         capture_output=True, check=False)
    if run.returncode != 0:
        raise SystemExit(f"{module}: Lean does not print the items\n{run.stdout}{run.stderr}")
    items = []
    for line in run.stdout.splitlines():
        words = line.split()
        if words[0] in programs:
            print(f"{scheme}: the digest of the {words[0]} is\n    0x{words[1]}")
        elif words[0] not in items:
            items.append(words[0])
    (TESTS / scheme / ITEMS).write_text("\n".join(items) + "\n", encoding="ascii")


def main() -> int:
    arguments = sys.argv[1:]
    if arguments not in ([], ["--write"]):
        print(__doc__, file=sys.stderr)
        return 2
    schemes = scheme_folders()
    if arguments:
        modules = [f"QuodSchemesTests.{scheme}.Programs" for scheme in schemes]
        built = subprocess.run(["lake", "build", "--iofail", "Quod.Codec.Digest", *modules],
                               cwd=ROOT, check=False)
        if built.returncode != 0:
            return 1
        for scheme in schemes:
            write(scheme)
    findings = self_test() + self_test_releases()
    findings += [finding for scheme in schemes for finding in check_scheme(scheme)]
    findings += check_releases()
    for finding in findings:
        print(finding, file=sys.stderr)
    return 1 if findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
