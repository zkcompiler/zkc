#!/usr/bin/env python3
"""Compute the digests of the schemes' programs again, outside Lean and with no build.

The tests of a scheme pin the digests of its generated verifier and prover
(`schemes/QuodSchemesTests/<scheme>/Digest.lean`), which the kernel computes from the code. Next to
them, `digest-items.txt` holds the sequences of bytes that are hashed for the two, each once, one on
a line, in hexadecimal: a definition, a package, or a node, which names by digest its definition or
package and what fills it (`Quod.Codec.Digest` says the form).

The script hashes each item with Python's `hashlib`, starts at the two pinned digests, reads each
node in full and goes on to every digest that the node names. Each digest that it comes to is that
of an item of the kind that it is named as, and each item is come to. So the pinned digests are
those of the whole programs in the file. Every scheme has such tests.

Each run also checks that damaged items are refused: a byte changed in each item, each item left
out, an item that nothing names, the two programs with their definitions alone, and a node left
out whose definition another node uses.

    python3 scripts/check_digests.py            check every scheme
    python3 scripts/check_digests.py --write    build the programs, write their items and print
                                                their digests, then check
"""

from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCHEMES = ROOT / "schemes" / "QuodSchemes"
TESTS = ROOT / "schemes" / "QuodSchemesTests"
ITEMS = "digest-items.txt"
PROGRAMS = ("verifier", "prover")

# The version of the form, which every item begins with, and the byte after it.
VERSION = 0
DEFINITION, PACKAGE, DEFINITION_NODE, PACKAGE_NODE = range(4)
KINDS = ("definition", "package", "node of a definition", "node of a package")


class Refused(Exception):
    """Why the items are not those of the pinned digests."""


class Node:
    """A node, read from its bytes after the version and the kind: the digests that it names."""

    def __init__(self, data: bytes) -> None:
        self.data, self.place = data, 0
        self.part = self.take(32)
        self.natural()
        self.many(self.type)
        self.many(lambda: self.many(self.operation))
        self.slots = self.many(self.filler)
        self.packages = self.many(self.filler)
        if self.place != len(data):
            raise Refused("bytes are left after a node")

    def take(self, count: int) -> bytes:
        taken = self.data[self.place:self.place + count]
        if len(taken) != count:
            raise Refused("a node ends inside a value")
        self.place += count
        return taken

    def natural(self) -> int:
        value = shift = 0
        while True:
            digit = self.take(1)[0]
            value |= (digit & 127) << shift
            if digit < 128:
                if digit == 0 and shift:
                    raise Refused("a natural of a node is not in its shortest form")
                return value
            shift += 7

    def many(self, item) -> list:
        return [item() for _ in range(self.natural())]

    def key(self) -> None:
        self.take(self.natural())

    def case(self, *fields) -> None:
        """One of several cases, by its tag, with the readers of its fields."""
        tag = self.natural()
        if tag >= len(fields):
            raise Refused("a node holds an unknown case")
        for field in fields[tag]:
            field()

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
        self.case((), (), (self.size,), (), (self.key,), (self.type, self.size), (self.types,),
                  (self.types,), (self.natural, self.sizes), (self.key, self.sizes, self.types))

    def operation(self) -> None:
        self.case((self.key,), (self.key, self.natural))

    def filler(self) -> bytes:
        digest = self.take(32)
        self.sizes()
        return digest


def check_items(items: list[bytes], pinned: list[bytes]) -> None:
    """The items are those that are hashed for the programs of the pinned digests, each once."""
    found: dict[bytes, bytes] = {}
    for item in items:
        if found.setdefault(hashlib.sha256(item).digest(), item) is not item:
            raise Refused("an item is there twice")
    reached: dict[bytes, int] = {}
    named = [(digest, DEFINITION_NODE) for digest in pinned]
    while named:
        digest, kind = named.pop()
        if digest not in found:
            raise Refused(f"no item is the {KINDS[kind]} {digest.hex()}")
        item = found[digest]
        if item[:2] != bytes([VERSION, kind]):
            raise Refused(f"{digest.hex()} is named as a {KINDS[kind]} and is another item")
        if digest in reached:
            continue
        reached[digest] = kind
        if kind in (DEFINITION_NODE, PACKAGE_NODE):
            node = Node(item[2:])
            named.append((node.part, DEFINITION if kind == DEFINITION_NODE else PACKAGE))
            named += [(filler, DEFINITION_NODE) for filler in node.slots]
            named += [(filler, PACKAGE_NODE) for filler in node.packages]
    if len(reached) != len(items):
        raise Refused(f"{len(items) - len(reached)} items are no part of the programs")


def refused(items: list[bytes], pinned: list[bytes]) -> bool:
    try:
        check_items(items, pinned)
    except Refused:
        return True
    return False


def damaged(items: list[bytes], pinned: list[bytes]) -> list[tuple[str, list[bytes]]]:
    """Files that are not the items: each with what was done to it."""
    cases = [("an item more", items + [bytes([VERSION, DEFINITION])])]
    for place, item in enumerate(items):
        before, after = items[:place], items[place + 1:]
        cases.append((f"item {place + 1} left out", before + after))
        for position in (0, 1, len(item) // 2, len(item) - 1):
            changed = item[:position] + bytes([item[position] ^ 1]) + item[position + 1:]
            cases.append((f"byte {position} of item {place + 1} changed",
                          before + [changed] + after))
    digests = {hashlib.sha256(item).digest(): item for item in items}
    tops = [digests[digest] for digest in pinned]
    parts = [digests[Node(top[2:]).part] for top in tops]
    if len(items) > 4:
        cases.append(("the programs and their definitions alone", list({*tops, *parts})))
    return cases


def self_test() -> list[str]:
    """Two nodes of one definition, of which one names the other: the file with all three items is
    taken, and the file without the named node is refused."""
    def digest(item: bytes) -> bytes:
        return hashlib.sha256(item).digest()

    definition = bytes([VERSION, DEFINITION, 7])
    inner = bytes([VERSION, DEFINITION_NODE]) + digest(definition) + bytes(5)
    outer = (bytes([VERSION, DEFINITION_NODE]) + digest(definition) + bytes(3) +
             bytes([1]) + digest(inner) + bytes([0]) + bytes([0]))
    findings = []
    if refused([definition, inner, outer], [digest(outer)]):
        findings.append("two nodes of one definition are refused")
    if not refused([definition, outer], [digest(outer)]):
        findings.append("a node left out is not seen where another node uses its definition")
    return findings


def pins(test: Path) -> list[bytes]:
    text = test.read_text(encoding="utf-8")
    return [bytes.fromhex(pin) for program in PROGRAMS
            for pin in re.findall(rf"\b{program}\.digestNumber =\s+0x([0-9a-f]{{64}}) := by", text)]


def check(scheme: str) -> list[str]:
    test, path = TESTS / scheme / "Digest.lean", TESTS / scheme / ITEMS
    if not test.is_file():
        return [f"{scheme}: the scheme has no test that pins its digests ({test.name})"]
    pinned = pins(test)
    if len(pinned) != len(PROGRAMS):
        return [f"{scheme}: the tests pin {len(pinned)} digests and not {len(PROGRAMS)}"]
    if not path.is_file():
        return [f"{scheme}: there is no {ITEMS}"]
    try:
        items = [bytes.fromhex(line) for line in path.read_text(encoding="ascii").splitlines()]
        check_items(items, pinned)
    except (Refused, ValueError) as error:
        return [f"{scheme}: {error}"]
    findings = [f"{scheme}: the file with {what} is taken"
                for what, case in damaged(items, pinned) if not refused(case, pinned)]
    if not findings:
        print(f"{scheme}: {len(pinned)} digests from {len(items)} items, "
              f"{sum(map(len, items))} bytes")
    return findings


def write(scheme: str) -> None:
    """Write the items of a scheme's programs, each once, and print the digests of the programs."""
    module = f"QuodSchemesTests.{scheme}.Programs"
    source = f"import {module}\nimport Quod.Codec.Digest\nopen Quod.Datum\n"
    for program in PROGRAMS:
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
        if words[0] in PROGRAMS:
            print(f"{scheme}: the digest of the {words[0]} is\n    0x{words[1]}")
        elif words[0] not in items:
            items.append(words[0])
    (TESTS / scheme / ITEMS).write_text("\n".join(items) + "\n", encoding="ascii")


def main() -> int:
    arguments = sys.argv[1:]
    if arguments not in ([], ["--write"]):
        print(__doc__, file=sys.stderr)
        return 2
    schemes = sorted(path.name for path in SCHEMES.iterdir() if path.is_dir())
    if arguments:
        modules = [f"QuodSchemesTests.{scheme}.Programs" for scheme in schemes]
        built = subprocess.run(["lake", "build", "--iofail", "Quod.Codec.Digest", *modules],
                               cwd=ROOT, check=False)
        if built.returncode != 0:
            return 1
        for scheme in schemes:
            write(scheme)
    findings = self_test() + [finding for scheme in schemes for finding in check(scheme)]
    for finding in findings:
        print(finding, file=sys.stderr)
    return 1 if findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
