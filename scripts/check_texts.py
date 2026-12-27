#!/usr/bin/env python3
"""Check that the module of data beside each text was written from that text, and that tests compare
the module with the text, with no build.

A text of the language is a file `NAME.quod`. The module of its data stands beside it as
`Datum.lean`, and `just data` writes it. A test has the kernel compare the module with what the text
gives (`file_gives_data "NAME.quod"`, with the file named from the folder of the test). Lake builds
that test again when what the module gives its importers changes, and not when the text alone does.
So the module holds the SHA-256 of the file (`fileDigest`), and this check computes it again. A
comment or a private declaration that is written into the module by hand is not seen here: `just
data` writes the module without it.

What the text gives is what the reader makes of it. That the code means what the text says is
another test, a theorem `Says` of the characters of the file (`file_characters% "NAME.quod"`). The
statement asks for a line of each definition and each relation, so this check asks for the theorem
alone.

Refused are a text with no module beside it, a text that no test compares, a text of whose code no
test says that it means what the text says, a module with the digest of another text or that names
another file, and a module with such a digest and no text beside it.

Each run also checks that damage is refused, at each text: a byte added to the text, another digit
of the digest, a module with no digest, a module that names another file, no module, no test of the
one kind or of the other, and no text.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys

from check_lean_hygiene import ROOT, Token, lean_sources, tokenize

SUFFIX = ".quod"
MODULE = "Datum.lean"

# The command of a test that compares the module beside a text with what the text gives.
COMMAND = "file_gives_data"
STRING = re.compile(r'"([^"\\]*)"')

# The statement of a test that the code of a text means what the text says, and what stands in it
# for the characters of a file.
STATEMENT = "Says"
CHARACTERS = "file_characters"

# The declaration of a digest as `Quod.Cli.Write` prints it.
DIGEST = re.compile(
    r"/-- The SHA-256 of the file `(?P<file>[^`]*)`\. -/\n"
    r"def fileDigest : Nat :=\s+0x(?P<digits>[0-9a-f]{64})\n")


@dataclass(frozen=True)
class Tree:
    """What the check reads of the files, each by its path from the root."""

    texts: dict[Path, bytes]
    # The files with the name of a module of data.
    modules: dict[Path, str]
    # The texts that a test compares with the module.
    compared: frozenset[Path]
    # The texts of which a test says that the code means what they say.
    said: frozenset[Path]


def read_tree() -> Tree:
    """The files that git tracks or would track."""
    listed = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--",
         f"*{SUFFIX}"], cwd=ROOT, check=True, capture_output=True).stdout
    texts = {Path(name): (ROOT / name).read_bytes()
             for name in listed.decode().split("\0") if name and (ROOT / name).is_file()}
    modules, compared, said = {}, set(), set()
    for path in lean_sources():
        source = path.read_text(encoding="utf-8")
        if path.name == MODULE:
            modules[path.relative_to(ROOT)] = source
        if COMMAND in source:
            compared.update(compared_in(path.relative_to(ROOT), source))
        if CHARACTERS in source:
            said.update(said_in(path.relative_to(ROOT), source))
    return Tree(texts, modules, frozenset(compared), frozenset(said))


def named(path: Path, lines: list[str], argument: Token) -> Iterator[Path]:
    """The file that a string in a module names, from the folder of the module."""
    if argument.kind == "LIT" and (file := STRING.match(lines[argument.line - 1], argument.col)):
        yield Path(os.path.normpath(path.parent / file[1]))


def compared_in(path: Path, source: str) -> Iterator[Path]:
    """The texts that the tests of a module compare. A comment and a string are no command."""
    tokens = tokenize(source)
    lines = source.split("\n")
    for command, argument in zip(tokens, tokens[1:]):
        if (command.kind, command.text) == ("IDENT", COMMAND):
            yield from named(path, lines, argument)


def said_in(path: Path, source: str) -> Iterator[Path]:
    """The texts of whose code a theorem of a module says that it means what the text says: from the
    colon of the theorem on the statement is `Says`, and the characters are those of the file."""
    tokens = tokenize(source)
    lines = source.split("\n")
    words = [token.text for token in tokens]
    for place, word in enumerate(words):
        if word != STATEMENT or words[place - 1] != ":":
            continue
        for at in range(place, len(words)):
            if words[at] in ("theorem", "example", "def"):
                break
            if words[at:at + 2] == [CHARACTERS, "%"]:
                yield from named(path, lines, tokens[at + 2])
                break


def problems(tree: Tree) -> dict[Path, str]:
    """Why a text has no module of its data, or why a module of data has no text."""
    found = {}
    for path, text in tree.texts.items():
        module = tree.modules.get(path.with_name(MODULE))
        written = DIGEST.findall(module or "")
        if module is None:
            found[path] = f"there is no {MODULE} beside it"
        elif len(written) != 1:
            found[path] = f"the {MODULE} beside it has no digest of a text"
        elif written[0][0] != path.name:
            found[path] = f"the {MODULE} beside it was written from {written[0][0]}"
        elif written[0][1] != sha256(text).hexdigest():
            found[path] = f"the {MODULE} beside it was written from another text"
        elif path not in tree.compared:
            found[path] = f"no test compares the {MODULE} beside it: `{COMMAND} \"{path.name}\"`"
        elif path not in tree.said:
            found[path] = (f"no test says that its code means what it says: a theorem "
                           f"`{STATEMENT}` of `{CHARACTERS}% \"{path.name}\"`")
    for path, module in tree.modules.items():
        if (written := DIGEST.search(module)) and path.with_name(written["file"]) not in tree.texts:
            found[path] = f"there is no text {written['file']} beside it"
    return found


def damaged(tree: Tree, path: Path) -> Iterator[tuple[str, Tree]]:
    """The tree with one thing wrong at a text and its module, each with what was done to it."""
    beside = path.with_name(MODULE)
    text, module = tree.texts[path], tree.modules[beside]
    digits = sha256(text).hexdigest()
    other = ("1" if digits[0] == "0" else "0") + digits[1:]

    def with_module(source: str) -> Tree:
        return replace(tree, modules=tree.modules | {beside: source})

    yield "a byte added to the text", replace(tree, texts=tree.texts | {path: text + b"\n"})
    yield "another digit of the digest", with_module(module.replace(digits, other))
    yield "a module with no digest", with_module(module.replace("def fileDigest", "def digest"))
    yield "a module that names another file", with_module(
        module.replace(f"`{path.name}`. -/", "`x`. -/"))
    yield "no module", replace(
        tree, modules={name: source for name, source in tree.modules.items() if name != beside})
    yield "no test of the module", replace(tree, compared=tree.compared - {path})
    yield "no test of what the text says", replace(tree, said=tree.said - {path})
    yield "no text", replace(
        tree, texts={name: bytes_ for name, bytes_ in tree.texts.items() if name != path})


def main() -> int:
    tree = read_tree()
    errors = [f"{path}: {why}" for path, why in problems(tree).items()]
    if not errors:
        errors = [f"{path}: this check does not refuse {kind}"
                  for path in tree.texts for kind, other in damaged(tree, path)
                  if not problems(other).keys() & {path, path.with_name(MODULE)}]
    for error in errors:
        print(f"error: {error}", file=sys.stderr)
    if errors:
        print("`just data` writes the module of data beside each text, and a test compares it.",
              file=sys.stderr)
        return 1
    print(f"texts: {len(tree.texts)}, each with the module of its data beside it and with a test "
          "that its code means what it says")
    return 0


if __name__ == "__main__":
    sys.exit(main())
