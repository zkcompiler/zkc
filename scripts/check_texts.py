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
another test, a theorem `Says` of the characters of the file (`file_characters% "NAME.quod"`) with
the proof `text_says`. The statement asks for a line of each definition and each relation, and the
tactic refuses a statement with a premise, or with other code than the data has whose vocabulary it
names. So this check asks for the theorem, for the vocabulary of the text's data (`NAME.vocabulary`
where the text begins with `module NAME`) and for the proof.

Refused are a text with no module beside it, a text that no test compares, a text of whose code no
test says that it means what the text says, a module with the digest of another text or that names
another file, and a module with such a digest and no text beside it.

Each run also checks that damage is refused, at each text: a byte added to the text, another digit
of the digest, a module with no digest, a module that names another file, no module, no test of the
module, no theorem of what the text says, that theorem with another proof or of other data, and no
text.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace
from functools import cache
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

# The statement of a test that the code of a text means what the text says, what stands in it for
# the characters of a file, and its proof.
STATEMENT = "Says"
CHARACTERS = "file_characters"
PROOF = "text_says"

# The name of a text, which its data has in the name of the vocabulary.
NAME = re.compile(rb"^module (\w+)", re.MULTILINE)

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
    # The modules that speak of the characters of a file.
    speaking: dict[Path, str]


def read_tree() -> Tree:
    """The files that git tracks or would track."""
    listed = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--",
         f"*{SUFFIX}"], cwd=ROOT, check=True, capture_output=True).stdout
    texts = {Path(name): (ROOT / name).read_bytes()
             for name in listed.decode().split("\0") if name and (ROOT / name).is_file()}
    modules, compared, speaking = {}, set(), {}
    for path in lean_sources():
        source = path.read_text(encoding="utf-8")
        if path.name == MODULE:
            modules[path.relative_to(ROOT)] = source
        if COMMAND in source:
            compared.update(compared_in(path.relative_to(ROOT), source))
        if CHARACTERS in source:
            speaking[path.relative_to(ROOT)] = source
    return Tree(texts, modules, frozenset(compared), speaking)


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


def places(words: list[str], *piece: str) -> list[int]:
    """Where these words stand one after the other."""
    return [at for at in range(len(words)) if tuple(words[at:at + len(piece)]) == piece]


@cache
def said_in(path: Path, source: str) -> frozenset[tuple[Path, str]]:
    """The texts of whose code a theorem of a module says that it means what the text says, each
    with the name in the vocabulary of the data: the statement is `Says name.vocabulary`, the
    characters in it are those of the file, and the proof is the tactic."""
    tokens = tokenize(source)
    lines = source.split("\n")
    words = [token.text for token in tokens]
    starts = [at for at, word in enumerate(words) if word in ("theorem", "example", "def")]
    found: set[tuple[Path, str]] = set()
    for start, end in zip(starts, [*starts[1:], len(words)]):
        here = words[start:end]
        if here[0] != "theorem" or not places(here, ":", "=", "by", PROOF):
            continue
        for statement in places(here, ":", STATEMENT):
            if here[statement + 3:statement + 5] == [".", "vocabulary"]:
                found.update((file, here[statement + 2]) for at in places(here, CHARACTERS, "%")
                             for file in named(path, lines, tokens[start + at + 2]))
    return frozenset(found)


def name_of(text: bytes) -> str:
    """The name of a text; a text without one is refused by the reader."""
    return found[1].decode() if (found := NAME.search(text)) else ""


def problems(tree: Tree) -> dict[Path, str]:
    """Why a text has no module of its data or no test, or why a module of data has no text."""
    found = {}
    said = {pair for path, source in tree.speaking.items() for pair in said_in(path, source)}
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
        elif (path, name_of(text)) not in said:
            found[path] = (f"no test says that its code means what it says: a theorem "
                           f"`{STATEMENT} {name_of(text)}.vocabulary` of "
                           f"`{CHARACTERS}% \"{path.name}\"` by `{PROOF}`")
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
    for kind, old, new in (
            ("no theorem of what the text says", STATEMENT, "Holds"),
            ("another proof of what the text says", PROOF, "exact proof"),
            ("what the text says of other data", f"{name_of(text)}.vocabulary", "x.vocabulary")):
        yield kind, replace(tree, speaking=tree.speaking | {
            name: source.replace(old, new) for name, source in tree.speaking.items()})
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
