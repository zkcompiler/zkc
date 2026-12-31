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
another test, a theorem of this form, where the text begins with `module NAME`:

    theorem name : Says NAME.vocabulary records (file_characters% "NAME.quod") lines := by
      text_says

It has these parts and no other. The records and the lines are a name or stand in brackets. Nothing
stands between the name and the statement, and nothing follows the lines, so nothing weakens it. The
proof is the tactic, and after it may stand names of theorems that have some of the lines
(`text_says using first, second`). No error is expected of it. The rest is of the build: the
statement asks for a line of each definition and each relation and for the lines of each protocol,
the tactic refuses other code than the data has, and a line from another theorem is of the same
text.

The tactic proves a line that has no arguments, where a parameter has a type with no value. So the
theorem of a scheme's text has another one right after it, that no line of it is such where each of
its naturals is one:

    theorem name : name_of_the_first.withoutArguments 1 = [] := by kernel_rfl

Nothing stands between the two but a comment, so the second is of the first and of no other theorem
with its name.

Refused are a text with no module beside it, a text that no test compares, a text with no theorem of
the first form, a text of a scheme with none of the second, a module with the digest of another text
or that names another file, and a module with such a digest and no text beside it.

Each run also checks that damage is refused, at each text: a byte added to the text, another digit
of the digest, a module with no digest, a module that names another file, no module, no test of the
module, no text, and in the place of the theorem another statement, one of other data or of another
file, one with a premise or a variable, one with something after the lines, one by another tactic,
one with another proof, alone, beside the tactic or after the names, one that names no theorem but
has a term there, and one of which an error is expected. At a text of a scheme it is also checked
that in the place of the second theorem none is taken, nor one of another theorem, nor one of
another number, nor one that names a line without arguments, nor one with a premise, nor one in
another namespace, nor one of which an error is expected.
"""

from __future__ import annotations

from collections.abc import Iterator
from contextlib import suppress
from dataclasses import dataclass, replace
from functools import cache
from hashlib import sha256
from pathlib import Path
import os
import re
import sys

from sources import (
    DATA_MODULE as MODULE, ROOT, Token, lean_sources, texts as language_texts, tokenize)

# The command of a test that compares the module beside a text with what the text gives.
COMMAND = "file_gives_data"
# A string on one line, with no escape in it.
STRING = re.compile(r'"([^"\\\n]*)"')

# The statement of a test that the code of a text means what the text says, what stands in it for
# the characters of a file, and its proof.
STATEMENT = "Says"
CHARACTERS = "file_characters"
PROOF = "text_says"
# What stands in it before the names of theorems that have some of the lines.
TAKING = "using"
# The lines of such a theorem that have no arguments, and the proof that there are none.
WITHOUT = "withoutArguments"
COMPUTED = "kernel_rfl"
# The folder of the schemes. The text of each has the second theorem beside the first.
SCHEMES = "schemes"
# What closes a bracket.
CLOSING = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
# The command that may expect an error of what stands under it.
GUARD = "#guard_msgs"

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
    texts = {path: (ROOT / path).read_bytes() for path in language_texts()}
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


def named(path: Path, argument: Token) -> Iterator[Path]:
    """The file that a string in a module names, from the folder of the module."""
    if file := STRING.fullmatch(argument.text):
        yield Path(os.path.normpath(path.parent / file[1]))


def compared_in(path: Path, source: str) -> Iterator[Path]:
    """The texts that the tests of a module compare. A comment and a string are no command."""
    tokens = tokenize(source)
    for command, argument in zip(tokens, tokens[1:]):
        if command.text == COMMAND:
            yield from named(path, argument)


class OtherForm(Exception):
    """A theorem has another form than the one above."""


@dataclass
class Place:
    """A place among the words of a source, for reading on from it."""

    tokens: list[Token]
    at: int

    def sees(self, *piece: str) -> bool:
        """Whether these words stand here."""
        return tuple(token.text for token in self.tokens[self.at:self.at + len(piece)]) == piece

    def skip(self, *piece: str) -> None:
        """Reads these words, which are to stand here."""
        if not self.sees(*piece):
            raise OtherForm
        self.at += len(piece)

    def name(self) -> str:
        """Reads a name, with the names after its full stops."""
        begin = self.at
        while self.at < len(self.tokens) and re.match(r"\w", self.tokens[self.at].text):
            self.at += 1
            if not self.sees("."):
                return "".join(token.text for token in self.tokens[begin:self.at])
            self.skip(".")
        raise OtherForm

    def string(self) -> Token:
        """Reads a string."""
        for token in self.tokens[self.at:self.at + 1]:
            if STRING.fullmatch(token.text):
                self.at += 1
                return token
        raise OtherForm

    def term(self) -> None:
        """Reads a name, or what stands in brackets."""
        if not any(self.sees(bracket) for bracket in CLOSING):
            self.name()
            return
        open_ = 0
        for token in self.tokens[self.at:]:
            open_ += (token.text in CLOSING) - (token.text in CLOSING.values())
            self.at += 1
            if open_ == 0:
                return
        raise OtherForm

    def end(self) -> None:
        """Nothing follows, or a command does: a word at the beginning of a line."""
        for token in self.tokens[self.at:self.at + 1]:
            if token.col != 0 or not re.match(r"[\w@#]", token.text):
                raise OtherForm


def said_by(tokens: list[Token], start: int) -> tuple[str, Token, bool]:
    """The vocabulary in the theorem that begins here, the name of its file, and whether the second
    theorem follows it."""
    place = Place(tokens, start)
    place.skip("theorem")
    theorem = place.name()
    place.skip(":", STATEMENT)
    vocabulary = place.name()
    place.term()
    place.skip("(", CHARACTERS, "%")
    file = place.string()
    place.skip(")")
    place.term()
    place.skip(":", "=", "by", PROOF)
    if place.sees(TAKING):
        place.skip(TAKING)
        place.name()
        while place.sees(","):
            place.skip(",")
            place.name()
    place.end()
    return vocabulary, file, is_of(theorem, tokens, place.at)


def is_of(theorem: str, tokens: list[Token], start: int) -> bool:
    """Whether what begins here says that no line of this theorem is without arguments."""
    place = Place(tokens, start)
    with suppress(OtherForm):
        place.skip("theorem")
        place.name()
        place.skip(":")
        if place.name() == f"{theorem}.{WITHOUT}":
            place.skip("1", "=", "[", "]", ":", "=", "by", COMPUTED)
            place.end()
            return True
    return False


@cache
def said_in(path: Path, source: str) -> frozenset[tuple[Path, str, bool]]:
    """The texts of which a module has a theorem of the first form above, each with its vocabulary
    and with whether the second follows it."""
    tokens = tokenize(source)
    words = [token.text for token in tokens]
    starts = [at for at, word in enumerate(words) if word in ("theorem", "example", "def")]
    starts = [start for before, start in zip([0, *starts], starts)
              if GUARD not in words[before:start]]
    found: set[tuple[Path, str, bool]] = set()
    for start in starts:
        with suppress(OtherForm):
            vocabulary, file, is_applied = said_by(tokens, start)
            found.update((text, vocabulary, is_applied) for text in named(path, file))
    return frozenset(found)


def vocabulary_of(text: bytes) -> str:
    """The vocabulary in the data of a text; a text without a name is refused by the reader."""
    return f"{found[1].decode()}.vocabulary" if (found := NAME.search(text)) else ""


def problems(tree: Tree) -> dict[Path, str]:
    """Why a text has no module of its data or no test, or why a module of data has no text."""
    found = {}
    theorems = [one for path, source in tree.speaking.items() for one in said_in(path, source)]
    said = {(text, vocabulary) for text, vocabulary, _ in theorems}
    applied = {(text, vocabulary) for text, vocabulary, is_applied in theorems if is_applied}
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
        elif (path, vocabulary_of(text)) not in said:
            found[path] = (f"no test says that its code means what it says: `theorem name : "
                           f"{STATEMENT} {vocabulary_of(text)} records "
                           f"({CHARACTERS}% \"{path.name}\") lines := by {PROOF}`")
        elif path.parts[0] == SCHEMES and (path, vocabulary_of(text)) not in applied:
            found[path] = ("the theorem of what it says is not followed by one that each line has "
                           f"arguments: `theorem name : name_of_the_first.{WITHOUT} 1 = [] := by "
                           f"{COMPUTED}`")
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
    applied = [
        ("no test of the arguments", rf"\b{WITHOUT}\b", "others"),
        ("a test of the arguments of another theorem", rf"\w+\.{WITHOUT}\b", f"other.{WITHOUT}"),
        ("a test of the arguments at another number", rf"\b{WITHOUT} 1\b", f"{WITHOUT} 2"),
        ("a test that names a line without arguments", rf"({WITHOUT} \w+ =) \[\]", r"\1 [line]"),
        ("a test of the arguments with a premise", rf": (\w+\.{WITHOUT})\b",
         r"(never : False) : \1"),
        ("a test of the arguments in another namespace", rf"(theorem \w+ : \w+\.{WITHOUT})\b",
         r"namespace Other\n\1"),
        ("a test of the arguments of which an error is expected",
         rf"(theorem \w+ : \w+\.{WITHOUT})\b", rf"{GUARD} in\n\1"),
    ] if path.parts[0] == SCHEMES else []
    for kind, old, new in (
            *applied,
            ("another statement", rf": {STATEMENT}\b", ": Holds"),
            ("a statement of other data", re.escape(vocabulary_of(text)), "x.vocabulary"),
            ("a statement of another file", re.escape(path.name), "x.quod"),
            ("a statement with a premise", rf": {STATEMENT}\b", f"(never : False) : {STATEMENT}"),
            ("a statement with a variable", rf": {STATEMENT}\b", f"(count : Nat) : {STATEMENT}"),
            ("a statement or another", rf":=\s+by\s+{PROOF}", f"∨ True := by {PROOF}"),
            ("what follows from a statement", rf":=\s+by\s+{PROOF}", f"→ True := by {PROOF}"),
            ("another tactic", rf"\b{PROOF}\b", "decide"),
            ("another proof", rf"\b{PROOF}\b", "exact proof"),
            ("another proof beside this one", rf"\b{PROOF}\b", f"{PROOF} <|> exact proof"),
            ("another proof after the names", rf"\b{PROOF}\b",
             f"{PROOF} {TAKING} one, two <|> exact proof"),
            ("a term where names stand", rf"\b{PROOF}\b", f"{PROOF} {TAKING} (proof)"),
            ("a statement of which an error is expected", r"\btheorem\b", f"{GUARD} in theorem")):
        yield kind, replace(tree, speaking=tree.speaking | {
            name: re.sub(old, new, source) for name, source in tree.speaking.items()})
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
