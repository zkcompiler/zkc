"""What the scripts share: the root of the repository, the files that git lists, and the one reader
of the text of a Lean source.

The reader cuts a source into pieces, each with its kind and its place (`pieces`). All else that a
script reads of a source is made of them: its code word by word (`tokenize`), its imports
(`header`), its text without the comments (`without_comments`), and what of a pattern is code
(`in_code`). Its own cases stand in `check_lean_hygiene.py`, which reads every source whole.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Iterator
import os
from pathlib import Path
import re
import subprocess
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent.parent

# Each source folder with the roots of the libraries in it: the library and its tests.
SOURCE_FOLDERS = {
    "quod": ("Quod", "QuodTests"),
    "demonstrandum": ("Demonstrandum", "DemonstrandumTests"),
    "library": ("QuodLibrary", "QuodLibraryTests"),
    "schemes": ("QuodSchemes", "QuodSchemesTests"),
}

# What the file of a text of the language ends with, and the name of the module of its data, which
# `just data` writes beside it.
TEXT_SUFFIX = ".quod"
DATA_MODULE = "Datum.lean"


def tracked(*endings: str) -> list[Path]:
    """The files whose paths end so and that git tracks or would track: an ignored file is none of
    the repository."""
    listing = subprocess.run(
        ("git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--",
         *(f"*{ending}" for ending in endings)),
        cwd=ROOT, check=True, capture_output=True).stdout
    paths = [ROOT / os.fsdecode(name) for name in listing.split(b"\0") if name]
    return sorted(path for path in paths if path.is_file())


def lean_sources() -> list[Path]:
    """The sources in Lean."""
    return tracked(".lean")


def texts() -> list[Path]:
    """The texts of the language, each by its path from the root."""
    return [path.relative_to(ROOT) for path in tracked(TEXT_SUFFIX)]


# ------------------------------------------------------------------------- the pieces of a source

# What a piece begins with, after the blanks before it. A digit is a sign, as is each character that
# begins nothing longer. The most frequent signs stand first, which is quicker.
BEGINNING = re.compile(
    r"[ \t\r\n]*+(?:(?P<sign>[(),:.=\[\]⟨⟩+*0-9<>|;@])|(?P<word>[^\W\d][\w'?!]*)"
    r"|(?P<line>--[^\n]*)|(?P<block>/-)|(?P<string>\")|(?P<character>')|(?P<name>``?)"
    r"|(?P<command>\#)|(?P<escaped>«[^»]*»?)|(?P<brace>[{}])|(?P<other>.))", re.S)
# A part of a name, and the marks of a comment.
PART = re.compile(r"[^\W\d][\w'?!]*|«[^»]*»?")
MARK = re.compile(r"/-|-/")
# A string after its first mark; a raw one after the `r`, up to its first mark; and an interpolated
# one up to its end or to the brace before the next term in it.
STRING = re.compile(r'(?:[^"\\]+|\\.?)*"?', re.S)
RAW = re.compile(r'(#*)"')
TO_A_TERM = re.compile(r'(?:[^"\\{]+|\\.?)*(["{]?)', re.S)
CHARACTER = re.compile(
    r"'(?:\\(?:[ntr\"'\\]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^'\\\n])'")

# The prefixes of an interpolated string, and the macros of the toolchain whose string is
# interpolated without a prefix. A string after any other word is plain: read as interpolated, a
# brace in it would open a term that the source does not have, and the rest of the file would be
# read out of step.
INTERPOLATED = frozenset({"s!", "m!", "f!"})
INTERPOLATING = frozenset({
    "throwError", "println!", "reportIssue!", "reportDbgIssue!", "reportEMatchIssue!"})
# The macros with a term, and those with a class in brackets, between the word and the string.
INTERPOLATING_AFTER_A_TERM = frozenset({"throwErrorAt"})
INTERPOLATING_AFTER_A_CLASS = frozenset({"trace", "trace_goal"})
# How many pieces of code before a string are looked at for such a word.
LOOKED_AT = 13

# The kinds of what is no code: a comment up to the end of its line, one between marks, and the rest
# of an interpolated string after a term in it. The kinds of code are said at `Token`.
NO_CODE = frozenset({"LINE", "BLOCK", "REST"})

# A kind, and the places in the text at which the piece begins and ends.
Piece = tuple[str, int, int]


def begins_name(char: str) -> bool:
    return char == "_" or char.isalpha()


def is_interpolated(text: str, code: deque[Piece]) -> bool:
    """Whether a string with no prefix is interpolated, by the pieces of code before it."""
    if not code:
        return False
    before = [text[start:end] for _, start, end in code]
    if code[-1][0] == "IDENT" and (
            before[-1] in INTERPOLATING
            or len(before) > 1 and before[-2] in INTERPOLATING_AFTER_A_TERM):
        return True
    if before[-1] != "]" or "[" not in before:
        return False
    opened = len(before) - 1 - before[::-1].index("[")
    return opened > 0 and before[opened - 1] in INTERPOLATING_AFTER_A_CLASS


def pieces(text: str) -> Iterator[Piece]:
    """What a source of Lean is made of beside blanks, in its order. A comment or a literal with no
    end ends with the text."""
    size, end = len(text), 0
    code: deque[Piece] = deque(maxlen=LOOKED_AT)
    # The braces that are open in the term around this place, and in each one around that.
    braces: list[int] = []

    def after(pattern: re.Pattern[str], at: int) -> int:
        """Where what a pattern finds at a place ends, and the place itself where it finds none."""
        found = pattern.match(text, at)
        return found.end() if found else at

    def after_part(at: int) -> int:
        """Where the part of a name at a place ends, and the place itself where none begins."""
        named = at < size and (text[at] == "«" or begins_name(text[at]))
        return after(PART, at) if named else at

    def to_a_term(at: int) -> int:
        """Where an interpolated string ends that goes on at a place, or a term in it begins."""
        found = TO_A_TERM.match(text, at)
        if found and found[1] == "{":
            braces.append(1)
        return found.end() if found else at

    while found := BEGINNING.match(text, end):
        case = found.lastgroup or "other"
        start, end = found.span(case)
        kind = "PUNCT"
        if case == "sign":
            pass
        elif case == "word":
            if not begins_name(text[start]):  # A numeral that is no digit, such as `²`.
                end = start + 1
            else:
                kind = "IDENT"
                if end < size and text[end] in '"#':
                    word = text[start:end]
                    if word in INTERPOLATED and text[end] == '"':
                        kind, end = "LIT", to_a_term(end + 1)
                    elif word == "r" and (mark := RAW.match(text, end)):
                        close = text.find('"' + mark[1], mark.end())
                        kind, end = "LIT", size if close < 0 else close + 1 + len(mark[1])
        elif case == "line":
            yield "LINE", start, end
            continue
        elif case == "block":
            # Lean takes one character after `/-` before it looks for the end, so `/-/` and `/--/`
            # open a comment and do not close it.
            depth, end = 1, min(start + 3, size)
            while depth and (mark := MARK.search(text, end)):
                depth += 1 if mark[0] == "/-" else -1
                end = mark.end()
            if depth:
                end = size
            yield "BLOCK", start, end
            continue
        elif case == "string":
            kind = "LIT"
            end = to_a_term(end) if is_interpolated(text, code) else after(STRING, end)
        elif case == "character":
            # The mark in `x'` is of the name.
            if (close := after(CHARACTER, start)) > start:
                kind, end = "LIT", close
        elif case == "name":
            # A mark before anything but a name begins a quotation of syntax.
            if (close := after_part(end)) > end:
                kind, end = "NAME_LIT", close
                while text[end:end + 1] == "." and (close := after_part(end + 1)) > end + 1:
                    end = close
            else:
                end = start + 1
        elif case == "command":
            if end < size and begins_name(text[end]):
                kind, end = "CMD", after(PART, end)
        elif case == "escaped":
            kind = "IDENT"
        elif case == "brace" and braces:
            braces[-1] += 1 if text[start] == "{" else -1
            if not braces[-1]:
                braces.pop()
                end = to_a_term(end)
                yield "REST", start, end
                continue
        piece = kind, start, end
        code.append(piece)
        yield piece


# ------------------------------------------------------------------------- what is read of a source

class Token(NamedTuple):
    """A piece of code as the source writes it, with its line, the first of which is 1, and its
    place in the line, the first of which is 0. Its kind is "IDENT", a name or a keyword; "CMD", a
    command that begins with `#`; "NAME_LIT", a name after a backtick; "LIT", a string or a
    character, of an interpolated string what stands before the first term in it; or "PUNCT", one
    character of anything else, a digit too."""

    kind: str
    text: str
    line: int
    col: int


def tokens(text: str) -> Iterator[Token]:
    """The code of a source, each piece read when it is asked for."""
    line, first, following = 1, 0, text.find("\n") + 1
    for kind, start, end in pieces(text):
        while 0 < following <= start:
            line, first, following = line + 1, following, text.find("\n", following) + 1
        if kind not in NO_CODE:
            yield Token(kind, text[start:end], line, start - first)


def tokenize(text: str) -> list[Token]:
    """The code of a source."""
    return list(tokens(text))


class Import(NamedTuple):
    """A module that a source imports, whether the source opens it (`import all`), and whether it
    imports it in public, so that what imports the source sees it too."""

    module: str
    opened: bool = False
    public: bool = False


def header(text: str) -> tuple[list[str], list[Import]]:
    """The words before the imports of a source, which are `module` and `prelude`, and its imports.
    The source is read up to its first command. Lean has no import that is written `private`; one is
    read all the same, and so is what follows it."""
    rest = tokens(text)
    nothing = Token("", "", 0, 0)
    token = next(rest, nothing)
    words = []
    for word in ("module", "prelude"):
        if token.text == word:
            words.append(word)
            token = next(rest, nothing)
    imports = []
    while True:
        modifiers = set()
        while token.text in ("public", "private", "meta"):
            modifiers.add(token.text)
            token = next(rest, nothing)
        if token.text != "import":
            return words, imports
        token = next(rest, nothing)
        if opened := token.text == "all":
            token = next(rest, nothing)
        # A name with its full stops, on one line.
        name, line = "", token.line
        while token.line == line and (
                token.text == "." if name and name[-1] != "." else token.kind == "IDENT"):
            name += token.text
            token = next(rest, nothing)
        if name:
            imports.append(Import(name, opened, "public" in modifiers))


def without_comments(text: str) -> str:
    """The text of a source with a blank for each comment between marks, with no other comment, and
    with each string on one line."""
    kept, at = [], 0
    for kind, start, end in pieces(text):
        if kind in ("LINE", "BLOCK", "REST", "LIT"):
            kept.append(text[at:start])
            if kind != "LINE":
                kept.append(" " if kind == "BLOCK" else text[start:end].replace("\n", "\0"))
            at = end
    return "".join([*kept, text[at:]])


def in_code(pattern: str, text: str) -> list[re.Match[str]]:
    """What a pattern finds in a source where the word that it calls `word` is code, and is in no
    comment and no string."""
    matches = list(re.finditer(pattern, text))
    # Without a match the source need not be read.
    code = {start for kind, start, _ in pieces(text) if kind not in NO_CODE} if matches else set()
    return [found for found in matches if found.start("word") in code]
