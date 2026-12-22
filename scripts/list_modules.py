#!/usr/bin/env python3
"""Print every Lean module with the first line of its module text, by folder.

The text at the head of a module says what the module holds, and this list is read from it, so
no page keeps a second record. The folders are the libraries and their tests, those of the
table `SOURCE_FOLDERS` of `check_layers`. A module with no text at its head is printed with
that said.
"""

from __future__ import annotations

from itertools import groupby
from pathlib import Path
import re

from check_layers import SOURCE_FOLDERS
from check_lean_hygiene import ROOT

# What may stand before a module's text: the header, the imports, comments of a line and blank
# lines.
HEAD_RE = re.compile(r"(module|prelude|((public|meta)\s+)*import\s.*|--.*)?\s*$")

NO_TEXT = "(no module text)"


def first_line(source: str) -> str:
    """The first line of the text at a module's head, with no mark of a heading or a comment."""
    lines = iter(source.splitlines())
    for line in lines:
        if HEAD_RE.match(line):
            continue
        if not line.startswith("/-!"):
            return NO_TEXT
        text = line.removeprefix("/-!")
        while not text.strip(" #"):
            following = next(lines, None)
            if following is None:
                return NO_TEXT
            text = following
        return text.split("-/")[0].strip(" #") or NO_TEXT
    return NO_TEXT


def main() -> None:
    first = True
    for base, roots in SOURCE_FOLDERS.items():
        for root in roots:
            files = sorted((ROOT / base / root).rglob("*.lean"),
                           key=lambda path: (path.parent.parts, path.name))
            for folder, members in groupby(files, key=lambda path: path.parent):
                if not first:
                    print()
                first = False
                print(f"{folder.relative_to(ROOT).as_posix()}/")
                for path in members:
                    module = ".".join(path.relative_to(ROOT / base).with_suffix("").parts)
                    print(f"  {module}: {first_line(path.read_text(encoding='utf-8'))}")


if __name__ == "__main__":
    main()
