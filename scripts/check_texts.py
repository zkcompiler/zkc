#!/usr/bin/env python3
"""Check that the module of data beside each text was written from that text, with no build.

A text of the language is a file `NAME.quod`. The module of its data stands beside it as
`Datum.lean`, and `just data` writes it. A test of the kernel compares the module with what the text
gives. Lake builds that test again when the module changes, and not when the text alone does. So the
module holds the SHA-256 of the file (`fileDigest`), and this check computes it again.

Refused are a text with no module beside it, a module with the digest of another text or that names
another file, and a module with such a digest and no text beside it.

Each run also checks that damage is refused: a byte added to a text, another digit of a digest, a
module with no digest, and a module that names another file.
"""

from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent

SUFFIX = ".quod"
MODULE = "Datum.lean"

# The declaration of a digest as `Quod.Cli.Write` prints it.
DIGEST = re.compile(
    r"/-- The SHA-256 of the file `(?P<file>[^`]*)`\. -/\n"
    r"def fileDigest : Nat :=\s+0x(?P<digits>[0-9a-f]{64})\n")


def files() -> list[Path]:
    """The files that git tracks or would track, from the root."""
    listed = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--",
         f"*{SUFFIX}", "*.lean"], cwd=ROOT, check=True, capture_output=True).stdout
    names = {Path(name) for name in listed.decode().split("\0") if name}
    return sorted(name for name in names if (ROOT / name).is_file())


def problem(name: str, text: bytes, module: str | None) -> str | None:
    """Why the module beside a text of this name is not the module of its data."""
    if module is None:
        return f"there is no {MODULE} beside it"
    found = DIGEST.findall(module)
    if len(found) != 1:
        return f"the {MODULE} beside it has no digest of a text"
    file, digits = found[0]
    if file != name:
        return f"the {MODULE} beside it was written from {file}"
    if digits != sha256(text).hexdigest():
        return f"the {MODULE} beside it was written from another text"
    return None


def unrefused(name: str, text: bytes, module: str) -> list[str]:
    """The kinds of damage to a text and its module that are not refused."""
    digits = sha256(text).hexdigest()
    other = ("1" if digits[0] == "0" else "0") + digits[1:]
    damaged = {
        "a byte added to the text": (text + b"\n", module),
        "another digit of the digest": (text, module.replace(digits, other)),
        "a module with no digest": (text, module.replace("def fileDigest", "def digest")),
        "a module that names another file": (text, module.replace(f"`{name}`. -/", "`x`. -/")),
        "no module": (text, None),
    }
    return [kind for kind, (bytes_, source) in damaged.items()
            if problem(name, bytes_, source) is None]


def main() -> int:
    found = files()
    texts = [name for name in found if name.suffix == SUFFIX]
    errors = []
    for path in texts:
        beside = ROOT / path.parent / MODULE
        text = (ROOT / path).read_bytes()
        module = beside.read_text(encoding="utf-8") if beside.is_file() else None
        why = problem(path.name, text, module)
        if why is not None:
            errors.append(f"{path}: {why}")
        elif kinds := unrefused(path.name, text, module):
            errors.append(f"{path}: this check does not refuse {', '.join(kinds)}")
    for path in found:
        if path.name == MODULE and (match := DIGEST.search((ROOT / path).read_text("utf-8"))):
            if path.with_name(match["file"]) not in texts:
                errors.append(f"{path}: there is no text {match['file']} beside it")
    for error in errors:
        print(f"error: {error}", file=sys.stderr)
    if errors:
        print("`just data` writes the module of data beside each text.", file=sys.stderr)
        return 1
    print(f"texts: {len(texts)} with the module of its data beside it")
    return 0


if __name__ == "__main__":
    sys.exit(main())
