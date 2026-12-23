#!/usr/bin/env python3
"""Check that the tests of the native reader find a wrong reader.

A mistake is seeded: a copy of the workspace `erat/` is changed at one place, and its tests are
to fail. The mistakes are the ones that no program written back would show, two tags of one table
exchanged or two neighbouring fields of one type, and mistakes in the reader itself. A mistake
whose place is not in the sources, one that does not compile and one that no test finds fail
this check; so does the copy with no change, if a test fails on it, in a folder of its own or in
one in which a copy with a mistake was tested before it.

By default the exchanges are those that are listed here. With `--every`, each two neighbouring
tags of each table and each two neighbouring parts of one type are exchanged as well.

The copies and what is built from them lie in the target directory of Cargo.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
from queue import SimpleQueue
import re
import shutil
import subprocess
import sys

ERAT = Path(__file__).resolve().parent.parent / "erat"
WORK = Path(os.environ.get("CARGO_TARGET_DIR", ERAT / "target")).resolve() / "mistakes"
WORKERS = 6
# The tests by the time they take: the next is run where the ones before it find nothing.
TESTS = ("agreement", "limits", "damage")

Mistake = tuple[str, str, str, str]  # what it is, the source, the text there, the text put for it

# Two tags, or two neighbouring fields, of one shape: the bytes are written back as they were.
EXCHANGED: tuple[Mistake, ...] = (
    ("the tags of the exits", "code.rs", "0 Stop,|1 Reject,", "1 Stop,|0 Reject,"),
    ("the tags of a send and a receive", "code.rs", "0 Send,|1 Receive,", "1 Send,|0 Receive,"),
    ("the tags of a sum and a difference", "code.rs", "3 Add|4 Sub", "4 Add|3 Sub"),
    ("the tags of a tuple and a variant type", "code.rs", "6 Tuple { items: Vec<Ty> }|7 Variant",
     "7 Tuple { items: Vec<Ty> }|6 Variant"),
    ("the tags of the naturals and of bytes", "code.rs", "1 Nat,|3 Bytes,", "3 Nat,|1 Bytes,"),
    ("the fields `guarded` and `statement_only`", "code.rs", "guarded: bool,|statement_only: bool,",
     "statement_only: bool,|guarded: bool,"),
)
READER: tuple[Mistake, ...] = (
    ("a longer form of a natural is read", "bytes.rs", "digits.len() > 1 &&", "false &&"),
    ("a natural is cut to 63 bits", "bytes.rs", "BigUint::from_radix_le(&digits, 128)",
     "BigUint::from_radix_le(digits.get(..9).unwrap_or(&digits), 128)"),
    ("a natural is cut to 84 bits", "bytes.rs", "BigUint::from_radix_le(&digits, 128)",
     "BigUint::from_radix_le(digits.get(..12).unwrap_or(&digits), 128)"),
    ("a natural is cut to 126 bits", "bytes.rs", "BigUint::from_radix_le(&digits, 128)",
     "BigUint::from_radix_le(digits.get(..18).unwrap_or(&digits), 128)"),
    ("a natural is cut to 259 bits", "bytes.rs", "BigUint::from_radix_le(&digits, 128)",
     "BigUint::from_radix_le(digits.get(..37).unwrap_or(&digits), 128)"),
    ("a count above the bytes left is read", "bytes.rs", "*count <= self.left.len()",
     "*count > 0 || true"),
    ("a count of one above the bytes left is read", "bytes.rs", "*count <= self.left.len()",
     "*count <= self.left.len().saturating_add(1)"),
    ("a list takes room by its count", "bytes.rs",
     "let mut items = vec![];\n        for _ in 0..from.count()? {",
     "let count = from.count()?;\n        let mut items = Self::with_capacity(count);\n"
     "        for _ in 0..count {"),
    ("bytes that are left are not seen", "bytes.rs", "if from.left.is_empty()", "if true"),
    ("the version is not looked at", "bytes.rs", "if version != BigUint::from(VERSION)",
     "if false"),
    ("a version of a million or more is read", "bytes.rs", "if version != BigUint::from(VERSION)",
     "if version != BigUint::from(VERSION) && version < BigUint::from(1_000_000_u32)"),
    ("nesting has no limit", "bytes.rs", "if self.depth >= DEPTH", "if false"),
    ("nesting has a limit of one level more", "bytes.rs", "if self.depth >= DEPTH",
     "if self.depth > DEPTH"),
    ("nesting has half the limit", "bytes.rs", "if self.depth >= DEPTH",
     "if self.depth >= DEPTH / 2"),
    ("a level that was left still counts", "bytes.rs", "self.depth.saturating_sub(1)",
     "self.depth"),
    ("any tag but zero is true", "bytes.rs", "Ok(1) => Ok(true),\n            Ok(tag) =>",
     "Ok(1..) => Ok(true),\n            #[allow(unreachable_patterns)]\n            Ok(tag) =>"),
    ("a refusal names another kind", "code.rs", '"class of a type"', '"type"'),
    ("a natural is written up to its digit 12", "bytes.rs",
     "out.extend(digits.into_iter().map(|digit| digit | 128));",
     "out.extend(digits.into_iter().take(11).map(|digit| digit | 128));"),
    ("a count is written with one more", "bytes.rs", "write_count(self.0.len(), out)",
     "write_count(self.0.len().saturating_add(1), out)"),
)


def every_exchange(source: str) -> list[Mistake]:
    """Each two neighbouring tags of a table, and each two neighbouring parts of one type."""
    found: list[Mistake] = []
    for table in re.finditer(r"canonical! \{.*?\n\}\n", source, re.S):
        text = table[0]
        name = re.search(r"(?:enum|struct) (\w+)", text)
        assert name is not None
        cases = list(re.finditer(r"\n        (\d+) (\w+)", text))
        for first, second in zip(cases, cases[1:]):
            changed = (
                text[:first.start(1)] + second[1] + text[first.end(1):second.start(1)] + first[1]
                + text[second.end(1):])
            what = f"{name[1]}: the tags of {first[2]} and {second[2]}"
            found.append((what, "code.rs", text, changed))
        plain = re.sub(r"///[^\n]*", lambda note: " " * len(note[0]), text)
        parts = list(re.finditer(
            r"((?:r#)?\b[a-z]\w*): ([\w<>(), ]+?),?(?=\s*(?:(?:r#)?[a-z]\w*:|\}))", plain))
        for first, second in zip(parts, parts[1:]):
            between = plain[first.end():second.start()]
            if first[2] != second[2] or "{" in between or "}" in between:
                continue
            changed = (
                text[:first.start(1)] + second[1] + text[first.end(1):second.start(1)] + first[1]
                + text[second.end(1):])
            what = f"{name[1]}: the parts {first[1]} and {second[1]}"
            found.append((what, "code.rs", text, changed))
    return found


def changed(source: str, old: str, new: str) -> str:
    """The source with the mistake. The parts of `old` between `|` follow each other in it, with
    anything between them."""
    parts = old.split("|") if len(old) < 200 else [old]
    pattern = r"(.*?)".join(re.escape(part) for part in parts)
    places = list(re.finditer(pattern, source, re.S))
    if not places:
        raise ValueError("its place is not in the source")
    place = places[0]
    text = new
    if place.groups():
        news = new.split("|")
        text = news[0] + "".join(between + part for between, part in zip(place.groups(), news[1:]))
    return source[:place.start()] + text + source[place.end():]


def cargo(folder: Path, *arguments: str) -> subprocess.CompletedProcess[str]:
    environment = dict(os.environ, CARGO_TARGET_DIR=str(folder / "target"))
    return subprocess.run(
        ["cargo", "test", "--locked", *arguments], cwd=folder / "erat", env=environment,
        capture_output=True, text=True)


def found_by(folder: Path, mistake: Mistake | None) -> tuple[bool, str]:
    """Whether the tests do what they should of a copy with a mistake, or with none, and what
    they did."""
    shutil.rmtree(folder / "erat", ignore_errors=True)
    # A copy gets the time at which it is made. With the time of the source, Cargo would take it as
    # older than what was built in this folder of the copy before, and run that again.
    shutil.copytree(
        ERAT, folder / "erat", ignore=shutil.ignore_patterns("target"),
        copy_function=shutil.copyfile)
    if mistake is not None:
        _, name, old, new = mistake
        source = folder / "erat" / "code" / "src" / name
        try:
            text = changed(source.read_text(encoding="utf-8"), old, new)
            source.write_text(text, encoding="utf-8")
        except ValueError as error:
            return False, str(error)
    built = cargo(folder, "--no-run")
    if built.returncode:
        return False, "does not compile:\n" + built.stderr[-1500:]
    for test in TESTS:
        ran = cargo(folder, "--test", test)
        if ran.returncode:
            failed = sorted(re.findall(r"^test (\w+) \.\.\. FAILED", ran.stdout, re.M))
            return mistake is not None, ", ".join(failed) or f"{test} ends with no result"
    return mistake is None, "no test fails"


def main() -> int:
    mistakes: list[Mistake] = [*EXCHANGED[1:], *READER]
    if sys.argv[1:] == ["--every"]:
        mistakes += every_exchange((ERAT / "code" / "src" / "code.rs").read_text(encoding="utf-8"))
    folders: SimpleQueue[Path] = SimpleQueue()
    for number in range(WORKERS):
        folder = WORK / str(number)
        folder.mkdir(parents=True, exist_ok=True)
        folders.put(folder)

    def work(tried: list[Mistake | None]) -> list[tuple[Mistake | None, bool, str]]:
        """Try some copies one after the other in one folder."""
        folder = folders.get()
        try:
            return [(mistake, *found_by(folder, mistake)) for mistake in tried]
        finally:
            folders.put(folder)

    # In one folder: no change, a mistake, and no change again.
    again: list[Mistake | None] = [None, EXCHANGED[0], None]
    work_of = [again, *([mistake] for mistake in mistakes)]
    wrong = 0
    with ThreadPoolExecutor(WORKERS) as pool:
        for results in pool.map(work, work_of):
            for mistake, right, what in results:
                wrong += not right
                name = mistake[0] if mistake else "no change"
                print(f"{'ok   ' if right else 'WRONG'} {name}: {what}")
    print(f"native tests: {len(mistakes) + 1} seeded mistakes, {wrong} results that should not be")
    return 1 if wrong else 0


if __name__ == "__main__":
    raise SystemExit(main())
