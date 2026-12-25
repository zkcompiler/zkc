#!/usr/bin/env python3
"""Check that the tests of the native side find a wrong reader, interpreter or hash rule.

A mistake is seeded: a copy of the workspace `erat/` is changed at one place, and its tests are
to fail. Of the reader the mistakes are the ones that no program written back would show, two tags
of one table exchanged or two neighbouring fields of one type, and mistakes in the reader itself.
Of the interpreter each takes one point of the meaning for another: an order, a scope, an edge or
an end; and of the rule each leaves one part out of a hash's input or takes a name that is not
known. They stand in `native_mistakes.py`. A mistake whose place is not in the sources, one that does not compile and one that no test finds fail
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

from native_mistakes import EXCHANGED, INTERPRETER, Mistake, READER, RULE

ERAT = Path(__file__).resolve().parent.parent / "erat"
WORK = Path(os.environ.get("CARGO_TARGET_DIR", ERAT / "target")).resolve() / "mistakes"
WORKERS = 8
# The tests of each package by the time they take: the next is run where the ones before it find
# nothing. A mistake in one package is looked for by the tests of that package and of those that
# rest on it, its own first.
TESTS = {
    "code": (("erat-code", "agreement"), ("erat-code", "limits"), ("erat-code", "damage")),
    "run": (("erat-run", "agreement"), ("erat-run", "limits"), ("erat", "agreement")),
    "tool": (("erat", "agreement"), ("erat", "refusals")),
}
# The tests that a copy with no change passes: all of them.
EVERY_TEST = tuple(dict.fromkeys(test for tests in TESTS.values() for test in tests))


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
            found.append((what, "code/src/code.rs", text, changed))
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
            found.append((what, "code/src/code.rs", text, changed))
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
        source = folder / "erat" / name
        try:
            text = changed(source.read_text(encoding="utf-8"), old, new)
            source.write_text(text, encoding="utf-8")
        except ValueError as error:
            return False, str(error)
    tests = EVERY_TEST if mistake is None else TESTS[mistake[1].split("/")[0]]
    packages = dict.fromkeys(package for package, _ in tests)
    built = cargo(folder, "--no-run", *(word for one in packages for word in ("--package", one)))
    if built.returncode:
        return False, "does not compile:\n" + built.stderr[-1500:]
    for package, test in tests:
        ran = cargo(folder, "--package", package, "--test", test)
        if ran.returncode:
            failed = sorted(re.findall(r"^test (\w+) \.\.\. FAILED", ran.stdout, re.M))
            return mistake is not None, ", ".join(failed) or f"{test} ends with no result"
    return mistake is None, "no test fails"


def main() -> int:
    mistakes: list[Mistake] = [*EXCHANGED[1:], *READER, *INTERPRETER, *RULE]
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
