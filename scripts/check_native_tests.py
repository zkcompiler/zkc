#!/usr/bin/env python3
"""Check that the tests of the native side find a wrong reader, interpreter, digest, rule or tool.

A mistake is seeded: a copy of the workspace `erat/` is changed at one place, and its tests are
to fail. The mistakes stand in `native_mistakes.py` and `native_tool_mistakes.py`. One whose place
is not in the source, or is there more than once, one that does not compile and one that no test
finds fail this check; so does the copy with no change, if a test fails on it, in a folder of its
own or in one in which a copy with a mistake was tested before it.

With `--every`, each two neighbouring tags of each table of the canonical bytes and each two
neighbouring parts of one type are exchanged as well. Other arguments are parts of names: of the
mistakes, only those with such a part are tried.

The copies and what is built from them lie in the target directory of Cargo. So does the name of the
test that found each mistake, which is run first and alone the next time. Where it does not fail,
the tests are run as if nothing were known. One that is known so is run alone on the copy with no
change too, where it is to pass.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from functools import cache
import json
import os
from pathlib import Path
from queue import SimpleQueue
import re
import shutil
import signal
import subprocess
import sys

import native_mistakes
import native_tool_mistakes

ERAT = Path(__file__).resolve().parent.parent / "erat"
WORK = Path(os.environ.get("CARGO_TARGET_DIR", ERAT / "target")).resolve() / "mistakes"
# Which test found each mistake.
FOUND = WORK / "found.json"
WORKERS = 8
# What a run of tests may take: more memory, in KiB, and more time than any does with no mistake.
MEMORY = 4 << 20
SECONDS = 300
MISTAKES = native_mistakes.MISTAKES | native_tool_mistakes.MISTAKES
if native_mistakes.MISTAKES.keys() & native_tool_mistakes.MISTAKES.keys():
    raise SystemExit("native tests: a source has mistakes in both files")
# What a mistake is, its source, the text there and the text that is put for it.
Mistake = tuple[str, str, str, str]
# The package of some tests, their file and, of one that is run alone, its name.
Test = tuple[str, ...]
# The tests of the sources whose paths begin so, by the time they take: the next is run where the
# ones before it find nothing. A mistake in one package is looked for by the tests of that package
# and of those that rest on it, its own first; one in the digest, which no other source of the
# package uses, by the test of the digest alone, and one in the words of a refusal by the test of
# the outcomes alone.
TESTS = {
    "code/": (("erat-code", "agreement"), ("erat-code", "limits"), ("erat-code", "damage"),
              ("erat", "digest"), ("erat", "instance")),
    "code/src/record.rs": (("erat-code", "agreement"), ("erat-code", "limits"),
                           ("erat-code", "damage"), ("erat", "closing"), ("erat", "command")),
    "run/": (("erat-run", "sequences"), ("erat-run", "strings"), ("erat-run", "agreement"),
             ("erat-run", "limits"), ("erat-run", "elements"), ("erat-run", "units"),
             ("erat-run", "faults"), ("erat-run", "digests"), ("erat-run", "depth"),
             ("erat", "agreement"), ("erat", "refusals"), ("erat", "closing"),
             ("erat", "instance")),
    "tool/": (("erat", "kept"), ("erat", "closing"), ("erat", "refusals"), ("erat", "outcome"),
              ("erat", "sample"), ("erat", "digest"), ("erat", "command"), ("erat", "files"),
              ("erat", "agreement"), ("erat", "instance")),
    "run/src/end.rs": (("erat", "outcome"),),
    "by-hand/": (("erat", "by_hand"),),
    "tool/src/digest.rs": (("erat", "digest"), ("erat", "instance")),
}
# The sources that hold tables of canonical bytes.
TABLES = ("code/src/code.rs", "code/src/node.rs", "code/src/record.rs")
# The tests that a copy with no change passes: all of these. The tests of the releases are run on no
# copy, since they read a folder that stands beside the workspace.
EVERY_TEST = tuple(dict.fromkeys(test for tests in TESTS.values() for test in tests))


def every_exchange(name_of_source: str) -> list[Mistake]:
    """Each two neighbouring tags of a table, and each two neighbouring parts of one type."""
    source = (ERAT / name_of_source).read_text(encoding="utf-8")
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
            found.append((what, name_of_source, text, changed))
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
            found.append((what, name_of_source, text, changed))
    return found


def changed(source: str, old: str, new: str) -> str:
    """The source with the mistake. The parts of `old` between `…` follow each other in it, with
    anything between them."""
    pattern = r"(.*?)".join(re.escape(part) for part in old.split("…"))
    places = list(re.finditer(pattern, source, re.S))
    if len(places) != 1:
        raise ValueError(f"its place is {len(places)} times in the source")
    place, news = places[0], new.split("…")
    text = news[0] + "".join(
        between + part for between, part in zip(place.groups(), news[1:], strict=True))
    return source[:place.start()] + text + source[place.end():]


def cargo(folder: Path, *arguments: str, limited: bool = False) -> tuple[int | None, str, str]:
    """The exit code of `cargo test` in a copy with what it wrote; no code where it took too long.
    With a limit, what it runs has some memory and no more."""
    command = ["cargo", "test", "--locked", *arguments]
    if limited:
        command = ["sh", "-c", f'ulimit -v {MEMORY}; exec "$@"', "sh", *command]
    environment = dict(
        os.environ, CARGO_TARGET_DIR=str(folder / "target"), CARGO_PROFILE_DEV_DEBUG="0")
    ran = subprocess.Popen(
        command, cwd=folder / "erat", env=environment, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        out, errors = ran.communicate(timeout=SECONDS)
        return ran.returncode, out, errors
    except subprocess.TimeoutExpired:
        # The test that runs is a program of its own, in the group of this one.
        os.killpg(ran.pid, signal.SIGKILL)
        out, errors = ran.communicate()
        return None, out, errors


@cache
def workspace() -> dict[str, bytes]:
    """The files of the workspace by their paths in it, but for what Cargo builds."""
    found = {}
    for place, folders, names in os.walk(ERAT):
        folders[:] = [name for name in folders if name != "target"]
        for path in (Path(place, name) for name in names):
            found[path.relative_to(ERAT).as_posix()] = path.read_bytes()
    return found


def lay(folder: Path, mistake: Mistake | None) -> None:
    """Make the copy in a folder the workspace with a mistake, or with none. Only what differs is
    written, so that Cargo builds again what a mistake is in and what rests on that. A file gets
    the time at which it is written: with the time of its source, Cargo would take it as older
    than what was built in this folder before."""
    for name, content in workspace().items():
        if mistake is not None and name == mistake[1]:
            content = changed(content.decode(), mistake[2], mistake[3]).encode()
        copy = folder / "erat" / name
        if not copy.exists() or copy.read_bytes() != content:
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(content)


def tests_of(source: str) -> tuple[tuple[str, str], ...]:
    """The tests that look for a mistake in a source: those of the longest beginning of its path."""
    return TESTS[max((start for start in TESTS if source.startswith(start)), key=len)]


def found_before() -> dict[str, Test]:
    """What `FOUND` holds, and nothing where it is not there or not whole."""
    try:
        return {what: tuple(test) for what, test in json.loads(FOUND.read_bytes()).items()}
    except (OSError, ValueError):
        return {}


def key_of(mistake: Mistake) -> str:
    """What a mistake is known by from one time to the next."""
    return f"{mistake[1]}: {mistake[0]}"


def found_by(
        folder: Path, mistake: Mistake | None, known: dict[str, Test]) -> tuple[bool, str, Test]:
    """Whether the tests do what they should of a copy with a mistake, or with none, what they
    did, and which of them found the mistake. The one that is known for it is run first, alone."""
    try:
        lay(folder, mistake)
    except ValueError as error:
        return False, str(error), ()
    if mistake is None:
        # One of those that are known too: were a run of one test to fail by itself, each mistake
        # would be found.
        tried = [*EVERY_TEST, *[test for test in known.values() if test[:2] in EVERY_TEST][:1]]
    else:
        tests = tests_of(mistake[1])
        first = known.get(key_of(mistake), ())
        tried = [first, *tests] if first[:2] in tests else [*tests]
    for package, test, *name in tried:
        chosen = ("--package", package, "--test", test)
        code, _, errors = cargo(folder, "--no-run", *chosen)
        if code != 0:
            if name:
                continue
            return False, "does not compile:\n" + errors[-1500:], ()
        chosen += ("--", "--exact", *name) if name else ()
        code, out, _ = cargo(folder, *chosen, limited=True)
        if code != 0:
            failed = sorted(re.findall(r"^test (\w+) \.\.\. FAILED", out, re.M))
            how = f"{test} takes too long" if code is None else f"{test} ends with no result"
            return mistake is not None, ", ".join(failed) or how, (package, test, *failed[:1])
    return mistake is None, "no test fails", ()


def main() -> int:
    mistakes: list[Mistake] = [
        (what, name, old, new) for name, places in MISTAKES.items() for what, old, new in places]
    if "--every" in sys.argv[1:]:
        mistakes += [one for source in TABLES for one in every_exchange(source)]
    parts = [part for part in sys.argv[1:] if part != "--every"]
    if parts:
        mistakes = [
            one for one in mistakes if any(part in one[0] or part in one[1] for part in parts)]
    known = found_before()
    found = dict(known)
    folders: SimpleQueue[Path] = SimpleQueue()
    for number in range(WORKERS):
        folder = WORK / str(number)
        # What was built is kept, and the copy is laid from nothing.
        shutil.rmtree(folder / "erat", ignore_errors=True)
        folder.mkdir(parents=True, exist_ok=True)
        folders.put(folder)

    def work(tried: list[Mistake | None]) -> list[tuple[Mistake | None, bool, str, Test]]:
        """Try some copies one after the other in one folder."""
        folder = folders.get()
        try:
            return [(mistake, *found_by(folder, mistake, known)) for mistake in tried]
        finally:
            folders.put(folder)

    # In one folder: no change, a mistake, and no change again.
    again: list[Mistake | None] = [None, *mistakes[:1], None]
    work_of = [again, *([mistake] for mistake in mistakes[1:])]
    wrong = 0
    with ThreadPoolExecutor(WORKERS) as pool:
        for results in pool.map(work, work_of):
            for mistake, right, what, test in results:
                wrong += not right
                if mistake and len(test) == 3:
                    found[key_of(mistake)] = test
                name = mistake[0] if mistake else "no change"
                print(f"{'ok   ' if right else 'WRONG'} {name}: {what}")
    FOUND.write_text(json.dumps(found, indent=1, sort_keys=True), encoding="utf-8")
    print(f"native tests: {len(mistakes)} seeded mistakes, {wrong} results that should not be")
    return 1 if wrong else 0


if __name__ == "__main__":
    raise SystemExit(main())
