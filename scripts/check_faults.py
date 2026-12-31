#!/usr/bin/env python3
"""Check that each fault of a list is refused, and by the check that is to refuse it.

    python3 scripts/check_faults.py [--list FILE] [PART ...]

A fault is a mistake that a protocol, a proof or a program is known to have had, made here at one
place: in a text, in a module of Lean or in a source of the native side. The list is a file of TOML,
`scripts/known_faults.toml` where none is named, with a table for each fault:

    [[fault]]
    name = "a goal leaves out what the commitment loses"
    known = "where a fault of this kind was found, or is described"
    file = "schemes/QuodSchemes/OpenedEntry/opened_entry.quod"
    old = "lines * guess + hashes * (3 * hashes + roots) * collision"
    new = "lines * guess"
    check = "just instance {file} Entry - {folder}"
    code = 1
    shows = "a theorem is lost"
    says = "incomplete: no theorem of the library publishes soundness"

- `new` is put for `old`, which is to stand in `file` once. Where `old` has `…`, the parts between
  these follow each other in the file, with anything between them, and `new` has as many.
- `mistake` stands for these two where `file` is a source of the native side. It is the name of a
  mistake that `check_native_tests.py` seeds in this file, and the two texts are those of it.
- `check` is a command, split into words as a shell does it and run by no shell.
- `says` is a line that the check writes then, or a part of one. So a check that fails for another
  reason is not taken for one that refuses the fault. The whole line is printed beside the fault,
  with the words in braces for the paths that they stand for.
- `code` is the code that the check ends with then. Where it is left out, each code but 0 will do.
- `shows` is what the refusal shows: `the text is refused`, where no instance is made of it; `a
  theorem is lost`, where no theorem says of the instance what the goal says, or where a proof does
  not check; or `the program is not Lean's`, where a test compares the two.

The repository is not copied. Of a text and of a module of Lean one changed file is written, to a
folder for temporary files, and the check is run at the root of the repository, with this file for
`{file}` and a path at which nothing is for `{folder}`: `just instance` runs a text so, and
`lake lean` checks a module so against what is built. The sources of the native side are copied, and
the check is run in the copy. The faults there are made in one copy one after the other, beside one
target folder of Cargo, so each check builds what its fault is in and what rests on that.

Each check is run on the file with nothing changed too. There it is to end with 0, and not to say
what it says of a fault. Words after the list are parts of names: of the faults, only those with
such a part are tried. A part that is in no name is an error. Where the keyboard, `kill` or a
terminal that is closed ends this program, it ends the check first.
"""

from __future__ import annotations

import argparse
from collections.abc import Callable, Generator, Iterator
from contextlib import AbstractContextManager, contextmanager
from dataclasses import dataclass
import os
from pathlib import Path
import shlex
import signal
import subprocess
from tempfile import TemporaryDirectory
import tomllib
from typing import Any

# A fault of the native side is made as a mistake is seeded there, in a copy of the same form.
from check_native_tests import ERAT, MISTAKES, changed, lay
from run_path import stop_by_signals
from sources import ROOT

LIST = ROOT / "scripts" / "known_faults.toml"
# The one copy of the native side, with what is built of it.
COPY = Path(os.environ.get("CARGO_TARGET_DIR", ERAT / "target")).resolve() / "faults"
# What one check may take, in seconds: more than any does that builds what it asks.
SECONDS = 1800
SHOWS = ("the text is refused", "a theorem is lost", "the program is not Lean's")


@dataclass(frozen=True)
class Fault:
    name: str
    known: str
    file: str
    old: str
    new: str
    check: str
    shows: str
    says: str
    code: int | None = None


@dataclass(frozen=True)
class Place:
    """Where a check is run, what its words in braces are, and what it is given beside them."""
    folder: Path
    words: dict[str, str]
    given: dict[str, str]


class NoList(Exception):
    """What keeps a file from being a list of faults."""


# A check that has been run: its code, or none where it took too long, and what it wrote.
Ran = tuple[int | None, str]
# Whether a fault is refused as it is to be, and what the check says of it or why it is not.
Result = tuple[bool, str]
# A file with a fault, or with none, for as long as it is needed.
Places = Callable[[str, Fault | None], AbstractContextManager[Place]]


def with_texts(given: dict[str, Any], what: str) -> dict[str, Any]:
    """The words of a fault with the two texts of the mistake that it names, if it names one."""
    if "mistake" not in given:
        return given
    name, file = given["mistake"], given.get("file", "")
    if "old" in given or "new" in given:
        raise NoList(f"{what} has `mistake` beside `old` or `new`")
    for seeded, old, new in MISTAKES.get(file.removeprefix("erat/"), ()):
        if seeded == name:
            return {word: value for word, value in given.items() if word != "mistake"} | {
                "old": old, "new": new}
    raise NoList(f"{what} names the mistake {name!r}, and none of this name is seeded in {file!r}")


def read_list(text: str) -> list[Fault]:
    """The faults of a list."""
    words = {name: int if name == "code" else str for name in Fault.__dataclass_fields__}
    try:
        read = tomllib.loads(text)
    except tomllib.TOMLDecodeError as error:
        raise NoList(str(error)) from None
    if read.keys() != {"fault"} or not isinstance(read["fault"], list):
        raise NoList("the list is to have tables `fault` and nothing else")
    faults = []
    for number, given in enumerate(read["fault"], 1):
        what = f"fault {number}"
        if not isinstance(given, dict):
            raise NoList(f"{what} is no table")
        for word, value in given.items():
            if word not in words and word != "mistake":
                raise NoList(f"{what} has `{word}`, which is no word of it")
            if type(value) is not words.get(word, str):
                raise NoList(f"{what}: `{word}` is no {words.get(word, str).__name__}")
        given = with_texts(given, what)
        for word in words:
            # A fault can be that something is left out.
            if word != "code" and word not in given or not given.get(word, "") and word not in (
                    "code", "new"):
                raise NoList(f"{what} has no `{word}`")
        if given["shows"] not in SHOWS:
            raise NoList(f"{what} shows {given['shows']!r}, and is to show one of {SHOWS}")
        try:
            shlex.split(given["check"])
        except ValueError as error:
            raise NoList(f"{what}: `check` is no command: {error}") from None
        faults.append(Fault(**given))
    names = [fault.name for fault in faults]
    for name in names:
        if names.count(name) > 1:
            raise NoList(f"two faults have the name {name!r}")
    return faults


@contextmanager
def in_the_repository(file: str, fault: Fault | None) -> Generator[Place]:
    """A file of the repository with a fault, or with none. A place that is not there, or is there
    more than once, is a `ValueError`."""
    if (ROOT / file).is_relative_to(ERAT):
        name = (ROOT / file).relative_to(ERAT).as_posix()
        lay(COPY, None if fault is None else (fault.name, name, fault.old, fault.new))
        yield Place(COPY / "erat", {}, {
            "CARGO_TARGET_DIR": str(COPY / "target"), "CARGO_PROFILE_DEV_DEBUG": "0"})
        return
    with TemporaryDirectory() as name:
        text = (ROOT / file).read_text(encoding="utf-8")
        copy = Path(name, Path(file).name)
        copy.write_text(changed(text, fault.old, fault.new) if fault else text, encoding="utf-8")
        yield Place(ROOT, {"file": str(copy), "folder": str(Path(name, "folder"))}, {})


def run(check: str, place: Place, seconds: float) -> Ran:
    """Run a check at a place, and end all that it started where it takes too long. In what it wrote
    the words in braces stand for their paths."""
    words = shlex.split(check)
    for name, value in place.words.items():
        words = [word.replace(f"{{{name}}}", value) for word in words]

    def shown(said: str) -> str:
        for name, value in place.words.items():
            said = said.replace(value, f"{{{name}}}")
        return said
    try:
        with subprocess.Popen(
                words, cwd=place.folder, env={**os.environ, **place.given},
                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, errors="replace", start_new_session=True) as running:
            try:
                said, _ = running.communicate(timeout=seconds)
                return running.returncode, shown(said)
            except BaseException as error:
                os.killpg(running.pid, signal.SIGKILL)
                if not isinstance(error, subprocess.TimeoutExpired):
                    raise
                return None, shown(running.communicate()[0])
    except OSError as error:
        return 127, str(error)


def ended(ran: Ran) -> str:
    """How a check has ended, and the end of what it wrote."""
    code, said = ran
    how = "is not done in time" if code is None else f"ends with {code}"
    return how + "".join(f"\n    {line}" for line in said.strip().splitlines()[-12:])


def line_of(fault: Fault, said: str) -> str | None:
    """The first line with what the check is to say of the fault, or none."""
    return next((line.strip() for line in said.splitlines() if fault.says in line), None)


def refused(fault: Fault, ran: Ran) -> Result:
    """Whether a check that was run on a fault refuses it as it is to."""
    code, said = ran
    if code == 0:
        return False, "the check passes"
    if code is None or fault.code is not None and code != fault.code:
        return False, f"the check {ended(ran)}"
    line = line_of(fault, said)
    if line is None:
        return False, f"the check does not say `{fault.says}`, and {ended(ran)}"
    return True, f"`{fault.check}` says `{line}`"


def not_passed(faults: list[Fault], ran: Ran) -> str | None:
    """Why a check that was run with nothing changed does not pass, or none where it does. These
    are the faults that name it."""
    code, said = ran
    if code != 0:
        return f"with nothing changed the check {ended(ran)}"
    for fault in faults:
        if line_of(fault, said) is not None:
            return f"with nothing changed the check says `{fault.says}` too"
    return None


def tried(faults: list[Fault], places: Places, seconds: float) -> Iterator[tuple[Fault, Result]]:
    """Each fault with whether it is refused as it is to be. They are tried file by file and check
    by check, in the order of the list."""
    for file, check in dict.fromkeys((fault.file, fault.check) for fault in faults):
        those = [fault for fault in faults if (fault.file, fault.check) == (file, check)]
        try:
            with places(file, None) as place:
                wrong = not_passed(those, run(check, place, seconds))
        except FileNotFoundError:
            wrong = f"there is no file {file}"
        for fault in those:
            if wrong:
                yield fault, (False, wrong)
                continue
            try:
                with places(file, fault) as place:
                    result = refused(fault, run(check, place, seconds))
            except ValueError as error:
                result = False, str(error)
            yield fault, result


# What this program is tried on: a file of one line, and a check that takes this line alone. A fault
# has with it whether it is refused as it is to be, and what is said.
OWN_LINE = "take none"
OWN_CHECK = f"sh -c \"grep -qx '{OWN_LINE}' {{file}} || {{ echo it takes some >&2; exit 7; }}\""
OWN_CASES: tuple[tuple[Fault, bool, str], ...] = tuple(
    (Fault("a fault", "nowhere", file, old, new, check, SHOWS[0], says, code), right, what)
    for file, old, new, check, says, code, right, what in (
        ("rule", "none", "some", OWN_CHECK, "takes", None, True, "says `it takes some`"),
        ("rule", "none", "some", OWN_CHECK, "takes", 7, True, "says `it takes some`"),
        ("rule", "none", "", OWN_CHECK, "takes", None, True, "says `it takes some`"),
        ("rule", "ta…no", "gi…so", "sh -c 'cat {file}; grep -q none {file}'", "gike", None, True,
         "says `gike sone`"),
        ("rule", "none", "some", "sh -c 'grep -q none {file} || { echo at {file}:1; exit 7; }'",
         "at {file}:1", None, True, "says `at {file}:1`"),
        ("rule", "none", "some", OWN_CHECK, "takes", 3, False, "the check ends with 7"),
        ("rule", "none", "some", OWN_CHECK, "gives", None, False, "does not say `gives`"),
        ("rule", "none", "none", OWN_CHECK, "takes", None, False, "the check passes"),
        ("rule", "all", "some", OWN_CHECK, "takes", None, False, "its place is 0 times"),
        ("rule", "e", "a", OWN_CHECK, "takes", None, False, "its place is 2 times"),
        ("rules", "none", "some", OWN_CHECK, "takes", None, False, "there is no file rules"),
        ("rule", "none", "some", "sh -c 'echo it takes; exit 7'", "takes", None, False,
         "with nothing changed the check ends with 7"),
        ("rule", "none", "some", "sh -c 'cat {file}; grep -q none {file}'", "take", None, False,
         "with nothing changed the check says `take` too"),
        ("rule", "none", "some", "sh -c 'grep -q none {file} || { echo it takes; sleep 9; }'",
         "takes", None, False, "the check is not done in time"),
        ("rule", "none", "some", "no-such-program", "no-such", None, False,
         "with nothing changed the check ends with 127"),
    ))
OWN_FAULT = ("[[fault]]\nname = 'a'\nknown = 'b'\nfile = 'c'\nold = 'd'\nnew = ''\ncheck = 'e'\n"
             f"shows = '{SHOWS[0]}'\n")
OWN_LISTS = (
    ("[[fault]", "Expected"),
    ("", "to have tables `fault`"),
    ("[[faults]]", "to have tables `fault`"),
    ("fault = [1]", "fault 1 is no table"),
    ("[[fault]]\nname = 1", "`name` is no str"),
    ("[[fault]]\nlist = 1", "`list`, which is no word"),
    (OWN_FAULT, "has no `says`"),
    (f"{OWN_FAULT}says = ''", "has no `says`"),
    (OWN_FAULT.replace("new = ''\n", "says = 'f'\n"), "has no `new`"),
    (OWN_FAULT.replace(SHOWS[0], "none") + "says = 'f'", "shows 'none', and is to show one of"),
    (OWN_FAULT.replace("'e'", '"it\'s"') + "says = 'f'", "`check` is no command"),
    (2 * f"{OWN_FAULT}says = 'f'\n", "two faults have the name 'a'"),
    (f"{OWN_FAULT}says = 'f'\nmistake = 'g'", "has `mistake` beside `old` or `new`"),
    ("[[fault]]\nfile = 'erat/run/src/none.rs'\nmistake = 'g'",
     "names the mistake 'g', and none of this name"),
    ("[[fault]]\nmistake = 1", "`mistake` is no str"),
)


@contextmanager
def in_a_folder(file: str, fault: Fault | None) -> Generator[Place]:
    """The one file that this program is tried on, as `in_the_repository` gives a file there."""
    if file != "rule":
        raise FileNotFoundError(file)
    with TemporaryDirectory() as folder:
        copy = Path(folder, file)
        copy.write_text(changed(OWN_LINE, fault.old, fault.new) if fault else OWN_LINE)
        yield Place(Path(folder), {"file": str(copy)}, {})


def own_cases() -> list[str]:
    """What is wrong with this program: each of its own cases that gives another result."""
    wrong = []
    for fault, right, what in OWN_CASES:
        ((_, (found, said)),) = tried([fault], in_a_folder, seconds=1)
        if found != right or what not in said:
            wrong.append(f"{fault}: {found}, {said}; it is to be {right}, {what}")
    for text, why in OWN_LISTS:
        try:
            read_list(text)
        except NoList as error:
            if why not in str(error):
                wrong.append(f"the list {text!r}: {error}, and it is to say {why}")
        else:
            wrong.append(f"the list {text!r} is taken")
    return wrong


def main() -> int:
    stop_by_signals()
    parser = argparse.ArgumentParser(description="Try the known faults of a list.")
    parser.add_argument("--list", type=Path, default=LIST, metavar="FILE")
    parser.add_argument("parts", nargs="*", metavar="PART")
    given = parser.parse_args()
    if wrong := own_cases():
        raise SystemExit("\n".join(("error: this program does not do what it is to do", *wrong)))
    try:
        faults = read_list(given.list.read_text(encoding="utf-8"))
    except NoList as error:
        raise SystemExit(f"error: {given.list}: {error}") from None
    for part in given.parts:
        if not any(part in fault.name for fault in faults):
            raise SystemExit(f"error: no fault has {part!r} in its name")
    if given.parts:
        faults = [fault for fault in faults if any(part in fault.name for part in given.parts)]
    missed = 0
    for fault, (right, what) in tried(faults, in_the_repository, SECONDS):
        missed += not right
        found = f"{fault.shows}: {what}" if right else what
        print(f"{'ok   ' if right else 'WRONG'} {fault.name}: {found}", flush=True)
    print(f"known faults: {len(faults)}, {missed} not refused as they are to be")
    return 1 if missed else 0


if __name__ == "__main__":
    raise SystemExit(main())
