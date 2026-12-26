#!/usr/bin/env python3
"""Run `just path` on the texts of the schemes and on others, and compare how each run ends.

    python3 scripts/check_path.py

Each of the four results is reached at the text of the repeated round, and the equal ratio over the
line is proved from its own. Two texts could be taken for the released one: that with a smaller
bound and that with another relation have the digests of its instance, and are incomplete. Three
native tools could be taken for `erat`: one takes every proof and spoils the one that it makes, one
rejects every proof, and one spoils its proof and then rejects it, as Lean does. The command fails
with each. The file of the witness is gone when the native tool verifies.

An error of a program is no result: the command fails where a build fails, where a program is not
found and where what it says is not written.

Texts other than the released ones, and these tools, are written to a folder for temporary files.
The folder that the command makes there is gone after each run, also after one that is interrupted,
and the work tree is as it was.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import os
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_lean_hygiene import ROOT
from run_path import COMMAND, RESULTS

ERAT = ROOT / "erat" / "target" / "debug" / "erat"
TEXT = ROOT / "schemes" / "QuodSchemes" / "RepeatedRound" / "repeated_round.quod"
RELEASED = ("2,255", "true", r'"\xc8\x01"')
THEOREMS = "QuodSchemes.RepeatedRound.Published."
NONE = "no theorem without a premise publishes"


def elements(*numbers: int) -> str:
    """The expression of the type `bytes` for elements of a field, each of 32 bytes. A string has a
    character of ASCII that is shown as itself, but for two."""
    written = b"".join(number.to_bytes(32, "little") for number in numbers)
    shown = set(range(0x20, 0x7f)) - set(b'"\\')
    return '"' + "".join(chr(byte) if byte in shown else f"\\x{byte:02x}" for byte in written) + '"'


RATIO = ROOT / "schemes" / "QuodSchemes" / "EqualRatioLine" / "equal_ratio_line.quod"
RELATED = ("-", elements(3, 5, 7 * 3, 7 * 5), elements(7))
RATIO_THEOREMS = "QuodSchemes.EqualRatioLine.Published."

# Native tools that are not `erat`, each with the code that the command ends with and what it says.
# The claim of the released scheme is true, so any coin accepts it, and a proof with a byte more is
# rejected for that byte. The last tool is `erat` where it is asked to verify and finds no witness.
TOOLS = (
    ("a tool that takes every proof", """[ "$1" = verify ] && exit 0
"$ERAT" "$@" && printf 0 >> "$9"
""", 3, "failed: the verdicts on the proof differ: `erat verify` gives accepted, and the instance "
     "in Lean gives rejected"),
    ("a tool that rejects every proof", """[ "$1" = verify ] && exit 1
"$ERAT" "$@"
""", 3, "failed: the verdicts on the proof differ: `erat verify` gives rejected, and the instance "
     "in Lean gives accepted"),
    ("a tool that spoils its proof", """"$ERAT" "$@" || exit $?
[ "$1" = verify ] || printf 0 >> "$9"
""", 3, "failed: the proof of `erat prove` is rejected"),
    ("a tool that looks for the witness", """[ "$1" = verify ] && [ -e "$3/witness" ] && exit 3
"$ERAT" "$@"
""", 0, "proved:"),
)


@dataclass(frozen=True)
class Case:
    """A run: its words after the file and the scheme, what is changed in the text, the code that it
    ends with, and what it says."""
    name: str
    words: tuple[str, ...]
    code: int
    said: tuple[str, ...]
    changed: tuple[str, str] | None = None
    released: bool = False  # whether it shows the digests of the first run


CASES = (
    Case("another count of rounds", ("3,255", *RELEASED[1:]), 1,
         (f"soundness: {NONE} this goal\n", f"completeness: {NONE} this goal\n",
          f"incomplete: {NONE} soundness, completeness")),
    Case("a smaller bound", RELEASED, 1,
         (f"soundness: {NONE} this goal; {THEOREMS}sound_bytes_goal is about this instance with "
          "another bound\n", f"completeness: {THEOREMS}complete_bytes_goal"),
         ("(17 / 16 * (1 / (top + 1)))", "(1 / (top + 1))"), True),
    Case("another relation", RELEASED, 1,
         (f"soundness: {NONE} this goal; {THEOREMS}sound_bytes_goal is about this instance with "
          f"another relation\n", f"completeness: {NONE} this goal; {THEOREMS}complete_bytes_goal"),
         ("relation Valid of Repeated: claim", "relation Valid of Repeated: true"), True),
    Case("a claim that the relation does not hold of", ("2,255", "false", RELEASED[2]), 2,
         ("refused: the relation Valid does not hold",)),
    Case("a word that is no number among the naturals", ("2,x,255", *RELEASED[1:]), 2,
         ("refused: the static naturals: these are no numbers",)),
    Case("more rounds than any run goes through", (f"{10 ** 29},255", *RELEASED[1:]), 2,
         ("refused: the claim, the witness and the transcript of Rounds have more than",)),
    Case("a text that is not in UTF-8", RELEASED, 2, ("refused: the text is not in UTF-8",),
         ("relation Valid of Repeated: claim", "relation Valid of Repeated: \xff")),
    Case("a word too few", RELEASED[:2], 2, ("refused: the words are not those",)),
    # The relation of this text holds of every claim, and the verifier takes a proof of a false one
    # only where a coin is the value that the prover says.
    Case("a claim that the verifier rejects", ("2,255", "false", RELEASED[2]), 3,
         ("failed: `erat prove` gives no proof that its verifier accepts",),
         ("relation Valid of Repeated: claim", "relation Valid of Repeated: true")),
)


@dataclass(frozen=True)
class Ended:
    """How a run ends: its code, and what it writes as its output and with the errors."""
    code: int
    output: str
    errors: str = ""


def run(command: tuple[str, ...], temporary: Path, output: int = subprocess.PIPE,
        **given: str) -> Ended:
    """Run a command in a session of its own, with a folder for temporary files."""
    ended = subprocess.run(
        command, cwd=ROOT, check=False, env={**os.environ, "TMPDIR": str(temporary), **given},
        text=True, stdout=output, stderr=subprocess.PIPE, start_new_session=True)
    return Ended(ended.returncode, ended.stdout or "", ended.stderr)


def path(file: Path, scheme: str, words: tuple[str, ...]) -> tuple[str, ...]:
    return "just", "path", str(file), scheme, *words


def digests(ended: Ended) -> list[str]:
    """The digests of an instance and of its prover, which the output of a run begins with."""
    first = ended.output.splitlines()[:2]
    shown = [line.split(" ")[0] for line in first if len(line.split(" 0x")[-1]) == 64]
    return first if shown == ["instance", "prover"] else []


def status() -> str:
    return subprocess.run(
        ("git", "status", "--porcelain"), cwd=ROOT, check=True, capture_output=True,
        text=True).stdout


def main() -> int:
    # A program that runs in the background can have this signal ignored, and then so has what it
    # runs. One that it handles is not ignored there.
    signal.signal(signal.SIGINT, signal.default_int_handler)
    before = status()
    wrong: list[str] = []
    ran: list[str] = []

    def compare(name: str, ended: Ended, code: int, said: tuple[str, ...] = ()) -> None:
        ran.append(name)
        lacking = [words for words in said if words not in ended.output + ended.errors]
        if ended.code != code or lacking:
            wrong.append(f"{name}: the code {ended.code} and not {code}, and not said: {lacking}\n"
                         f"{ended.output}{ended.errors}")

    with TemporaryDirectory() as folder:
        own, runs = Path(folder, "texts"), Path(folder, "runs")
        own.mkdir()
        runs.mkdir()
        # The first run builds what the others run.
        released = path(TEXT, "Rounds", RELEASED)
        whole = run(released, runs)
        compare("the released scheme", whole, 0, (
            f"soundness: {THEOREMS}sound_bytes_goal",
            f"completeness: {THEOREMS}complete_bytes_goal", "proved:"))
        if not digests(whole):
            wrong.append(f"the output does not begin with the two digests:\n{whole.output}")

        def ended(numbered: tuple[int, Case]) -> Ended:
            number, case = numbered
            file = TEXT
            if case.changed is not None:
                parts = TEXT.read_text(encoding="latin-1").split(case.changed[0])
                if len(parts) != 2:
                    return Ended(-1, f"`{case.changed[0]}` stands {len(parts) - 1} times")
                file = own / f"{number}.quod"
                file.write_text(case.changed[1].join(parts), encoding="latin-1")
            return run(path(file, "Rounds", case.words), runs)

        def script(folder: str, name: str, text: str) -> Path:
            file = own / folder / name
            file.parent.mkdir()
            file.write_text(f"#!/bin/sh\n{text}")
            file.chmod(0o755)
            return file

        def with_tool(numbered: tuple[int, tuple[str, str, int, str]]) -> Ended:
            """The command on the released scheme with another native tool, as `just path` ends."""
            number, (_, text, _, _) = numbered
            ended = run((sys.executable, "scripts/run_main.py", COMMAND,
                         str(script(f"tool-{number}", "erat", text)), *released[2:]),
                        runs, ERAT=str(ERAT))
            return Ended(RESULTS.get(ended.code, ended.code), ended.output, ended.errors)

        with ThreadPoolExecutor(max_workers=4) as pool:
            ratio = pool.submit(run, path(RATIO, "Line", RELATED), runs)
            tools = pool.map(with_tool, enumerate(TOOLS))
            for case, result in zip(CASES, pool.map(ended, enumerate(CASES)), strict=True):
                compare(case.name, result, case.code, case.said)
                if case.released and digests(result) != digests(whole):
                    wrong.append(f"{case.name}: other digests than those of the released scheme")
            for (name, _, code, said), result in zip(TOOLS, tools, strict=True):
                compare(name, result, code, (said,))
            compare("the equal ratio over the line", ratio.result(), 0, (
                f"soundness: {RATIO_THEOREMS}sound_p25519_goal",
                f"completeness: {RATIO_THEOREMS}complete_p25519_goal", "proved:"))

        # Each of these ends with 3. The build that fails gives the code 1 itself, as an error of a
        # program of Python does.
        def before_others(file: Path) -> str:
            return f"{file.parent}{os.pathsep}{os.environ['PATH']}"

        compare("a build that fails",
                run(released, runs, PATH=before_others(script("fails", "lake", "exit 1\n"))), 3)
        alone = own / "alone"
        alone.mkdir()
        direct = (sys.executable, "scripts/run_path.py", *released[2:])
        compare("a program that is not found", run(direct, runs, PATH=str(alone)), 3)
        with open("/dev/full", "w", encoding="utf-8") as full:
            compare("an output that is not written", run(released, runs, full.fileno()), 3)
        # This `lake` builds nothing. In the place of the command it writes a file and interrupts
        # every program of its session, as the keyboard does.
        interrupts = script("interrupts", "lake", """[ "$1" = build ] && exit 0
echo > "$TMPDIR/witness"
kill -INT 0
""")
        compare("a run that is interrupted", run(direct, runs, PATH=before_others(interrupts)),
                -signal.SIGINT)

        if left := sorted(path.name for path in runs.iterdir()):
            wrong.append(f"files are left in the folder for temporary files: {left}")
    if status() != before:
        wrong.append("the work tree is not as it was")
    for line in wrong:
        print(f"error: {line}")
    if not wrong:
        print(f"path: {len(ran)} runs end as they are to end")
    return 1 if wrong else 0


if __name__ == "__main__":
    raise SystemExit(main())
