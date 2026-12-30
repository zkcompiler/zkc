#!/usr/bin/env python3
"""From a text to a native verdict or to an instance, with its theorems: what `just path` and
`just instance` run.

    python3 scripts/run_path.py path FILE SCHEME NATURALS CLAIM WITNESS [SECONDS]
    python3 scripts/run_path.py instance FILE SCHEME NATURALS FOLDER [SECONDS]

The commands themselves are written in Lean (`QuodSchemesTests.Support.RunPath`), since what is
proved is decided there. They are built here, with the native tool that the first one calls, and run
on the words.

They end with a code of their own for each of four results. Here each becomes the code that the
native tool gives the like: 0 proved, 1 incomplete, 2 refused, 3 failed. Every other code is 3 too
and is said, that of a build that fails among them, so no error of a program is taken for a result.

The files that `just path` writes, the witness among them, lie in a folder that is made here. It is
gone afterwards, also where one of the signals below ends this program: the keyboard, `kill` or a
terminal that is closed. All that runs for the command is ended before the folder is removed, and
then this program ends by the same signal. Nothing removes the folder after `kill -9`.
"""

from __future__ import annotations

import signal
import sys
import traceback

COMMAND = "QuodSchemesTests.Support.RunPath"
FAILED = 3

# The codes of `QuodSchemesTests.Support.RunPath.Result`.
RESULTS = {10: 0, 11: 1, 12: 2, 13: FAILED}

# What ends this program: the keyboard, `kill` and a terminal that is closed.
SIGNALS = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)


class Stopped(SystemExit):
    """A signal that ends this program, with the code that a shell gives of one."""

    def __init__(self, number: int) -> None:
        super().__init__(128 + number)
        self.number = number


def stop(number: int, _frame: object) -> None:
    """End this program by what it does on the way out. A second signal is not to cut this short."""
    for other in SIGNALS:
        signal.signal(other, signal.SIG_IGN)
    raise Stopped(number)


def stop_by_signals() -> None:
    """Have each of the signals end this program so (`stop`), but for one that is ignored where the
    program starts, which is ignored in it."""
    for number in SIGNALS:
        if signal.getsignal(number) != signal.SIG_IGN:
            signal.signal(number, stop)


def native_tool() -> str | None:
    """Build the native tool, and give the file that Cargo made of it: a setting or a variable of
    the environment can have Cargo put it elsewhere than in `target/debug`. None where the build
    fails."""
    import json
    import subprocess

    from check_lean_hygiene import ROOT

    built = subprocess.run(
        ("cargo", "build", "--locked", "--quiet", "--bin", "erat", "--target-dir", "target",
         "--message-format", "json-render-diagnostics"),
        cwd=ROOT / "erat", check=False, stdout=subprocess.PIPE, text=True)
    if built.returncode != 0:
        return None
    made = [said["executable"] for said in map(json.loads, built.stdout.splitlines())
            if said["reason"] == "compiler-artifact" and said["target"]["name"] == "erat"
            and said["executable"]]
    if len(made) != 1:
        raise RuntimeError(f"Cargo names {len(made)} files of `erat`")
    return made[0]


def run_path(words: list[str]) -> int:
    """Build the commands, and the native tool where it is to run, run the command that the first
    word names on the others, and give the code of its result."""
    # A module that is not found is an error of this program, and is to end with its code.
    import os
    import subprocess
    from tempfile import TemporaryDirectory

    from check_lean_hygiene import ROOT

    if words[:1] == ["path"]:
        tool = native_tool()
        if tool is None:
            return FAILED
        words = ["path", tool, *words[1:]]
    with TemporaryDirectory() as folder:
        # The command is a program that another one runs, and it runs `erat`. In a session of their
        # own all of them can be ended at once.
        with subprocess.Popen(
                (sys.executable, "scripts/run_main.py", COMMAND, *words), cwd=ROOT,
                env={**os.environ, "TMPDIR": folder}, start_new_session=True) as running:
            try:
                code = running.wait()
            except BaseException:
                os.killpg(running.pid, signal.SIGKILL)
                raise
    if code not in RESULTS:
        print(f"failed: the command in Lean ended with the code {code}, which no result has",
              file=sys.stderr)
    return RESULTS.get(code, FAILED)


if __name__ == "__main__":
    stop_by_signals()
    try:
        code = run_path(sys.argv[1:])
    except Stopped as stopped:
        signal.signal(stopped.number, signal.SIG_DFL)
        signal.raise_signal(stopped.number)
    except Exception:  # A program of Python that ends with an error has the code 1.
        traceback.print_exc()
        code = FAILED
    raise SystemExit(code)
