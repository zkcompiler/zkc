#!/usr/bin/env python3
"""From a text to a native verdict and its theorems: what `just path` runs.

    python3 scripts/run_path.py FILE SCHEME NATURALS CLAIM WITNESS

The command itself is written in Lean (`QuodSchemesTests.Support.RunPath`), since what is proved is
decided there. It is built here, with the native tool that it calls, and run on the words.

It ends with a code of its own for each of its four results. Here each becomes the code that the
native tool gives the like: 0 proved, 1 incomplete, 2 refused, 3 failed. Every other code is 3 too,
that of a build that fails among them, so no error of a program is taken for a result.

The files that the command writes, the witness among them, lie in a folder that is made here. It is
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

SIGNALS = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)


class Stopped(BaseException):
    """A signal that ends this program."""

    def __init__(self, number: int) -> None:
        super().__init__(number)
        self.number = number


def stop(number: int, _frame: object) -> None:
    """End this program by what it does on the way out. A second signal is not to cut this short."""
    for other in SIGNALS:
        signal.signal(other, signal.SIG_IGN)
    raise Stopped(number)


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
    """Build the command and the native tool, run the command, and give the code of its result."""
    # A module that is not found is an error of this program, and is to end with its code.
    import os
    import subprocess
    from tempfile import TemporaryDirectory

    from check_lean_hygiene import ROOT

    tool = native_tool()
    if tool is None:
        return FAILED
    with TemporaryDirectory() as folder:
        # The command is a program that another one runs, and it runs `erat`. In a session of their
        # own all of them can be ended at once.
        with subprocess.Popen(
                (sys.executable, "scripts/run_main.py", COMMAND, tool, *words), cwd=ROOT,
                env={**os.environ, "TMPDIR": folder}, start_new_session=True) as running:
            try:
                return RESULTS.get(running.wait(), FAILED)
            except BaseException:
                os.killpg(running.pid, signal.SIGKILL)
                raise


if __name__ == "__main__":
    # A signal that is ignored where this program starts is ignored in it.
    for number in SIGNALS:
        if signal.getsignal(number) != signal.SIG_IGN:
            signal.signal(number, stop)
    try:
        code = run_path(sys.argv[1:])
    except Stopped as stopped:
        signal.signal(stopped.number, signal.SIG_DFL)
        signal.raise_signal(stopped.number)
    except Exception:  # A program of Python that ends with an error has the code 1.
        traceback.print_exc()
        code = FAILED
    raise SystemExit(code)
