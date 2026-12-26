#!/usr/bin/env python3
"""From a text to a native verdict and its theorems: what `just path` runs.

    python3 scripts/run_path.py FILE SCHEME NATURALS CLAIM WITNESS

The command itself is written in Lean (`QuodSchemesTests.Support.RunPath`), since what is proved is
decided there. It is built here, with the native tool that it calls, and run on the words.

It ends with a code of its own for each of its four results. Here each becomes the code that the
native tool gives the like: 0 proved, 1 incomplete, 2 refused, 3 failed. Every other code is 3 too,
that of a build that fails among them, so no error of a program is taken for a result.

The files that the command writes lie in a folder that is made here. It is gone afterwards, also
where the run is interrupted.
"""

from __future__ import annotations

import sys
import traceback

COMMAND = "QuodSchemesTests.Support.RunPath"
FAILED = 3

# The codes of `QuodSchemesTests.Support.RunPath.Result`.
RESULTS = {10: 0, 11: 1, 12: 2, 13: FAILED}


def run_path(words: list[str]) -> int:
    """Build the command and the native tool, run the command, and give the code of its result."""
    # A module that is not found is an error of this program, and is to end with its code.
    import os
    import subprocess
    from tempfile import TemporaryDirectory

    from check_lean_hygiene import ROOT
    from run_main import run_main

    built = subprocess.run(
        ("cargo", "build", "--locked", "--quiet", "--bin", "erat", "--target-dir", "target"),
        cwd=ROOT / "erat", check=False)
    if built.returncode != 0:
        return FAILED
    tool = ROOT / "erat" / "target" / "debug" / "erat"
    with TemporaryDirectory() as folder:
        os.environ["TMPDIR"] = folder
        return RESULTS.get(run_main(COMMAND, str(tool), *words), FAILED)


if __name__ == "__main__":
    try:
        code = run_path(sys.argv[1:])
    except Exception:  # A program of Python that ends with an error has the code 1.
        traceback.print_exc()
        code = FAILED
    raise SystemExit(code)
