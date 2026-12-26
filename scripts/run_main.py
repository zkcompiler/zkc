#!/usr/bin/env python3
"""Run a command that is written in Lean: the function `main` below the name of a module.

    python3 scripts/run_main.py MODULE [ARGUMENT ...]

`lean --run` runs the `main` of a file that stands outside every namespace. A module of a library
declares none there: the toolchain's check of the project imports every module into one
environment, which holds a name once. So the file that Lean runs here is one line on its standard
input, which imports the module and names its function.

The module is built first, and what the build says is written with the errors: the output is that of
the command alone. The exit code is that of the command, and that of the build where it fails.
"""

from __future__ import annotations

import subprocess
import sys

from check_lean_hygiene import ROOT


def run_main(module: str, *arguments: str) -> int:
    """Build a module and run its `main` with these arguments, and give the exit code."""
    built = subprocess.run(
        ("lake", "build", "--iofail", module), cwd=ROOT, check=False, stdout=sys.stderr)
    if built.returncode != 0:
        return built.returncode
    return subprocess.run(
        ("lake", "env", "lean", "--stdin", "--run", module, *arguments), cwd=ROOT, check=False,
        input=f"import {module} def main := {module}.main\n", text=True).returncode


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("error: the name of a module is needed")
    raise SystemExit(run_main(*sys.argv[1:]))
