#!/usr/bin/env python3
"""Import every module of the libraries and of their tests into one environment.

The toolchain's check of the project (`lake check`) does so before it replays a declaration, and an
environment holds a name once. Lean refuses a name that two modules declare, but for a theorem that
both state alike, which it takes for one. No suite imports all modules, so two of them that declare
one name pass every suite. This builds the default targets, which are these modules, and has Lean
read a file that imports them all: those that git tracks or would track. The check of the sources
(`check_lean_hygiene.py`) refuses such a name with no build, and does not see the names that Lean
makes.
"""

from __future__ import annotations

import subprocess
import sys

from check_layers import check_package, module_of
from check_lean_hygiene import ROOT, lean_sources


def main() -> int:
    libraries, refused = check_package((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    placed = [module_of(path, libraries) for path in lean_sources()]
    refused += [reason for module, reason in placed if module is None]
    if refused:
        print("\n".join(f"error: {reason}" for reason in refused), file=sys.stderr)
        return 1
    if subprocess.run(("lake", "build", "--iofail"), cwd=ROOT, check=False).returncode != 0:
        return 1
    source = "".join(f"import {module}\n" for module, _ in placed)
    read = subprocess.run(
        ("lake", "env", "lean", "--stdin"), cwd=ROOT, check=False, input=source, text=True)
    if read.returncode != 0:
        return 1
    print(f"together: {len(placed)} modules in one environment")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
