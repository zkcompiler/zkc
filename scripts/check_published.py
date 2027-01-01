#!/usr/bin/env python3
"""Replay through the kernel what the published theorems of the schemes rest on.

`just check-sandbox` replays every declaration of the libraries and of their tests. This replays
those that a published theorem rests on, down to Lean's own. The published theorems are those of
the modules `Published` and `Released` of a scheme. Lean is asked for them, so no list of them is
kept, and each theorem that a release names has to be among them.

For the theorems of a scheme the toolchain writes what they rest on to a file (`leanexport`), reads
what axioms are there, and has its kernel check each declaration again (`lake check
--from-export`). So a theorem that was added without the kernel's check is refused, and so is one
that rests on it, though neither names an axiom.

The modules are taken as they are built here, outside a sandbox. Nothing is said of the tests, nor
of a declaration that no published theorem rests on.

Before that the two commands are tried on a small module, with what they are to refuse.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_digests import RELEASES, theorems
from layers import check_package, module_of, published_modules
from run_path import stop_by_signals
from sources import ROOT, lean_sources

# How many schemes are replayed at once. Each export takes some 4 GB of memory, and with no bound
# the pool takes as many schemes as there are cores.
AT_ONCE = 3

# Prints each theorem of the modules that this one imports, beside its module, but for the names
# that `isInternalDetail` takes for Lean's own. Such a name has a part that begins with `_`, as that
# of each theorem that its module keeps to itself, or ends in `eq_`, `match_`, `proof_` or `omega_`
# with digits. A theorem that a person names so, as `proof_1`, is left out, and nothing says so.
LISTED = """
open Lean in
run_cmd
  let environment ← getEnv
  for direct in environment.header.imports do
    let some index := environment.getModuleIdx? direct.module | continue
    for name in environment.header.moduleData[index.toNat]!.constNames do
      if let some (.thmInfo _) := environment.find? name then
        unless name.isInternalDetail do IO.println s!"{direct.module} {name}"
"""

# A small module: a theorem that the kernel checked, one that was added without its check, one that
# rests on that, and one that rests on an axiom.
EXAMPLE = """
theorem checked : 1 + 1 = 2 := by decide +kernel
set_option debug.skipKernelTC true in
theorem unchecked : 1 + 1 = 3 := by decide +kernel
theorem overUnchecked : 1 + 1 = 3 := unchecked
axiom assumed : 1 + 1 = 3
theorem overAssumed : 1 + 1 = 3 := assumed
"""
REFUSED = ("notThere", "unchecked", "overUnchecked", "overAssumed")
# The theorems of a module and those of a release, and whether something is absent.
LISTS = ((["a"], ["a"], False), (["a"], ["b"], True), ([], [], True))


def run(*command: str, source: str | None = None) -> subprocess.CompletedProcess[str]:
    """Run a command in the tree, with its errors among what it prints."""
    return subprocess.run(command, cwd=ROOT, check=False, input=source, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def refusal(modules: list[str], names: list[str], export: Path) -> str:
    """Why what the named theorems of some modules rest on is not accepted. Nothing where it is. A
    module is looked for in the folder of the export too."""
    with export.open("wb") as written:
        exported = subprocess.run(
            ("lake", "env", "leanexport", *modules, "--", *names), cwd=ROOT, check=False,
            env={**os.environ, "LEAN_PATH": str(export.parent)}, stdout=written,
            stderr=subprocess.PIPE, text=True)
    # Of a name that is not there the exporter says so, goes on, and exits with 0.
    if exported.returncode or exported.stderr:
        return exported.stderr or f"the export ends with {exported.returncode}"
    checked = run("lake", "check", f"--from-export={export}")
    return checked.stdout or "the check says nothing" if checked.returncode else ""


def absent(found: dict[str, list[str]], released: list[str]) -> list[str]:
    """What is not there to replay: the theorems of a module that has none, since the toolchain
    accepts an export of nothing, and a theorem that a release names and no module has."""
    every = {name for names in found.values() for name in names}
    return [*(f"{module} has no theorem" for module, names in found.items() if not names),
            *(f"{name} is in a release, and no module `Published` or `Released` has it"
              for name in released if name not in every)]


def own_cases(folder: Path) -> list[str]:
    """What is taken or refused wrongly of the small module and of the short lists."""
    source, export = folder / "Example.lean", folder / "Example.ndjson"
    source.write_text(EXAMPLE, encoding="utf-8")
    built = run("lake", "env", "lean", f"--root={folder}", "-o", str(source.with_suffix(".olean")),
                str(source))
    if built.returncode:
        return [f"the small module is not built: {built.stdout}"]
    wrong = [f"{name} is taken" for name in REFUSED if not refusal(["Example"], [name], export)]
    if reason := refusal(["Example"], ["checked"], export):
        wrong.append(f"checked is refused: {reason}")
    return wrong + [
        f"with the theorems {names} and {released} in a release, {'nothing' if short else 'some'} "
        "is absent"
        for names, released, short in LISTS if bool(absent({"Example": names}, released)) != short]


def main() -> int:
    stop_by_signals()
    libraries, _ = check_package((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    modules = published_modules(
        module for path in lean_sources() if (module := module_of(path, libraries)[0]))
    if not modules:
        raise SystemExit("error: no module has what is published of a scheme")
    if subprocess.run(("lake", "build", "--iofail", *modules), cwd=ROOT, check=False).returncode:
        return 1
    with TemporaryDirectory() as name:
        folder = Path(name)
        if wrong := own_cases(folder):
            raise SystemExit("\n".join(("error: this does not do what it is to do", *wrong)))
        listed = run("lake", "env", "lean", "--stdin",
                     source="".join(f"import {module}\n" for module in modules) + LISTED)
        if listed.returncode:
            raise SystemExit(f"error: the theorems are not listed: {listed.stdout}")
        found: dict[str, list[str]] = {module: [] for module in modules}
        for line in listed.stdout.splitlines():
            module, theorem = line.split(" ", 1)
            found[module].append(theorem)
        released = [theorem[1] for path in sorted(RELEASES.glob("*/theorems.txt"))
                    for theorem in theorems(path.read_text(encoding="utf-8").split())]
        if refused := absent(found, released):
            raise SystemExit("\n".join(f"error: {reason}" for reason in refused))
        # What two schemes both rest on is a small part, so each is replayed by itself.
        schemes = [list(own) for _, own in groupby(modules, lambda module: module.split(".")[1])]
        with ThreadPoolExecutor(AT_ONCE) as pool:
            reasons = list(pool.map(
                lambda own: refusal(own, [name for module in own for name in found[module]],
                                    folder / f"{own[0]}.ndjson"), schemes))
    for own, reason in zip(schemes, reasons):
        count = sum(len(found[module]) for module in own)
        print(f"{' and '.join(own)}: what {count} theorems rest on is "
              f"{f'REFUSED: {reason.strip()}' if reason else 'accepted'}")
    return 1 if any(reasons) else 0


if __name__ == "__main__":
    raise SystemExit(main())
