#!/usr/bin/env python3
"""Freeze the reader's demand or check a pair of closed Lean exports against it.

Only freeze builds code. Verify consumes the trusted challenge and a submission as data.
Neither the list of required theorems nor the axiom policy comes from the submission.
"""

from __future__ import annotations

import argparse
from contextlib import ExitStack
from dataclasses import dataclass
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


@dataclass(frozen=True)
class Goal:
    root: str
    statement: str
    law: str

    def name(self, pending: bool) -> str:
        return self.root + ".conditional" if pending else self.root

    def claim(self, pending: bool) -> str:
        return f"{self.law} → {self.statement}" if pending else self.statement

    def header(self, pending: bool) -> str:
        return f"theorem {self.name(pending)} :\n    {self.claim(pending)} :="


# Keep the binder order of each registered theorem. These two propositions are inputs.
# The laws are required only for checking the corresponding partial applications.
GOALS = {
    "soundness": Goal(
        "QuodSchemes.EqualRatio.Soundness.sound",
        "∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F],\n"
        "      QuodSchemes.EqualRatio.statement F QuodSchemes.EqualRatio.request ⟨0, Nat.zero_lt_two⟩",
        "QuodSchemes.EqualRatio.UniqueChallenge",
    ),
    "completeness": Goal(
        "QuodSchemes.EqualRatio.Completeness.complete_holds",
        "∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] [SampleableType F],\n"
        "      QuodSchemes.EqualRatio.statement F QuodSchemes.EqualRatio.request ⟨1, Nat.one_lt_two⟩",
        "QuodSchemes.EqualRatio.HonestResponse",
    ),
}

AXIOMS = ("propext", "Quot.sound", "Classical.choice")
# Lake 4.36, Lake/CLI/Check.lean, compareIt, builtinTargets and primitiveTargets.
# With --from-export the caller must supply these even if a proof does not use them.
BUILTINS = """Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
semiOutParam outParam""".split()


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def build(*modules: str) -> None:
    subprocess.run(["lake", "build", "--iofail", *modules], check=True,
                   env={**os.environ, "LEAN_PATH": ""})


@cache
def lake_env() -> dict[str, str]:
    """Resolve the toolchain once, without an inherited module search path."""
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    additions = subprocess.check_output(["lake", "env"], text=True, env=env)
    return env | dict(line.split("=", 1) for line in additions.splitlines())


def lean_env(folder: Path) -> dict[str, str]:
    # Lake appends a caller's LEAN_PATH after the build tree. The freshly elaborated
    # requests, answers and roots must come first for both Lean and the exporter.
    env = lake_env()
    return env | {"LEAN_PATH": os.pathsep.join([str(folder), env["LEAN_PATH"]])}


def snapshot(folder: Path, source: Path, name: str) -> Path:
    """The comparator and the reported digest must read the very same bytes."""
    path = folder / name
    with source.open("rb") as original, path.open("xb") as copy:
        shutil.copyfileobj(original, copy)
    return path


def publish(outputs: list[tuple[Path, Path]]) -> None:
    """Finish all copies before making any file visible. Never replace an existing path."""
    with ExitStack() as staging:
        ready = []
        for source, destination in outputs:
            folder = staging.enter_context(TemporaryDirectory(dir=destination.parent))
            ready.append((snapshot(Path(folder), source, "checked"), destination))
        published = []
        try:
            for copy, destination in ready:
                destination.hardlink_to(copy)
                published.append((copy, destination))
        except OSError:
            # A late collision on the second name must not leave the first output
            # behind. Only remove a name if it still denotes the copy we linked.
            for copy, destination in published:
                if destination.exists() and not destination.is_symlink() and destination.samefile(copy):
                    destination.unlink()
            raise


def elaborate(folder: Path, module: str, source: str, *, origin: Path | None = None) -> None:
    path = folder / f"{module}.lean"
    path.write_text(source, encoding="utf-8")
    checked = subprocess.run(
        ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-R", folder,
         "-o", path.with_suffix(".olean"), path], env=lean_env(folder),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if checked.returncode:
        message = checked.stdout.strip().replace(str(path), str(origin or path.name))
        raise ValueError(f"[proof.elaborate] {origin or module}\n{message}")


def export(folder: Path, module: str, source: str, roots: list[str]) -> Path:
    """Elaborate a trusted local module, then export just the named declarations."""
    elaborate(folder, module, source)
    result = folder / f"{module}.ndjson"
    with result.open("wb") as data:
        subprocess.run(["leanexport", module, "--", *roots, *AXIOMS, *BUILTINS],
                       env=lean_env(folder), stdout=data, check=True)
    return result


def freeze(folder: Path) -> Path:
    """The comparator reads theorem headers. These temporary stubs never enter a solution."""
    build("QuodSchemes.EqualRatio.Spec", "QuodSchemes.EqualRatio.Algebra")
    source = """import QuodSchemes.EqualRatio.Spec
import QuodSchemes.EqualRatio.Algebra

open OracleSpec OracleComp

"""
    roots = []
    for goal in GOALS.values():
        for pending in (False, True):
            roots.append(goal.name(pending))
            source += f"set_option warn.sorry false in\n{goal.header(pending)} by sorry\n\n"
    return export(folder, "EqualRatioChallenge", source, roots)


class ComparisonError(Exception):
    """The submitted export did not pass the comparator."""


def assembly_roots(pending: frozenset[str]) -> list[str]:
    """Check every selected implication as well as each result claimed closed."""
    if not pending <= GOALS.keys():
        raise ValueError("[proof.goal] unknown conditional goal")
    return ([goal.name(True) for goal in GOALS.values()]
            + [goal.root for key, goal in GOALS.items() if key not in pending])


def compare(challenge: Path, solution: Path, *, pending: frozenset[str] | None = None) -> None:
    """The reader requires exactly the closed goals. Assembly also checks its proof route."""
    roots = ([goal.root for goal in GOALS.values()] if pending is None else assembly_roots(pending))
    config = {
        "challenge_module": "EqualRatioChallenge",
        "solution_module": "EqualRatioSolution",
        "theorem_names": roots,
        "definition_names": [],
        "permitted_axioms": AXIOMS,
    }
    with TemporaryDirectory() as folder:
        path = Path(folder) / "comparator.json"
        path.write_text(json.dumps(config), encoding="utf-8")
        result = subprocess.run(
            ["lake", "comparator", "--config", path,
             "--challenge-from-export", challenge, "--solution-from-export", solution],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            raise ComparisonError(result.stdout.strip() or f"comparator exited with {result.returncode}")


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    actions = cli.add_subparsers(dest="action", required=True)
    prepare = actions.add_parser("freeze", help="build only the trusted demand")
    prepare.add_argument("challenge", type=Path)
    verify = actions.add_parser("verify", help="require both closed roots")
    verify.add_argument("challenge", type=Path)
    verify.add_argument("solution", type=Path)
    args = cli.parse_args()
    if args.action == "freeze":
        with TemporaryDirectory() as folder:
            result = freeze(Path(folder))
            publish([(result, args.challenge)])
            print(f"challenge {digest(result)}  {args.challenge}")
    else:
        with TemporaryDirectory() as folder:
            challenge = snapshot(Path(folder), args.challenge, "challenge.ndjson")
            solution = snapshot(Path(folder), args.solution, "solution.ndjson")
            compare(challenge, solution)
            print(f"verified {digest(solution)} against {digest(challenge)}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError, ComparisonError, ValueError) as error:
        sys.exit(f"proof gate failed: {error}")
