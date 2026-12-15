#!/usr/bin/env python3
"""Freeze the reader's demand or check a Lean export against it.

Only freeze builds code. Verify consumes the trusted roots, a frozen challenge and a submission as data.
Neither the list of required theorems nor the axiom policy comes from the submission.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterable
from contextlib import ExitStack
from dataclasses import dataclass
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib


def ident(value: object, *, simple: bool = False) -> str:
    """The manifests contain names, never Lean terms, commands or file paths."""
    if (not isinstance(value, str) or (simple and "." in value)
            or any(not re.fullmatch(r"[^\W\d][\w']*", part) or part == "_"
                   for part in value.split("."))):
        raise ValueError(f"[proof.name] expected a Lean identifier, got {value!r}")
    return value


def names(values: object) -> tuple[str, ...]:
    if not isinstance(values, list):
        raise ValueError("[proof.names] expected an array of names")
    result = tuple(ident(v) for v in values)
    if len(set(result)) != len(result):
        raise ValueError("[proof.names] repeated name")
    return result


def manifest(path: Path, fields: set[str]) -> dict:
    with path.open("rb") as stream:
        data = tomllib.load(stream)
    version = data.pop("version", None)
    if type(version) is not int or version != 1 or not data.keys() <= fields:
        raise ValueError(f"[proof.manifest] {path}: expected version 1 and only {sorted(fields)}")
    return data


@dataclass(frozen=True)
class Claim:
    root: str
    target: str
    premises: tuple[str, ...] = ()

    def header(self) -> str:
        # Unfold exactly the reader's outer definition, including its original binder order.
        body = f"(by_elab return ← QuodProofs.proposition `{self.target})"
        claim = " → ".join((*self.premises, body))
        return f"theorem {self.root} : {claim} :="


@dataclass(frozen=True)
class Demand:
    imports: tuple[str, ...]
    targets: dict[str, str]
    math: tuple[str, ...]
    inputs: dict[str, str]

    @classmethod
    def read(cls, path: Path) -> Demand:
        data = manifest(path, {"imports", "targets", "math", "inputs"})
        targets, inputs = data.get("targets"), data.get("inputs", {})
        if not isinstance(targets, dict) or not targets or not isinstance(inputs, dict):
            raise ValueError("[proof.demand] expected a nonempty target table and optional inputs")
        targets = {ident(k): ident(v) for k, v in targets.items()}
        inputs = {ident(k, simple=True): ident(v) for k, v in inputs.items()}
        if len(set(inputs.values())) != len(inputs):
            raise ValueError("[proof.demand] each input must have one key")
        if any(k + suffix in targets for k in targets for suffix in (".conditional", ".pending")):
            raise ValueError("[proof.demand] reserved theorem name")
        return cls(names(data.get("imports", [])), targets, names(data.get("math", [])), inputs)

    def closed(self) -> list[Claim]:
        return [Claim(root, target) for root, target in self.targets.items()]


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


def elaborate(folder: Path, module: str, source: str, *, origin: Path | None = None) -> str:
    path = folder / f"{module}.lean"
    path.write_text(source, encoding="utf-8")
    checked = subprocess.run(
        ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-R", folder,
         "-o", path.with_suffix(".olean"), path], env=lean_env(folder),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if checked.returncode:
        message = checked.stdout.strip().replace(str(path), str(origin or path.name))
        raise ValueError(f"[proof.elaborate] {origin or module}\n{message}")
    return checked.stdout


def export(folder: Path, module: str, source: str, roots: list[str]) -> Path:
    """Elaborate a trusted local module, then export just the named declarations."""
    elaborate(folder, module, source)
    return export_module(folder, module, roots)


def export_module(folder: Path, module: str, roots: list[str]) -> Path:
    """Export a module that has already elaborated in this private directory."""
    result = folder / f"{module}.ndjson"
    with result.open("wb") as data:
        subprocess.run(["leanexport", module, "--", *roots, *AXIOMS, *BUILTINS],
                       env=lean_env(folder), stdout=data, check=True)
    return result


def imports(modules: Iterable[str]) -> str:
    return "".join(f"import {module}\n" for module in dict.fromkeys(modules))


def challenge(folder: Path, modules: tuple[str, ...], required: list[Claim]) -> Path:
    """Elaborate trusted headers in isolation. These stubs never enter a solution."""
    build("QuodProofs.Demand", *modules)
    source = imports(["Lean.Elab.Term", "QuodProofs.Demand", *modules]) + "\n"
    for claim in required:
        source += f"set_option warn.sorry false in\n{claim.header()} by sorry\n\n"
    return export(folder, "ProofChallenge", source, [claim.root for claim in required])


class ComparisonError(Exception):
    """The submitted export did not pass the comparator."""


def compare(roots: tuple[str, ...], frozen: Path, solution: Path) -> None:
    """Use only the reader's roots. No definition is a hole in this comparison."""
    if not roots:
        raise ValueError("[proof.empty] nothing to verify")
    config = {
        "challenge_module": "ProofChallenge",
        "solution_module": "ProofSolution",
        "theorem_names": roots,
        "definition_names": [],
        "permitted_axioms": AXIOMS,
    }
    with TemporaryDirectory() as folder:
        path = Path(folder) / "comparator.json"
        path.write_text(json.dumps(config), encoding="utf-8")
        result = subprocess.run(
            ["lake", "comparator", "--config", path,
             "--challenge-from-export", frozen, "--solution-from-export", solution],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            raise ComparisonError(result.stdout.strip() or f"comparator exited with {result.returncode}")


def freeze(folder: Path, demand: Demand) -> Path:
    """Bind the entire set of roots and their Lean export into one reader-owned artifact."""
    raw = challenge(folder, demand.imports, demand.closed())
    result = folder / "frozen.demand"
    header = {"version": 1, "roots": list(demand.targets)}
    with result.open("xb") as stream, raw.open("rb") as source:
        stream.write((json.dumps(header) + "\n").encode())
        shutil.copyfileobj(source, stream)
    return result


def unpack(folder: Path, frozen: Path) -> tuple[tuple[str, ...], Path]:
    """Only a trusted reader supplies this file. The submission is an ordinary Lean export."""
    raw = folder / "challenge.ndjson"
    with frozen.open("rb") as stream, raw.open("xb") as out:
        header = json.loads(stream.readline())
        if (not isinstance(header, dict) or header.keys() != {"version", "roots"}
                or type(header["version"]) is not int or header["version"] != 1
                or not header["roots"]):
            raise ValueError("[proof.frozen] expected a version 1 demand with closed roots")
        roots = names(header["roots"])
        shutil.copyfileobj(stream, out)
    return roots, raw


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    actions = cli.add_subparsers(dest="action", required=True)
    prepare = actions.add_parser("freeze", help="build the independent demand")
    prepare.add_argument("manifest", type=Path, help="trusted reader manifest")
    prepare.add_argument("challenge", type=Path, help="new file for the frozen demand")
    verify = actions.add_parser("verify", help="require every closed root")
    verify.add_argument("challenge", type=Path, help="reader's frozen demand")
    verify.add_argument("solution", type=Path, help="submitted Lean export")
    args = cli.parse_args()
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        if args.action == "freeze":
            result = freeze(folder, Demand.read(args.manifest))
            publish([(result, args.challenge)])
            print(f"challenge {digest(result)}  {args.challenge}")
        else:
            frozen = snapshot(folder, args.challenge, "frozen.demand")
            solution = snapshot(folder, args.solution, "solution.ndjson")
            roots, raw = unpack(folder, frozen)
            compare(roots, raw, solution)
            print(f"verified {digest(solution)} against {digest(frozen)}")
            for root in roots:
                print(f"closed {root}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError, ComparisonError, ValueError) as error:
        sys.exit(f"proof gate failed: {error}")
