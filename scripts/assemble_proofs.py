#!/usr/bin/env python3
"""Apply the equal-ratio rules in a trusted checkout. Only use your own local proof files.

The default selects the two library proofs. Withhold a proof to check and display its
mathematical premise. Supply a local Lean file and declaration to use it instead.
Use proof_gate.py verify for untrusted exports.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from proof_gate import (
    GOALS, ComparisonError, build, compare, digest, elaborate, export,
    freeze, lake_env, publish, snapshot,
)


@dataclass(frozen=True)
class Answer:
    module: str
    theorem: str


DEFAULTS = {
    "soundness": Answer("QuodSchemes.EqualRatio.Algebra.UniqueChallenge",
                        "QuodSchemes.EqualRatio.unique_challenge"),
    "completeness": Answer("QuodSchemes.EqualRatio.Algebra.HonestResponse",
                           "QuodSchemes.EqualRatio.honest_response"),
}


def select(
    library: dict[str, Answer], withheld: list[str], supplied: list[list[str]],
) -> tuple[dict[str, Answer], dict[Path, str]]:
    """Only the reader fixes the goals. A missing library entry can still receive an answer."""
    local: dict[str, Answer] = {}
    authors: dict[Path, str] = {}
    for key, path, theorem in supplied:
        if key not in GOALS or key in withheld or key in local:
            raise ValueError(f"[proof.selection] unknown or conflicting selection for {key}")
        if not all(re.fullmatch(r"[^\W\d][\w']*", part) for part in theorem.split(".")):
            raise ValueError("[proof.answer.name] supply a qualified theorem name")
        module = authors.setdefault(Path(path).resolve(strict=True), f"LocalAnswer{len(authors)}")
        local[key] = Answer(module, theorem)
    available = library | local
    return {k: available[k] for k in GOALS if k in available and k not in withheld}, authors


def render() -> dict[str, str]:
    """Ask Lean for the actual domains of the selected rules, before loading answers."""
    names = ", ".join(f"`QuodProofs.EqualRatio.{key}" for key in GOALS)
    source = f"""module
import QuodProofs.EqualRatio
meta import Lean
open Lean Meta in
run_meta do
  let requests ← [{names}].mapM fun name => do
    let premise ← mkAppM `QuodProofs.Application.premise #[mkConst name]
    return toString (← ppExpr (← whnf premise))
  IO.println (toJson requests).compress
"""
    result = subprocess.run(["lean", "--stdin"], input=source, env=lake_env(),
                            text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise ValueError(f"[proof.render] {result.stdout.strip()}")
    return dict(zip(GOALS, json.loads(result.stdout), strict=True))


def requests(expressions: dict[str, str]) -> str:
    """A module of propositions, never declarations claiming the missing results."""
    parts = ["module", "public import QuodSchemes.EqualRatio.Algebra", ""]
    for key, expression in expressions.items():
        parts.extend([f"/-- Used by `{GOALS[key].root}`. -/",
                      f"@[expose] public def Requests.{key} : Prop :=",
                      expression, ""])
    return "\n".join(parts)


def applications() -> str:
    """The same checked implications serve both partial and complete submissions."""
    parts = ["module", "public import QuodProofs.EqualRatio", "import EqualRatioRequests",
             "", "open OracleSpec OracleComp", ""]
    for key, goal in GOALS.items():
        parts.extend([f"public {goal.header(True)}",
                      f"  QuodProofs.EqualRatio.{key}.present Requests.{key} rfl", ""])
    return "\n".join(parts)


def solution(answers: dict[str, Answer]) -> str:
    """Require the named file to own each proof, even when several files are in scope."""
    parts = ["import EqualRatioApplications"]
    if not answers:
        return "\n".join(parts) + "\n"
    parts.extend(f"import {name}" for name in dict.fromkeys(a.module for a in answers.values()))
    selections = ",\n      ".join(
        f"(`{answer.module}, `{answer.theorem}, `{GOALS[key].law})"
        for key, answer in answers.items())
    # Lean can import the same theorem from two modules. The first proof would win.
    # Inspect declarations in the full environment, where theorem bodies are available.
    parts.append(f"""import Lean

open Lean Meta in
run_meta do
  let env ← getEnv
  for (owner, proof, law) in [
      {selections}] do
    let mut sources := #[]
    for source in env.header.moduleNames, data in env.header.moduleData do
      if data.constNames.contains proof then sources := sources.push source
    unless sources == #[owner] do
      throwError "[proof.answer.origin] Expected {{proof}} in {{owner}} alone, found {{sources}}"
    let some (.thmInfo info) := env.find? proof
      | throwError "[proof.answer.theorem] Expected a theorem at {{proof}}"
    unless ← isDefEq info.type (mkConst law) do
      throwError "[proof.answer.type] Expected {{proof}} to prove {{law}}, got {{info.type}}"

open OracleSpec OracleComp
""")
    for key, answer in answers.items():
        goal = GOALS[key]
        parts.extend([goal.header(False), f"  {goal.name(True)} (@_root_.{answer.theorem})", ""])
    return "\n".join(parts)


def prepare(folder: Path, expressions: dict[str, str]) -> None:
    """Check the entire author interface before elaborating any answer files."""
    elaborate(folder, "EqualRatioRequests", requests(expressions))
    elaborate(folder, "EqualRatioApplications", applications())


def endpoints(answers: dict[str, Answer]) -> list[str]:
    """Export one result per goal. An unused implication must not be added as a root."""
    return [goal.name(key not in answers) for key, goal in GOALS.items()]


def assemble(folder: Path, answers: dict[str, Answer], authors: dict[Path, str]) -> tuple[Path, str]:
    """Keep the author interface stable even when other goals acquire library proofs."""
    library = [a.module for a in answers.values() if a.module not in authors.values()]
    build("QuodProofs.EqualRatio", *library)
    expressions = render()
    prepare(folder, expressions)
    for path, module in authors.items():
        elaborate(folder, module, path.read_text(encoding="utf-8"), origin=path)
    try:
        result = export(folder, "EqualRatioSolution", solution(answers), endpoints(answers))
    except ValueError as error:
        sources = "".join(f"\n{module} = {path}" for path, module in authors.items())
        raise ValueError(f"{error}{sources}") from error
    return result, requests({k: text for k, text in expressions.items() if k not in answers})


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--challenge", type=Path, help="reader's frozen export (default: freeze first)")
    cli.add_argument("--out", type=Path, help="save the checked export to a new file")
    cli.add_argument("--requests", type=Path, help="write the pending propositions to a new Lean file")
    cli.add_argument("--without", choices=GOALS, action="append", default=[],
                     help="check a conditional theorem for this goal")
    cli.add_argument("--answer", metavar=("GOAL", "FILE", "THEOREM"), nargs=3, action="append",
                     default=[], help="supply a trusted local proof of the requested field law")
    args = cli.parse_args()
    try:
        answers, authors = select(DEFAULTS, args.without, args.answer)
    except ValueError as error:
        cli.error(str(error))

    pending = frozenset(GOALS.keys() - answers.keys())
    if args.requests and not pending:
        cli.error("--requests needs a pending goal")
    if args.out and args.requests and args.out.resolve() == args.requests.resolve():
        cli.error("use separate files for the export and the requests")
    # Fail early on a stale destination. Publication still checks each name.
    for output in (args.out, args.requests):
        if output and (output.exists() or output.is_symlink() or not output.parent.is_dir()):
            cli.error(f"expected a new file in an existing directory: {output}")
    with TemporaryDirectory() as reader, TemporaryDirectory() as temp:
        folder = Path(temp)
        challenge = (snapshot(Path(reader), args.challenge, "challenge.ndjson")
                     if args.challenge else freeze(Path(reader)))
        result, printed = assemble(folder, answers, authors)
        compare(challenge, result, pending=pending)
        outputs = [(result, args.out)] if args.out else []
        if args.requests:
            request = folder / "Pending.lean"
            request.write_text(printed, encoding="utf-8")
            outputs.append((request, args.requests))
        publish(outputs)
        print(f"challenge {digest(challenge)}\nsubmission {digest(result)}")
        for key, goal in GOALS.items():
            if key in pending:
                print(f"{key} conditional: {goal.name(True)} requires {goal.law}")
            else:
                print(f"{key} closed: {goal.root} via {answers[key].theorem}")
        if pending:
            print(f"{len(pending)} pending. This export does not meet the closed demand.\n")
            print(printed)
        else:
            print("Both registered goals verified.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError, ComparisonError, ValueError) as error:
        sys.exit(f"assembly failed: {error}")
