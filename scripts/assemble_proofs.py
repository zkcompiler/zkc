#!/usr/bin/env python3
"""Apply the equal-ratio rules in a trusted checkout. Only use your own local proof files.

The default selects the two library proofs. Withhold a proof to check and display its
mathematical premise. Supply a local Lean file and declaration to use it instead.
Use proof_gate.py verify for untrusted exports.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from proof_gate import (
    GOALS, ComparisonError, build, compare, digest, elaborate, export, freeze, snapshot, store,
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
            raise ValueError(f"unknown or conflicting selection for {key}")
        if not re.fullmatch(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*", theorem):
            raise ValueError("supply a qualified theorem name")
        module = authors.setdefault(Path(path).resolve(strict=True), f"LocalAnswer{len(authors)}")
        local[key] = Answer(module, theorem)
    available = library | local
    return {k: available[k] for k in GOALS if k in available and k not in withheld}, authors


def render(law: str) -> str:
    """Read only the mathematical declaration. The consumer rechecks the printed expression."""
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=f"import QuodSchemes.EqualRatio.Algebra\n#print {law}\n",
        text=True, stdout=subprocess.PIPE, check=True)
    header = f"def {law} : Prop :="
    if not result.stdout.startswith(header):
        raise ValueError(f"expected a mathematical proposition at {law}")
    return result.stdout.removeprefix(header).strip()


def requests(expressions: dict[str, str]) -> str:
    """A module of propositions, never declarations claiming the missing results."""
    parts = ["module", "public import QuodSchemes.EqualRatio.Algebra", ""]
    for key, expression in expressions.items():
        parts.extend([f"/-- Used by `{GOALS[key].root}`. -/",
                      f"@[expose] public def Requests.{key} : Prop :=",
                      expression, ""])
    return "\n".join(parts)


def solution(answers: dict[str, Answer]) -> str:
    imports = ["QuodProofs.EqualRatio"]
    if answers.keys() != GOALS.keys():
        imports.append("EqualRatioRequests")
    imports.extend(answer.module for answer in answers.values())
    parts = [f"import {name}" for name in dict.fromkeys(imports)]
    parts += ["", "open OracleSpec OracleComp", ""]
    for key, goal in GOALS.items():
        application = f"QuodProofs.EqualRatio.{key}"
        parts.append(goal.header(key not in answers))
        if key in answers:
            parts.append(f"  {application}.finish {answers[key].theorem}")
        else:
            # The header fixes the public law. The application fixes the actual premise.
            parts.append(f"  {application}.present Requests.{key} rfl")
        parts.append("")
    return "\n".join(parts)


def assemble(folder: Path, answers: dict[str, Answer], authors: dict[Path, str]) -> tuple[Path, str]:
    """Regenerate the math-only imports before elaborating any answer files."""
    provided = {key for key, answer in answers.items() if answer.module in authors.values()}
    build("QuodProofs.EqualRatio", *(a.module for k, a in answers.items() if k not in provided))
    expressions = {k: render(g.law) for k, g in GOALS.items() if k not in answers or k in provided}
    if expressions:
        elaborate(folder, "EqualRatioRequests", requests(expressions))
    for path, module in authors.items():
        elaborate(folder, module, path.read_text(encoding="utf-8"))
    names = [goal.name(key not in answers) for key, goal in GOALS.items()]
    result = export(folder, "EqualRatioSolution", solution(answers), names)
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
    # Catch a stale request path before writing its companion export. The final
    # writes still use exclusive creation in case a path changes during the build.
    for output in (args.out, args.requests):
        if output and (output.exists() or output.is_symlink() or not output.parent.is_dir()):
            cli.error(f"expected a new file in an existing directory: {output}")
    with TemporaryDirectory() as reader, TemporaryDirectory() as temp:
        folder = Path(temp)
        challenge = (snapshot(Path(reader), args.challenge, "challenge.ndjson")
                     if args.challenge else freeze(Path(reader)))
        result, printed = assemble(folder, answers, authors)
        compare(challenge, result, pending)
        if args.out:
            store(result, args.out)
        if args.requests:
            with args.requests.open("x", encoding="utf-8") as output:
                output.write(printed)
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
