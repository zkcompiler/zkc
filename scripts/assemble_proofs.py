#!/usr/bin/env python3
"""Assemble a reader's targets using a catalog of constructors and optional math proofs.

This command elaborates trusted local Lean sources. Use proof_gate.py verify to check an
untrusted export. Withhold an input by key or supply its proof from a local file.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from proof_gate import (
    Claim, ComparisonError, Demand, build, challenge, compare, digest, elaborate, export, export_module,
    ident, imports, manifest, names, publish,
)


@dataclass(frozen=True)
class Answer:
    module: str
    theorem: str


@dataclass(frozen=True)
class Catalog:
    imports: tuple[str, ...]
    rules: tuple[str, ...]
    answers: dict[str, Answer]

    @classmethod
    def read(cls, path: Path) -> Catalog:
        data = manifest(path, {"imports", "rules", "answers"})
        table = data.get("answers", {})
        if not isinstance(table, dict):
            raise ValueError("[proof.catalog] expected an answer table")
        answers = {}
        for law, pair in table.items():
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValueError("[proof.catalog] expected a module and a theorem")
            answers[ident(law)] = Answer(ident(pair[0]), ident(pair[1]))
        return cls(names(data.get("imports", [])), names(data.get("rules")), answers)


@dataclass(frozen=True)
class Route:
    keys: tuple[str, ...]
    rules: tuple[str, ...]


@dataclass(frozen=True)
class Plan:
    routes: dict[str, Route]
    expressions: dict[str, str]


def select(
    inputs: dict[str, str], catalog: Catalog, withheld: list[str], supplied: list[list[str]],
) -> tuple[dict[str, Answer], dict[Path, str]]:
    """An input can occur more than once, in any number of goals. Answer it once."""
    if len(set(withheld)) != len(withheld) or not set(withheld) <= inputs.keys():
        raise ValueError("[proof.selection] unknown or repeated input")
    local: dict[str, Answer] = {}
    authors: dict[Path, str] = {}
    for key, path, theorem in supplied:
        if key not in inputs or key in withheld or key in local:
            raise ValueError(f"[proof.selection] unknown or conflicting selection for {key}")
        module = authors.setdefault(Path(path).resolve(strict=True), f"LocalAnswer{len(authors)}")
        local[key] = Answer(module, ident(theorem))
    answers = {k: catalog.answers[law] for k, law in inputs.items()
               if law in catalog.answers and k not in withheld}
    return answers | local, authors


def quoted(values: tuple[str, ...]) -> str:
    return "#[" + ", ".join("`" + value for value in values) + "]"


def derive(folder: Path, demand: Demand, catalog: Catalog) -> Plan:
    """Create real implications in Lean, before loading any answer module."""
    modules = ("QuodProofs.Application", *demand.imports, *demand.math, *catalog.imports)
    build(*dict.fromkeys(modules))
    targets = ",\n    ".join(f"(`{root}, `{target})" for root, target in demand.targets.items())
    defaults = tuple(dict.fromkeys(a.theorem for a in catalog.answers.values()))
    source = imports([*modules, "Lean"]) + f"""
open Lean Meta

run_meta do
  let targets : Array (Name × Name) := #[{targets}]
  let laws : Array Name := {quoted(tuple(demand.inputs.values()))}
  let rules : Array Name := {quoted(catalog.rules)}
  let answers : Array Name := {quoted(defaults)}
  for name in targets.map Prod.fst ++ answers do
    if (← getEnv).contains name then
      throwError "[proof.premature] solution {{name}} already in scope"
  let routes ← targets.mapM fun (root, target) => do
    let plan ← try
      QuodProofs.derive (← QuodProofs.proposition target) laws rules
    catch error => throwError "deriving {{root}} from {{target}}\\n{{error.toMessageData}}"
    addDecl (.thmDecl {{
      name := root.str "conditional", levelParams := [],
      type := plan.type, value := plan.value }})
    return (plan.inputs, plan.rules)
  let used := laws.filter fun law => routes.any fun route => route.1.contains law
  let printed ← used.mapM fun law => do
    return (law, toString (← ppExpr (← QuodProofs.proposition law)))
  IO.println (toJson (routes, printed)).compress
"""
    routes, printed = json.loads(elaborate(folder, "ProofDerivation", source))
    keys = {law: key for key, law in demand.inputs.items()}
    used = {root: Route(tuple(keys[law] for law in laws), tuple(rules))
            for root, (laws, rules) in zip(demand.targets, routes, strict=True)}
    return Plan(used, {keys[law]: text for law, text in printed})


def requests(demand: Demand, expressions: dict[str, str]) -> str:
    """The printed formulas must elaborate in the math vocabulary alone and agree by rfl."""
    parts = ["module", *(f"public import {m}" for m in demand.math), ""]
    for key, expression in expressions.items():
        parts.extend([f"@[expose] public def Requests.{key} : Prop :=", expression, "",
                      f"example : Requests.{key} = {demand.inputs[key]} := rfl", ""])
    return "\n".join(parts)


def claims(
    demand: Demand, plan: Plan, answers: dict[str, Answer],
) -> tuple[list[Claim], list[Claim]]:
    """Reconstruct the checked interfaces using only the reader's names for types."""
    conditionals = []
    results = []
    for root, target in demand.targets.items():
        keys = plan.routes[root].keys
        laws = tuple(demand.inputs[k] for k in keys)
        missing = tuple(demand.inputs[k] for k in keys if k not in answers)
        conditionals.append(Claim(root + ".conditional", target, laws))
        results.append(Claim(root + ".pending" if missing else root, target, missing))
    return conditionals, results


def check_answers(demand: Demand, answers: dict[str, Answer]) -> str:
    """Lean can merge equal theorems. Check every declaring module in the full environment."""
    if not answers:
        return ""
    selections = ",\n      ".join(
        f"(`{answer.module}, `{answer.theorem}, `{demand.inputs[key]})"
        for key, answer in answers.items())
    return imports([a.module for a in answers.values()]) + f"""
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
    unless info.levelParams.isEmpty && (← isDefEq info.type (mkConst law)) do
      throwError "[proof.answer.type] Expected {{proof}} to prove {{law}}, got {{info.type}}"
"""


def solution(demand: Demand, plan: Plan, answers: dict[str, Answer]) -> str:
    """Apply each derived term at the original argument positions, leaving holes as binders."""
    source = "import ProofDerivation\nimport ProofRequests\nimport Lean\n"
    source += check_answers(demand, answers)
    _, results = claims(demand, plan, answers)
    for root, result in zip(demand.targets, results, strict=True):
        params, args = [], []
        for key in plan.routes[root].keys:
            if key in answers:
                arg = "@_root_." + answers[key].theorem
            else:
                arg = "given_" + key
                params.append(arg)
            args.append(f"(@id Requests.{key} ({arg}))")
        binders = f"fun {' '.join(params)} => " if params else ""
        term = " ".join([root + ".conditional", *args])
        source += f"\n{result.header()}\n  {binders}{term}\n"
    return source


def assemble(
    folder: Path, demand: Demand, catalog: Catalog, withheld: list[str], supplied: list[list[str]],
) -> tuple[Path, dict[str, str]]:
    plan = derive(folder, demand, catalog)
    used = {key for route in plan.routes.values() for key in route.keys}
    inputs = {k: v for k, v in demand.inputs.items() if k in used}
    answers, authors = select(inputs, catalog, withheld, supplied)
    pending = {k: plan.expressions[k] for k in inputs if k not in answers}
    conditionals, results = claims(demand, plan, answers)
    required = conditionals + results

    # A fresh Lean process sees only the reader's definitions. In particular the names
    # proposed by resolution can select assumptions but cannot supply their meanings.
    with TemporaryDirectory() as reader:
        frozen = challenge(Path(reader), demand.imports + demand.math, required)
        elaborate(folder, "ProofRequests", requests(demand, plan.expressions))
        if answers:
            # Require a clean derivation before building or elaborating any answer.
            roots = [c.root for c in conditionals]
            before = export_module(folder, "ProofDerivation", roots)
            compare(tuple(roots), frozen, before)
        library = {a.module for a in answers.values()} - set(authors.values())
        if library:
            build(*sorted(library))
        for path, module in authors.items():
            elaborate(folder, module, path.read_text(encoding="utf-8"), origin=path)
        try:
            result = export(folder, "ProofSolution", solution(demand, plan, answers),
                            [c.root for c in results])
        except ValueError as error:
            sources = "".join(f"\n{module} = {path}" for path, module in authors.items())
            raise ValueError(f"{error}{sources}") from error
        compare(tuple(c.root for c in required), frozen, result)
        print(f"challenge {digest(frozen)}\nsubmission {digest(result)}")

    for root, route in plan.routes.items():
        missing = [key for key in route.keys if key in pending]
        status = "requires " + ", ".join(missing) if missing else "closed"
        print(f"{root} {status}\n  rules: {', '.join(route.rules)}")
    for key, answer in answers.items():
        print(f"{key} via {answer.theorem}")
    return result, pending


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("demand", type=Path, help="reader's targets and permitted inputs")
    cli.add_argument("catalog", type=Path, help="available rules and answers")
    cli.add_argument("--out", type=Path, help="save the checked export to a new file")
    cli.add_argument("--requests", type=Path, help="write the pending propositions to a new Lean file")
    cli.add_argument("--without", metavar="KEY", action="append", default=[],
                     help="leave a mathematical input pending")
    cli.add_argument("--answer", metavar=("KEY", "FILE", "THEOREM"), nargs=3, action="append",
                     default=[], help="supply a trusted local proof of the requested proposition")
    args = cli.parse_args()
    demand = Demand.read(args.demand)
    catalog = Catalog.read(args.catalog)
    if args.out and args.requests and args.out.resolve() == args.requests.resolve():
        cli.error("use separate files for the export and the requests")
    for output in (args.out, args.requests):
        if output and (output.exists() or output.is_symlink() or not output.parent.is_dir()):
            cli.error(f"expected a new file in an existing directory: {output}")
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        result, pending = assemble(folder, demand, catalog, args.without, args.answer)
        if args.requests and not pending:
            cli.error("--requests needs a pending input")
        outputs = [(result, args.out)] if args.out else []
        if pending:
            printed = requests(demand, pending)
            if args.requests:
                request = folder / "Pending.lean"
                request.write_text(printed, encoding="utf-8")
                outputs.append((request, args.requests))
            print(f"{len(pending)} pending. This export does not meet the closed demand.\n")
            print(printed)
        else:
            print(f"All {len(demand.targets)} targets verified.")
        publish(outputs)


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError, ComparisonError, ValueError) as error:
        sys.exit(f"assembly failed: {error}")
