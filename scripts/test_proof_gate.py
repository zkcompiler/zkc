#!/usr/bin/env python3
"""Build-free checks of the commands and integration tests at the actual Lean exports."""

from __future__ import annotations

from dataclasses import replace
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from assemble_proofs import (
    Answer, Catalog, Plan, Route, assemble, claims, derive, requests, select, solution,
)
from proof_gate import (
    AXIOMS, ComparisonError, Demand, build, challenge, compare, elaborate, export, freeze,
    imports, publish, unpack,
)

CLI = [sys.executable, "scripts/assemble_proofs.py"]
GATE = [sys.executable, "scripts/proof_gate.py"]
EXAMPLES = Path("proofs/examples")
FIELD = [EXAMPLES / "equal-ratio.toml", EXAMPLES / "field-rules.toml"]
SPLIT = [EXAMPLES / "split.toml", EXAMPLES / "split-rules.toml"]
ROUNDS = [EXAMPLES / "rounds.toml", EXAMPLES / "round-rules.toml"]
DEMAND = Demand.read(FIELD[0])
CATALOG = Catalog.read(FIELD[1])
ANSWERS, _ = select(DEMAND.inputs, CATALOG, [], [])
SOUND, COMPLETE = DEMAND.targets
AUTHOR = Path("proofs/QuodProofsTests/EqualRatio/Author.lean")
UNIQUE = "QuodProofsTests.EqualRatio.separate"
HONEST = """public theorem Answer.response : Requests.honest := by
  intro F inst g x r c
  rw [add_mul, mul_assoc]
"""


def both_answers() -> str:
    return AUTHOR.read_text(encoding="utf-8").replace(
        "QuodSchemes.EqualRatio.Algebra", "ProofRequests").replace(
        DEMAND.inputs["unique"], "Requests.unique") + "\n" + HONEST


def selected_names(path: Path) -> tuple[set[str], set[str]]:
    """Inspect the selected closure for regressions. Lake alone judges proofs and axioms."""
    names = {0: ""}
    declarations, axioms = set(), set()
    with path.open("rb") as stream:
        for line in stream:
            if not line.startswith((b'{"in":', b'{"thm":', b'{"def":', b'{"axiom":')):
                continue
            obj = json.loads(line)
            if "in" in obj:
                part = obj["str"] if "str" in obj else obj["num"]
                parent = names[part["pre"]]
                field = str(part.get("str", part.get("i")))
                names[obj["in"]] = f"{parent}.{field}" if parent else field
            else:
                key = next(iter(obj))
                name = names[obj[key]["name"]]
                (axioms if key == "axiom" else declarations).add(name)
    return declarations, axioms


class ProofCommands(unittest.TestCase):
    """These tests run without Lean, compiled modules or a sandbox."""

    def test_manifests(self) -> None:
        for spec, rules in (FIELD, ROUNDS, SPLIT):
            reader = Demand.read(spec)
            catalog = Catalog.read(rules)
            self.assertTrue(reader.targets and catalog.rules)
            self.assertFalse(set(reader.targets).intersection(catalog.rules))
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "bad.toml"
            for parser, source, label in (
                (Demand, "version = 2", "manifest"),
                (Demand, "unknown = 1", "manifest"),
                (Demand, "targets = {}", "demand"),
                (Demand, 'targets = {a="X", "a.conditional"="Y"}', "demand"),
                (Demand, 'targets = {a="X"}\ninputs = {x="Y", y="Y"}', "demand"),
                (Demand, 'targets = {a="X"}\nimports = ["../outside"]', "name"),
                (Demand, 'targets = {a="X"}\ninputs = {"p.q"="Y"}', "name"),
                (Catalog, 'rules = ["a", "a"]', "names"),
                (Catalog, 'rules = "a"', "names"),
                (Catalog, "answers = 0", "catalog"),
                (Catalog, 'answers = {a=["b"]}', "catalog"),
            ):
                body = source if source.startswith("version") else "version = 1\n" + source
                path.write_text(body, encoding="utf-8")
                with self.subTest(source=source), self.assertRaisesRegex(ValueError, "proof." + label):
                    parser.read(path)

    def test_reader_owns_all_roots(self) -> None:
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            frozen = folder / "frozen"
            for header in ({"version": 1, "roots": []}, {"version": 2, "roots": ["a"]},
                           {"version": 1, "roots": ["a"], "axioms": ["extra"]}):
                frozen.write_text(json.dumps(header) + "\n", encoding="utf-8")
                with TemporaryDirectory() as out, self.assertRaisesRegex(ValueError, "proof.frozen"):
                    unpack(Path(out), frozen)
            with self.assertRaisesRegex(ValueError, "proof.empty"):
                compare((), frozen, frozen)

    def test_missing_answer(self) -> None:
        selected = ["unique", str(AUTHOR), UNIQUE]
        empty = replace(CATALOG, answers={})
        self.assertEqual(select(DEMAND.inputs, empty, [], []), ({}, {}))
        answers, _ = select(DEMAND.inputs, empty, [], [selected])
        self.assertEqual(answers["unique"], Answer("LocalAnswer0", UNIQUE))
        self.assertEqual(select({"renamed": DEMAND.inputs["unique"]}, CATALOG, [], [])[0],
                         {"renamed": ANSWERS["unique"]})

    def test_conflicts(self) -> None:
        one = ["unique", str(AUTHOR), UNIQUE]
        for withheld, local in ((["unique"], [one]), ([], [one, one]), (["other"], []),
                                (["unique", "unique"], []), ([], [["other", *one[1:]]])):
            with self.subTest(case=(withheld, local)), self.assertRaisesRegex(ValueError, "proof.selection"):
                select(DEMAND.inputs, CATALOG, withheld, local)

    def test_answer_name(self) -> None:
        for name in ("", ".lemma", "two words", "f x", "a..b", "x\n#check True"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "proof.name"):
                select(DEMAND.inputs, CATALOG, [], [["unique", str(AUTHOR), name]])
        for name in ("Math.lemma'", "Απάντηση.μοναδικότητα"):
            answers, _ = select(DEMAND.inputs, CATALOG, [], [["unique", str(AUTHOR), name]])
            self.assertEqual(answers["unique"].theorem, name)

    def test_shared_input_and_independent_goals(self) -> None:
        demand = Demand((), {"A": "One", "B": "Two", "C": "Three"}, (),
                        {"x": "X", "y": "Y", "z": "Z"})
        plan = Plan({"A": Route(("x", "y", "z"), ()), "B": Route(("x",), ()),
                     "C": Route((), ())}, {})
        full, result = claims(demand, plan, {"y": Answer("Lib", "middle")})
        self.assertEqual(full[0].premises, ("X", "Y", "Z"))
        self.assertEqual([c.premises for c in result], [("X", "Z"), ("X",), ()])
        self.assertEqual([c.root for c in result], ["A.pending", "B.pending", "C"])

    def test_route_order(self) -> None:
        demand = Demand((), {"A": "One", "B": "Two"}, (), {"x": "X", "y": "Y"})
        plan = Plan({"B": Route(("y",), ()), "A": Route(("x",), ())}, {})
        source = solution(demand, plan, {"x": Answer("Lib", "left")})
        self.assertIn("A.conditional (@id Requests.x (@_root_.left))", source)
        self.assertIn("fun given_y => B.conditional (@id Requests.y (given_y))", source)

    def test_interrupted_copy(self) -> None:
        with TemporaryDirectory() as root:
            destination = Path(root) / "result"
            with patch("shutil.copyfileobj", side_effect=OSError("copy failed")), self.assertRaises(OSError):
                publish([(AUTHOR, destination)])
            self.assertEqual(list(Path(root).iterdir()), [])

    def test_late_collision(self) -> None:
        with TemporaryDirectory() as root:
            first = Path(root) / "result"
            second = Path(root) / "request"
            second.write_bytes(b"prior")
            with self.assertRaises(FileExistsError):
                publish([(AUTHOR, first), (AUTHOR, second)])
            self.assertEqual(list(Path(root).iterdir()), [second])
            self.assertEqual(second.read_bytes(), b"prior")
            publish([(AUTHOR, first)])
            self.assertEqual(first.read_bytes(), AUTHOR.read_bytes())


class ProofGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.folder = Path(tmp.name)
        reader = cls.folder / "reader"
        reader.mkdir()
        cls.frozen = freeze(reader, DEMAND)
        _, cls.raw = unpack(reader, cls.frozen)
        cls.plan = derive(cls.folder, DEMAND, CATALOG)
        elaborate(cls.folder, "ProofRequests", requests(DEMAND, cls.plan.expressions))
        cls.conditionals, results = claims(DEMAND, cls.plan, ANSWERS)
        cls.full = challenge(cls.folder, DEMAND.imports + DEMAND.math,
                             cls.conditionals + results)
        build("QuodSchemes.EqualRatio.Soundness", "QuodSchemes.EqualRatio.Completeness")

    def assemble(
        self, name: str, *args: str | Path, example: list[Path] = FIELD,
    ) -> tuple[Path, str, set[str]]:
        path = self.folder / f"{name}.ndjson"
        report = subprocess.check_output([*CLI, *example, "--out", path, *args], text=True)
        used, axioms = selected_names(path)
        self.assertEqual(axioms, set(AXIOMS))
        for root in Demand.read(example[0]).targets:
            self.assertIn(root + ".conditional", used)
        return path, report, used

    def rejected(self, submission: Path, expected: str) -> None:
        result = subprocess.run([*GATE, "verify", self.frozen, submission],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(expected, result.stdout)

    def test_defaults(self) -> None:
        path, report, used = self.assemble("default")
        self.assertNotIn("pending", report)
        for name in (*DEMAND.targets, *CATALOG.rules, *(a.theorem for a in ANSWERS.values())):
            self.assertIn(name, used)
        subprocess.run([*GATE, "verify", self.frozen, path], check=True)

    def test_registered_theorems(self) -> None:
        source = ("import QuodSchemes.EqualRatio.Soundness\n"
                  "import QuodSchemes.EqualRatio.Completeness\n")
        compare(tuple(DEMAND.targets), self.raw, self.candidate("Registered", source))
        # Importing the derivation beside the originals cannot supply an unused application.
        alongside = self.candidate("Alongside", "import ProofDerivation\n" + source)
        with self.assertRaisesRegex(ComparisonError, "Const not found in solution") as missing:
            compare(tuple(c.root for c in self.conditionals), self.full, alongside)
        self.assertIn(".conditional", str(missing.exception))

    def test_before_answers(self) -> None:
        conditionals, results = claims(DEMAND, self.plan, {})
        header = self.folder / "pending"
        header.mkdir()
        frozen = challenge(header, DEMAND.imports + DEMAND.math, conditionals + results)
        path = export(self.folder, "Pending", solution(DEMAND, self.plan, {}),
                      [c.root for c in results])
        compare(tuple(c.root for c in conditionals + results), frozen, path)
        used, axioms = selected_names(path)
        self.assertEqual(axioms, set(AXIOMS))
        for root in DEMAND.targets:
            self.assertIn(root + ".pending", used)
            self.assertNotIn(root, used)
        for key, answer in ANSWERS.items():
            self.assertIn("Requests." + key, used)
            self.assertNotIn(answer.theorem, used)

    def test_reject_before_loading_answers(self) -> None:
        # Replace the resolver's output with well-typed implications resting on an axiom.
        # The check must run before the application process even builds the answer modules.
        source = imports(["QuodProofs.Demand", *DEMAND.imports, *DEMAND.math])
        source += "\naxiom Conditional.unproved : False\n"
        for conditional in self.conditionals:
            source += f"{conditional.header()} False.elim Conditional.unproved\n"
        with TemporaryDirectory() as temp:
            folder = Path(temp)
            elaborate(folder, "ProofDerivation", source)
            with patch("assemble_proofs.derive", return_value=self.plan), \
                 patch("assemble_proofs.build") as loading, \
                 self.assertRaisesRegex(ComparisonError, "Illegal axiom detected: 'Conditional.unproved'"):
                assemble(folder, DEMAND, CATALOG, [], [])
            loading.assert_not_called()

    def test_changed_rendering(self) -> None:
        changed = self.plan.expressions | {"honest": self.plan.expressions["unique"]}
        with TemporaryDirectory() as folder, self.assertRaisesRegex(ValueError, "ProofRequests"):
            elaborate(Path(folder), "ProofRequests", requests(DEMAND, changed))

    def test_premature_answers(self) -> None:
        for bad in (ANSWERS["unique"].module, "QuodSchemes.EqualRatio.Completeness"):
            early = replace(CATALOG, imports=CATALOG.imports + (bad,))
            with TemporaryDirectory() as folder, self.assertRaisesRegex(ValueError, "proof.premature"):
                derive(Path(folder), DEMAND, early)

    def test_withhold_and_resume(self) -> None:
        request = self.folder / "FieldRequest.lean"
        partial, report, used = self.assemble("partial", "--without", "unique",
                                               "--requests", request)
        self.assertIn("1 pending", report)
        self.assertIn(request.read_text(encoding="utf-8"), report)
        self.assertIn("def Requests.unique", report)
        self.assertNotIn("def Requests.honest", report)
        self.assertIn(SOUND + ".pending", used)
        self.assertNotIn(ANSWERS["unique"].theorem, used)
        self.assertIn(COMPLETE, used)
        self.reject_missing(partial, SOUND)

        _, report, used = self.assemble("resumed", "--answer", "unique", AUTHOR, UNIQUE)
        self.assertIn(UNIQUE, used)
        self.assertNotIn(ANSWERS["unique"].theorem, used)
        self.assertNotIn("pending", report)
        for root in DEMAND.targets:
            self.assertIn(root, used)

    def reject_missing(self, path: Path, root: str) -> None:
        self.rejected(path, "Const not found in solution: '" + root + "'")

    def test_answer_printed_request(self) -> None:
        partial, report, used = self.assemble("other", "--without", "honest")
        self.assertIn("1 pending", report)
        self.assertIn("Requests.honest", used)
        self.assertNotIn(ANSWERS["honest"].theorem, used)
        self.assertIn(SOUND, used)
        self.reject_missing(partial, COMPLETE)

        author = self.folder / "Answer.lean"
        source = both_answers()
        author.write_text(source, encoding="utf-8")
        _, report, used = self.assemble("supplied", "--answer", "honest", author, "Answer.response")
        self.assertEqual(author.read_text(encoding="utf-8"), source)
        self.assertIn("Answer.response", used)
        self.assertNotIn(UNIQUE, used)
        self.assertIn(ANSWERS["unique"].theorem, used)
        self.assertNotIn(ANSWERS["honest"].theorem, used)
        self.assertNotIn("pending", report)

        author.write_text("module\npublic theorem Answer.response : True := trivial\n",
                          encoding="utf-8")
        stale = self.folder / "stale.ndjson"
        result = subprocess.run(
            [*CLI, *FIELD, "--answer", "honest", author, "Answer.response", "--out", stale],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        self.assertEqual(result.returncode, 1, result.stdout)
        for part in ("proof.answer.type", "Answer.response", str(author)):
            self.assertIn(part, result.stdout)
        self.assertFalse(stale.exists())

    def test_answer_ownership(self) -> None:
        elaborate(self.folder, "First", AUTHOR.read_text(encoding="utf-8"))
        elaborate(self.folder, "Second", "module\npublic import ProofRequests\n\n" + HONEST)
        elaborate(self.folder, "Both", both_answers())
        elaborate(self.folder, "Assumption", "module\npublic import ProofRequests\n"
                  "public axiom Answer.response : Requests.honest\n")
        for left, right, refusal in (
            ("Second", "First", "origin"),
            ("Both", "Second", "origin"),
            ("First", "Assumption", "theorem"),
        ):
            answers = {"unique": Answer(left, UNIQUE), "honest": Answer(right, "Answer.response")}
            with self.subTest(modules=(left, right)), self.assertRaisesRegex(
                    ValueError, "proof.answer." + refusal):
                elaborate(self.folder, "Mismatched", solution(DEMAND, self.plan, answers))

    def test_preserve_existing_file(self) -> None:
        path = self.folder / "unused.ndjson"
        request = self.folder / "Existing.lean"
        request.write_text("-- existing request\n", encoding="utf-8")
        result = subprocess.run(
            [*CLI, *FIELD, "--without", "honest", "--out", path, "--requests", request],
            capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn("expected a new file", result.stderr)
        self.assertEqual(request.read_text(encoding="utf-8"), "-- existing request\n")
        self.assertFalse(path.exists())

    def test_challenge_is_not_a_solution(self) -> None:
        self.rejected(self.raw, "Illegal axiom detected: 'sorryAx'")

    def candidate(self, module: str, source: str) -> Path:
        return export(self.folder, module, source, list(DEMAND.targets))

    def test_exchanged_true_goals(self) -> None:
        source = solution(DEMAND, self.plan, ANSWERS).replace(f"theorem {SOUND} :", "theorem Replacement :")
        source = source.replace(f"theorem {COMPLETE} :", f"theorem {SOUND} :")
        source = source.replace("theorem Replacement :", f"theorem {COMPLETE} :")
        swapped = self.candidate("Swapped", source)
        subprocess.run(["lake", "check", "--from-export", swapped], check=True)
        self.rejected(swapped, "theorem statement do not match")

    def test_hidden_assumption(self) -> None:
        source = solution(DEMAND, self.plan, ANSWERS).replace(
            "open Lean Meta", f"axiom Assumed.unique : {DEMAND.inputs['unique']}\n\nopen Lean Meta")
        source = source.replace("@_root_." + ANSWERS["unique"].theorem, "Assumed.unique")
        self.rejected(self.candidate("Assumed", source), "Illegal axiom detected: 'Assumed.unique'")

    def test_extra_premise_under_closed_name(self) -> None:
        source = "import ProofDerivation\n"
        for claim in self.conditionals:
            closed = replace(claim, root=claim.root.removesuffix(".conditional"))
            source += f"{closed.header()} {claim.root}\n"
        self.rejected(self.candidate("Weaker", source), "theorem statement do not match")

    def test_impossible_premises(self) -> None:
        source = "import QuodProofs.Demand\nimport QuodProofs.EqualRatio\n"
        for law in DEMAND.inputs.values():
            source += f"def {law} : Prop := False\n"
        for claim in self.conditionals:
            source += f"{claim.header()} fun h => False.elim h\n"
        roots = tuple(c.root for c in self.conditionals)
        vacuous = export(self.folder, "Impossible", source, list(roots))
        subprocess.run(["lake", "check", "--from-export", vacuous], check=True)
        with self.assertRaises(ComparisonError) as failure:
            compare(roots, self.full, vacuous)
        self.assertIn("Const does not match between challenge and target", str(failure.exception))
        self.assertTrue(any(law in str(failure.exception) for law in DEMAND.inputs.values()))

    def test_changed_definition(self) -> None:
        source = Path("schemes/QuodSchemes/EqualRatio/Spec.lean").read_text(encoding="utf-8")
        body = "(assembly F).statement names (scheme (Fintype.card F)) position"
        self.assertEqual(source.count(body), 1)
        source = source.replace(body, body + " ∨ True")
        targets = Path("proofs/QuodProofs/EqualRatio.lean").read_text(encoding="utf-8")
        source = source.replace("module\n", "module\npublic meta import QuodProofs.Demand\n", 1)
        source += targets[targets.index("namespace QuodProofs.EqualRatio"):]
        for claim in DEMAND.closed():
            source += f"\npublic {claim.header()} by\n  intros\n  exact Or.inr trivial\n"
        altered = self.candidate("Altered", source)
        subprocess.run(["lake", "check", "--from-export", altered], check=True)
        self.rejected(altered, "Const does not match between challenge and target "
                               "'QuodSchemes.EqualRatio.statement'")

    def test_split_law(self) -> None:
        # The same completeness endpoint is now two applications deep. Keep the second
        # input supplied as the first varies, then do the converse.
        for key in ("associate", "distribute"):
            path, report, used = self.assemble(key, "--without", key, example=SPLIT)
            self.assertIn("1 pending", report)
            self.assertEqual(report.count("def Requests." + key), 1)
            self.assertEqual(report.count(" requires " + key), 2)
            self.assertEqual(report.count("QuodProofsTests.Application.Laws.response"), 3)
            self.assertIn(COMPLETE + ".pending", used)
            self.assertIn("Examples.bothFields.pending", used)
            self.assertIn("QuodProofsTests.Application.Laws.response", used)
            self.assertNotIn("QuodProofsTests.Application.Laws." + key, used)
            self.assertNotIn(ANSWERS["honest"].theorem, used)
            with self.assertRaisesRegex(ComparisonError, "Const not found in solution"):
                compare((COMPLETE,), self.raw, path)
        file = self.folder / "TwoLaws.lean"
        file.write_text(
            "module\npublic import ProofRequests\n"
            "public theorem User.left : Requests.distribute := by\n"
            "  intro F inst a b c\n  exact add_mul a b c\n"
            "public theorem User.right : Requests.associate := by\n"
            "  intro F inst a b c\n  exact mul_assoc a b c\n", encoding="utf-8")
        closed, _, used = self.assemble("split", "--answer", "distribute", file, "User.left",
                                       "--answer", "associate", file, "User.right", example=SPLIT)
        self.assertTrue({"User.left", "User.right", COMPLETE, "Examples.bothFields"} <= used)
        compare((COMPLETE,), self.raw, closed)
        self.reject_missing(closed, SOUND)

    def test_standalone_reader(self) -> None:
        # In a fresh Lake root no scheme or third-party package can accidentally
        # provide an elaborator or instance needed by the reader or resolver.
        with TemporaryDirectory() as temp:
            root = Path(temp)
            shutil.copyfile("lean-toolchain", root / "lean-toolchain")
            (root / "QuodProofs").mkdir()
            for name in ("Demand", "Application"):
                path = Path("QuodProofs") / f"{name}.lean"
                shutil.copyfile(Path("proofs") / path, root / path)
            (root / "lakefile.toml").write_text(
                'name = "isolated"\n[[lean_lib]]\nname = "QuodProofs"\n'
                '[[lean_lib]]\nname = "Client"\n', encoding="utf-8")
            (root / "Client.lean").write_text(
                "module\n@[expose] public def Share : Prop := ∀ P : Prop, P → P ∧ P\n",
                encoding="utf-8")
            (root / "reader.toml").write_text(
                'version = 1\nimports = ["Client"]\n[targets]\nresult = "Share"\n',
                encoding="utf-8")
            (root / "rules.toml").write_text('version = 1\nrules = ["And.intro"]\n',
                                             encoding="utf-8")
            output = subprocess.check_output(
                [sys.executable, Path(CLI[1]).absolute(), "reader.toml", "rules.toml"],
                text=True, cwd=root)
            self.assertIn("result closed", output)
            self.assertIn("rules: And.intro", output)

    def test_new_reader_without_defaults(self) -> None:
        # No per-target entry in the catalog. A third permitted input is irrelevant.
        reader, rules = self.folder / "Reader.toml", self.folder / "Rules.toml"
        spec = SPLIT[0].read_text(encoding="utf-8").replace(COMPLETE, "New.single")
        spec = spec.replace("Examples.bothFields", "New.double").replace("associate =", "again =")
        reader.write_text(spec + f'ignored = "{DEMAND.inputs["unique"]}"\n', encoding="utf-8")
        rules.write_text(SPLIT[1].read_text(encoding="utf-8").split("[answers]")[0],
                         encoding="utf-8")
        _, report, used = self.assemble("renamed", example=[reader, rules])
        self.assertIn("2 pending", report)
        self.assertEqual(report.count("requires again, distribute"), 2)
        self.assertEqual(report.count("def Requests."), 2)
        self.assertNotIn("ignored", report)
        self.assertTrue({"New.single.pending", "New.double.pending"} <= used)
        self.assertNotIn(COMPLETE, used)
        self.assertNotIn("Requests.ignored", used)

    def test_sequence_and_iteration(self) -> None:
        _, report, used = self.assemble("rounds", example=ROUNDS)
        self.assertIn("All 4 targets verified", report)
        for rule in Catalog.read(ROUNDS[1]).rules:
            if rule not in ("Nonempty.intro", "Exists.intro"):
                self.assertIn(rule, used)
        self.assertFalse(any(s.startswith("QuodSchemes.EqualRatio.") for s in used))


if __name__ == "__main__":
    unittest.main(verbosity=2)
