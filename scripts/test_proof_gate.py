#!/usr/bin/env python3
"""Integration controls for the frozen equal-ratio demand. Requires Lake's sandbox."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from assemble_proofs import DEFAULTS, select, solution
from proof_gate import AXIOMS, GOALS, ComparisonError, build, compare, export, freeze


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


class ProofSelection(unittest.TestCase):
    answer = ["soundness", "proofs/QuodProofsTests/EqualRatio/Author.lean",
              "QuodProofsTests.EqualRatio.separate"]

    def test_goal_without_a_library_entry(self) -> None:
        library = {"completeness": DEFAULTS["completeness"]}
        self.assertEqual(select(library, [], []), select(DEFAULTS, ["soundness"], []))
        self.assertEqual(select(library, [], [self.answer]), select(DEFAULTS, [], [self.answer]))
        self.assertEqual(select({}, [], []), ({}, {}))

    def test_conflicting_answers(self) -> None:
        with self.assertRaises(ValueError):
            select({}, ["soundness"], [self.answer])
        with self.assertRaises(ValueError):
            select({}, [], [self.answer, self.answer])


class ProofGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.folder = Path(tmp.name)
        cls.challenge = freeze(cls.folder)
        build("QuodProofs", "QuodProofsTests", "QuodSchemes.EqualRatio.Soundness",
              "QuodSchemes.EqualRatio.Completeness")

    def assemble(self, name: str, *args: str) -> tuple[Path, str, set[str]]:
        path = self.folder / f"{name}.ndjson"
        report = subprocess.check_output(
            [sys.executable, "scripts/assemble_proofs.py", "--challenge", self.challenge,
             "--out", path, *args], text=True)
        used, axioms = selected_names(path)
        self.assertEqual(axioms, set(AXIOMS))
        for rule in ("Soundness.of_unique_challenge", "Completeness.of_honest_response"):
            self.assertIn("QuodSchemes.EqualRatio." + rule, used)
        return path, report, used

    def rejected(self, submission: Path, expected: str) -> None:
        result = subprocess.run(
            [sys.executable, "scripts/proof_gate.py", "verify", self.challenge, submission],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(expected, result.stdout)

    def test_defaults(self) -> None:
        _, report, used = self.assemble("default")
        self.assertNotIn("pending", report)
        for key, goal in GOALS.items():
            self.assertIn(goal.root, used)
            self.assertIn(DEFAULTS[key].theorem, used)

    def test_registered_theorems(self) -> None:
        # Check what an existing user gets from the original imports, separately
        # from the declarations assembled under the same names by the CLI.
        source = ("import QuodSchemes.EqualRatio.Soundness\n"
                  "import QuodSchemes.EqualRatio.Completeness\n")
        compare(self.challenge, self.candidate("Registered", source))

    def test_withhold_and_resume(self) -> None:
        request = self.folder / "FieldRequest.lean"
        partial, report, used = self.assemble("partial", "--without", "soundness",
                                               "--requests", str(request))
        self.assertIn("1 pending", report)
        self.assertIn(request.read_text(encoding="utf-8"), report)
        self.assertIn("def Requests.soundness", report)
        self.assertNotIn("def Requests.completeness", report)
        self.assertIn("Requests.soundness", used)
        self.assertIn(GOALS["soundness"].name(True), used)
        self.assertNotIn(DEFAULTS["soundness"].theorem, used)
        self.assertIn(GOALS["completeness"].root, used)
        self.assertIn(DEFAULTS["completeness"].theorem, used)
        self.rejected(partial, "Const not found in solution: '" + GOALS["soundness"].root + "'")

        author = "QuodProofsTests.EqualRatio.separate"
        _, report, used = self.assemble("resumed", "--answer", "soundness",
                                        "proofs/QuodProofsTests/EqualRatio/Author.lean", author)
        self.assertIn(author, used)
        self.assertNotIn(DEFAULTS["soundness"].theorem, used)
        self.assertNotIn("pending", report)
        for goal in GOALS.values():
            self.assertIn(goal.root, used)

    def test_answer_printed_request(self) -> None:
        partial, report, used = self.assemble("other", "--without", "completeness")
        self.assertIn("1 pending", report)
        self.assertIn("Requests.completeness", used)
        self.assertNotIn(DEFAULTS["completeness"].theorem, used)
        self.assertIn(DEFAULTS["soundness"].theorem, used)
        self.assertIn(GOALS["soundness"].root, used)
        self.rejected(partial, "Const not found in solution: '" + GOALS["completeness"].root + "'")

        author = self.folder / "Answer.lean"
        source = """module
public import EqualRatioRequests

public theorem Answer.response : Requests.completeness := by
  intro F inst g x r c
  rw [add_mul, mul_assoc]
"""
        author.write_text(source, encoding="utf-8")
        _, report, used = self.assemble("supplied", "--answer", "completeness",
                                        str(author), "Answer.response")
        self.assertEqual(author.read_text(encoding="utf-8"), source)
        self.assertIn("Answer.response", used)
        self.assertNotIn(DEFAULTS["completeness"].theorem, used)
        self.assertNotIn("pending", report)

        # Reusing the path and declaration name cannot reuse the previous result.
        author.write_text("module\npublic theorem Answer.response : True := trivial\n",
                          encoding="utf-8")
        stale = self.folder / "stale.ndjson"
        result = subprocess.run(
            [sys.executable, "scripts/assemble_proofs.py", "--challenge", self.challenge,
             "--answer", "completeness", author, "Answer.response", "--out", stale],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("Type mismatch", result.stdout)
        self.assertIn("Answer.response", result.stdout)
        self.assertFalse(stale.exists())

    def test_preserve_existing_file(self) -> None:
        path = self.folder / "unused.ndjson"
        request = self.folder / "Existing.lean"
        request.write_text("-- existing request\n", encoding="utf-8")
        result = subprocess.run(
            [sys.executable, "scripts/assemble_proofs.py", "--without", "soundness",
             "--out", path, "--requests", request], capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn("expected a new file", result.stderr)
        self.assertEqual(request.read_text(encoding="utf-8"), "-- existing request\n")
        self.assertFalse(path.exists())

    def test_challenge_is_not_a_solution(self) -> None:
        self.rejected(self.challenge, "Illegal axiom detected: 'sorryAx'")

    def candidate(self, module: str, source: str) -> Path:
        return export(self.folder, module, source, [goal.root for goal in GOALS.values()])

    def test_exchanged_true_goals(self) -> None:
        sound, complete = GOALS.values()
        source = solution(DEFAULTS).replace(sound.root, "Replacement")
        source = source.replace(complete.root, sound.root).replace("Replacement", complete.root)
        swapped = self.candidate("Swapped", source)
        subprocess.run(["lake", "check", "--from-export", swapped], check=True)
        self.rejected(swapped, "theorem statement do not match")

    def test_hidden_assumption(self) -> None:
        source = solution(DEFAULTS).replace("open OracleSpec",
            f"axiom Assumed.unique : {GOALS['soundness'].law}\n\nopen OracleSpec")
        source = source.replace(DEFAULTS["soundness"].theorem, "Assumed.unique")
        self.rejected(self.candidate("Assumed", source), "Illegal axiom detected: 'Assumed.unique'")

    def test_extra_premise_under_closed_name(self) -> None:
        # The conditional theorem uses only permitted axioms. Giving it the
        # expected name still cannot discharge the unconditional request.
        goal = GOALS["soundness"]
        source = solution(DEFAULTS).replace(goal.header(False),
                                            f"theorem {goal.root} : {goal.claim(True)} :=")
        source = source.replace(".finish " + DEFAULTS["soundness"].theorem, ".finish")
        self.rejected(self.candidate("Weaker", source), "theorem statement do not match")

    def test_impossible_premises(self) -> None:
        # Keep the conditional headers and names. Each implication can now be
        # proved without ever considering the protocol.
        source = "import QuodSchemes.EqualRatio.Spec\nopen OracleSpec OracleComp\n\n"
        for goal in GOALS.values():
            source += f"def {goal.law} : Prop := False\n{goal.header(True)} fun h => False.elim h\n\n"
        names = [goal.name(True) for goal in GOALS.values()]
        vacuous = export(self.folder, "Impossible", source, names)
        subprocess.run(["lake", "check", "--from-export", vacuous], check=True)
        with self.assertRaises(ComparisonError) as failure:
            compare(self.challenge, vacuous, frozenset(GOALS))
        self.assertIn("Const does not match between challenge and target", str(failure.exception))
        self.assertTrue(any(goal.law in str(failure.exception) for goal in GOALS.values()))

    def test_changed_definition(self) -> None:
        # Keep even the theorem headers identical. Only the body of the statement changes.
        source = Path("schemes/QuodSchemes/EqualRatio/Spec.lean").read_text(encoding="utf-8")
        body = "(assembly F).statement names (scheme (Fintype.card F)) position"
        self.assertEqual(source.count(body), 1)
        source = source.replace(body, body + " ∨ True")
        source += "\nopen OracleSpec OracleComp\n"
        for goal in GOALS.values():
            source += f"\npublic {goal.header(False)} by\n  intros\n  exact Or.inr trivial\n"
        altered = self.candidate("Altered", source)
        subprocess.run(["lake", "check", "--from-export", altered], check=True)
        self.rejected(altered, "Const does not match between challenge and target "
                               "'QuodSchemes.EqualRatio.statement'")


if __name__ == "__main__":
    unittest.main(verbosity=2)
