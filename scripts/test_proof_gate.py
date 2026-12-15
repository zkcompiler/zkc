#!/usr/bin/env python3
"""Fast command checks and integration controls for the frozen equal-ratio demand."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from assemble_proofs import DEFAULTS, Answer, endpoints, prepare, render, select, solution
from proof_gate import (
    AXIOMS, GOALS, ComparisonError, assembly_roots, build, compare, elaborate, export, freeze, publish,
)

AUTHOR = Path("proofs/QuodProofsTests/EqualRatio/Author.lean")
UNIQUE = "QuodProofsTests.EqualRatio.separate"
HONEST = """public theorem Answer.response : Requests.completeness := by
  intro F inst g x r c
  rw [add_mul, mul_assoc]
"""


def both_answers() -> str:
    return AUTHOR.read_text(encoding="utf-8").replace(
        "QuodSchemes.EqualRatio.Algebra", "EqualRatioRequests").replace(
        GOALS["soundness"].law, "Requests.soundness") + "\n" + HONEST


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
    answer = ["soundness", str(AUTHOR), UNIQUE]

    def test_goal_without_a_library_entry(self) -> None:
        library = {"completeness": DEFAULTS["completeness"]}
        self.assertEqual(select(library, [], []), select(DEFAULTS, ["soundness"], []))
        self.assertEqual(select(library, [], [self.answer]), select(DEFAULTS, [], [self.answer]))
        self.assertEqual(select({}, [], []), ({}, {}))

    def test_conflicting_answers(self) -> None:
        with self.assertRaisesRegex(ValueError, "proof.selection"):
            select({}, ["soundness"], [self.answer])
        with self.assertRaisesRegex(ValueError, "proof.selection"):
            select({}, [], [self.answer, self.answer])

    def test_answer_name(self) -> None:
        for name in ("", ".lemma", "two words", "f x", "a..b", "x\n#check True"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "proof.answer.name"):
                select({}, [], [["soundness", str(AUTHOR), name]])
        for name in ("Math.lemma'", "Απάντηση.μοναδικότητα"):
            answers, _ = select({}, [], [["soundness", str(AUTHOR), name]])
            self.assertEqual(answers["soundness"].theorem, name)

    def test_assembly_demands(self) -> None:
        with self.assertRaisesRegex(ValueError, "proof.goal"):
            assembly_roots(frozenset({"absent"}))
        laws = {g.name(True) for g in GOALS.values()}
        self.assertEqual(set(assembly_roots(frozenset(GOALS))), laws)
        self.assertEqual(set(assembly_roots(frozenset())), laws | {g.root for g in GOALS.values()})
        self.assertEqual(set(endpoints({})), laws)
        self.assertEqual(endpoints(DEFAULTS), [g.root for g in GOALS.values()])
        self.assertEqual(endpoints({"soundness": DEFAULTS["soundness"]}),
                         [GOALS["soundness"].root, GOALS["completeness"].name(True)])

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
        cls.challenge = freeze(reader)
        build("QuodProofs", "QuodProofsTests", "QuodSchemes.EqualRatio.Soundness",
              "QuodSchemes.EqualRatio.Completeness")
        cls.expressions = render()
        prepare(cls.folder, cls.expressions)

    def assemble(self, name: str, *args: str) -> tuple[Path, str, set[str]]:
        path = self.folder / f"{name}.ndjson"
        report = subprocess.check_output(
            [sys.executable, "scripts/assemble_proofs.py", "--challenge", self.challenge,
             "--out", path, *args], text=True)
        used, axioms = selected_names(path)
        self.assertEqual(axioms, set(AXIOMS))
        for rule in ("Soundness.of_unique_challenge", "Completeness.of_honest_response"):
            self.assertIn("QuodSchemes.EqualRatio." + rule, used)
        for key, goal in GOALS.items():
            self.assertIn(goal.name(True), used)
            self.assertIn("Requests." + key, used)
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
        registered = self.candidate("Registered", source)
        compare(self.challenge, registered)
        # Importing the applications beside independent proofs should not get
        # their unused implications into the exported dependency closure.
        alongside = export(self.folder, "Alongside", "import EqualRatioApplications\n" + source,
                           endpoints(DEFAULTS))
        with self.assertRaisesRegex(ComparisonError, "Const not found in solution") as missing:
            compare(self.challenge, alongside, pending=frozenset())
        self.assertIn(".conditional", str(missing.exception))

    def test_before_answers(self) -> None:
        pending = frozenset(GOALS)
        path = export(self.folder, "Pending", solution({}), endpoints({}))
        compare(self.challenge, path, pending=pending)
        used, axioms = selected_names(path)
        self.assertEqual(axioms, set(AXIOMS))
        for key, goal in GOALS.items():
            self.assertIn(goal.name(True), used)
            self.assertIn("Requests." + key, used)
            self.assertNotIn(goal.root, used)
            self.assertNotIn(DEFAULTS[key].theorem, used)

    def test_changed_rendering(self) -> None:
        # Both laws are true. Substitution must fail before any proofs are supplied.
        changed = self.expressions | {"completeness": self.expressions["soundness"]}
        with TemporaryDirectory() as folder, self.assertRaisesRegex(ValueError, "EqualRatioApplications"):
            prepare(Path(folder), changed)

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

        _, report, used = self.assemble("resumed", "--answer", "soundness",
                                        str(AUTHOR), UNIQUE)
        self.assertIn(UNIQUE, used)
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
        # This unchanged file answers both requests. After a library proof becomes
        # available for soundness, its unused theorem must still elaborate.
        source = both_answers()
        author.write_text(source, encoding="utf-8")
        _, report, used = self.assemble("supplied", "--answer", "completeness",
                                        str(author), "Answer.response")
        self.assertEqual(author.read_text(encoding="utf-8"), source)
        self.assertIn("Answer.response", used)
        self.assertNotIn(UNIQUE, used)
        self.assertIn(DEFAULTS["soundness"].theorem, used)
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
        self.assertIn("proof.answer.type", result.stdout)
        self.assertIn("Answer.response", result.stdout)
        self.assertIn(str(author), result.stdout)
        self.assertFalse(stale.exists())

    def test_answer_ownership(self) -> None:
        one = AUTHOR.read_text(encoding="utf-8")
        two = "module\npublic import EqualRatioRequests\n\n" + HONEST
        elaborate(self.folder, "First", one)
        elaborate(self.folder, "Second", two)
        elaborate(self.folder, "Both", both_answers())
        elaborate(self.folder, "Assumption",
                  "module\npublic import EqualRatioRequests\n"
                  "public axiom Answer.response : Requests.completeness\n")
        for sound, complete, refusal in (
            ("Second", "First", "origin"),  # the files are exchanged
            ("Both", "Second", "origin"),   # both files declare the second proof
            ("First", "Assumption", "theorem"),
        ):
            source = solution({"soundness": Answer(sound, UNIQUE),
                               "completeness": Answer(complete, "Answer.response")})
            with self.subTest(modules=(sound, complete)), self.assertRaisesRegex(
                    ValueError, "proof.answer." + refusal):
                elaborate(self.folder, "Mismatched", source)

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
        source = solution(DEFAULTS).replace(f"theorem {sound.root} :", "theorem Replacement :")
        source = source.replace(f"theorem {complete.root} :", f"theorem {sound.root} :")
        source = source.replace("theorem Replacement :", f"theorem {complete.root} :")
        swapped = self.candidate("Swapped", source)
        subprocess.run(["lake", "check", "--from-export", swapped], check=True)
        self.rejected(swapped, "theorem statement do not match")

    def test_hidden_assumption(self) -> None:
        source = solution(DEFAULTS).replace("open OracleSpec",
            f"axiom Assumed.unique : {GOALS['soundness'].law}\n\nopen OracleSpec")
        source = source.replace("@_root_." + DEFAULTS["soundness"].theorem, "Assumed.unique")
        self.rejected(self.candidate("Assumed", source), "Illegal axiom detected: 'Assumed.unique'")

    def test_extra_premise_under_closed_name(self) -> None:
        # The conditional theorem uses only permitted axioms. Giving it the
        # expected name still cannot discharge the unconditional request.
        goal = GOALS["soundness"]
        source = solution(DEFAULTS).replace(goal.header(False),
                                            f"theorem {goal.root} : {goal.claim(True)} :=")
        source = source.replace(" (@_root_." + DEFAULTS["soundness"].theorem + ")", "")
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
            compare(self.challenge, vacuous, pending=frozenset(GOALS))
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
