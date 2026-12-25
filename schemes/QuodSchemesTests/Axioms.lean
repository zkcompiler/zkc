module

import DemonstrandumTests.Support.RestsOn
import QuodSchemes.EqualRatio.Datum
import QuodSchemes.EqualRatio.Spec
import QuodSchemes.EqualRatio.Generated
import QuodSchemes.EqualRatio.Installation
import QuodSchemes.EqualRatio.Protocol
import QuodSchemes.EqualRatio.Code
import QuodSchemes.EqualRatio.Services
import QuodSchemes.EqualRatio.Soundness
import QuodSchemes.EqualRatio.Completeness
import QuodSchemes.EqualRatioLine.Datum
import QuodSchemes.EqualRatioLine.Spec
import QuodSchemes.EqualRatioLine.Generated
import QuodSchemes.EqualRatioLine.Installation
import QuodSchemes.EqualRatioLine.Code
import QuodSchemes.EqualRatioLine.Hearing
import QuodSchemes.EqualRatioLine.Completeness
import QuodSchemes.EqualRatioLine.Soundness
import QuodSchemes.Schnorr.Datum
import QuodSchemes.Schnorr.Spec
import QuodSchemes.RepeatedRound.Datum
import QuodSchemes.RepeatedRound.Spec
import QuodSchemes.RepeatedRound.Protocol
import QuodSchemes.RepeatedRound.Loop
import QuodSchemes.RepeatedRound.Speaks
import QuodSchemes.RepeatedRound.Generated
import QuodSchemes.RepeatedRound.Installation
import QuodSchemes.RepeatedRound.Soundness
import QuodSchemes.RepeatedRound.Completeness
import QuodSchemes.OpenedEntry.Datum
import QuodSchemes.OpenedEntry.Spec
import QuodSchemes.OpenedEntry.Protocol
import QuodSchemes.OpenedEntry.Generated
import QuodSchemes.OpenedEntry.Relation
import QuodSchemes.OpenedEntry.Evidence
import QuodSchemes.OpenedEntry.Installation
import QuodSchemes.OpenedEntry.Soundness
import QuodSchemes.OpenedEntry.Knowledge
import QuodSchemes.OpenedEntry.Completeness
import QuodSchemes.OpenedEntry.Prover
import QuodSchemes.OpenedEntry.Committed.Datum
import QuodSchemes.OpenedEntry.Committed.Spec
import QuodSchemes.OpenedEntry.Committed.Protocol
import QuodSchemes.OpenedEntry.Committed.Generated
import QuodSchemes.OpenedEntry.Committed.Relation
import QuodSchemes.OpenedEntry.Committed.Evidence
import QuodSchemes.OpenedEntry.Committed.Installation
import QuodSchemes.OpenedEntry.Committed.Tree
import QuodSchemes.OpenedEntry.Committed.Committing
import QuodSchemes.OpenedEntry.Committed.Stage
import QuodSchemes.OpenedEntry.Committed.Soundness
import QuodSchemes.OpenedEntry.Committed.Knowledge
import QuodSchemes.OpenedEntry.Committed.Completeness
import QuodSchemes.OpenedEntry.Committed.Speaker
import QuodSchemesTests.OpenedEntry.Steps

/-! Check the schemes, the selected interpretations and the proofs of their goals. Include every
scheme module, regardless of its namespace.

The command below reports every declaration of the schemes that rests on an open one, so what
it does not report rests on none. Which declarations are open, and what each owes, is said in
`docs/holes.md`. The two goals of equal ratio, the two goals of equal ratio over the line
(`sound_holds`, `complete_holds`), the goals of soundness and completeness of the
repeated round at their statements at the scheme's assembly (`sound_holds`, `complete_holds`) and
the goal of soundness of the opened entry (`sound_holds`) are not among those reported; the goal
of completeness of the opened entry (`complete_holds`) is, through the law of the prover's code at
the scheme (`proverLaw`). -/

/--
info: [QuodSchemes.OpenedEntry.Prover.completeHolds,
 QuodSchemes.OpenedEntry.Prover.complete_holds,
 QuodSchemes.OpenedEntry.Prover.proverLaw]
-/
#guard_msgs (whitespace := lax) in
#rests_on_holes QuodSchemes

/-! No declaration of the repeated round rests on a hole: its two goals, and that its prover
passes the protocol's detailed interaction with no error at a true claim, at every count of
rounds and top value, are proved from the description, with no fact about the prover's run
assumed. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemes.RepeatedRound

/-! That the ideal hearing and acceptance of the opened entry follow from its two views by the rules
of steps, and are the scheme's own, rests on no hole. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemesTests.OpenedEntry.Steps

/-! No module derives an equation of the interpreter's recursion. The interpreter is two
recursions on the code (a statement, a body, statements and an arm; code in hand, a package in
hand and what fills them). A proof that unfolds one of them (`unfold`, `rw` or `simp` with its
name) makes Lean derive the equations of the whole recursion in the module of the proof, and
publish them there; a proof rewrites by one step instead (`Demonstrandum.Semantics.Steps`).
The functions of the interpreter that are no recursion (an expression, an operation, a
definition, a package, each construct's meaning) unfold as any definition does. -/

/-- info: [] -/
#guard_msgs in
#derives_equations_of Demonstrandum.evalStatement Demonstrandum.evalBody
  Demonstrandum.evalStatements Demonstrandum.evalArm Demonstrandum.meaning
  Demonstrandum.packageMeaning Demonstrandum.meanings Demonstrandum.packageMeanings

/-! Nor of the recursion of the cost of code, which has the interpreter's shape: a proof
rewrites by one step of it (`Demonstrandum.Semantics.Cost`). -/

/-- info: [] -/
#guard_msgs in
#derives_equations_of Demonstrandum.costStatement Demonstrandum.costBody
  Demonstrandum.costStatements Demonstrandum.costArms Demonstrandum.costIn
  Demonstrandum.packageCostIn Demonstrandum.costsOf Demonstrandum.packageCostsOf

/-! No name is declared by two modules of the libraries. -/

/-- info: [] -/
#guard_msgs in
#declared_twice QuodSchemes QuodLibrary Demonstrandum Quod

/-! ## The purposes of the schemes over the line

A deployment over the line starts its line from its purpose alone, so two schemes with one
purpose would share every input of the hash. The purposes of the schemes here are distinct. -/

example : [QuodSchemes.RepeatedRound.purpose, QuodSchemes.OpenedEntry.purpose,
    QuodSchemes.EqualRatioLine.purpose].Nodup := by decide
