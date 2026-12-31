module

import QuodSchemes.OpenedEntry.Generated
import QuodSchemes.OpenedEntry.Installation

/-!
# What the model of the opened entry covers

The model covers the two goals of the scheme (`covered` and `coveredComplete`, in
`QuodSchemes.OpenedEntry.Installation`). An error cannot name a count that no service of the model
charges, or a reduction that it has not, and a goal with such an error is not stated at the
assembly.
-/

namespace QuodSchemesTests.OpenedEntry.Coverage

open Demonstrandum Quod.Datum QuodSchemes.OpenedEntry

/-- The scheme with another error in its goal of soundness. -/
def erring (error : Error) : CheckedScheme :=
  { scheme with goals := [{ goal with error }] }

example : model.covers overLine (erring goal.error) ⟨0, Nat.zero_lt_one⟩ = true := by
  decide +kernel

theorem uncovered : model.covers overLine (erring (.count key% "wrong")) ⟨0, Nat.zero_lt_one⟩ =
    false := by decide +kernel
example : model.covers overLine (erring (.advantage 0)) ⟨0, Nat.zero_lt_one⟩ = false := by
  decide +kernel
example : model.covers overLine (erring (.ratio (.literal 1) (.literal 0))) ⟨0, Nat.zero_lt_one⟩ =
    false := by decide +kernel

example : ¬ assembly.Statement overLine (erring (.count key% "wrong")) ⟨0, Nat.zero_lt_one⟩ :=
  fun stated => Bool.false_ne_true (uncovered.symm.trans stated.covered)

-- A service is necessary for code that asks its operation: with that of the line alone the model
-- does not run the verifier.
example : model.runsCode false [] verifierCode = true ∧
    ({ model with ideals := model.ideals.take 1 } : Model vocabulary).runsCode false []
      verifierCode = false := by decide +kernel

end QuodSchemesTests.OpenedEntry.Coverage
