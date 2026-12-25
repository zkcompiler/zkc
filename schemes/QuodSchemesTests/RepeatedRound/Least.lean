module

import Demonstrandum.Semantics.Least
import Quod.Datum.Equality
import Quod.Description.Least
import QuodSchemesTests.RepeatedRound.Programs

/-!
# The least vocabularies of the repeated round

What the scheme writes and the two generated programs declare more than they mention. With the
least vocabulary each passes its check, and the programs have the same meaning.
-/

namespace QuodSchemesTests.RepeatedRound.Least

open Quod.Datum Demonstrandum QuodSchemesTests.RepeatedRound.Programs
open QuodSchemes.RepeatedRound (vocabulary passes holds relation round)

/-- Every definition and every protocol of the scheme passes its check with its least vocabulary. -/
example : [passes, holds, relation].all (passed ·.least.check) ∧
    [round, QuodSchemes.RepeatedRound.repeated].all (passed ·.least.check) := by decide +kernel

example : verifier.least ≠ verifier ∧ verifier.least.checked vocabulary = true := by
  decide +kernel

example : prover.least ≠ prover ∧ prover.least.checked vocabulary = true := by decide +kernel

/-- The verdict and the proof are those of the programs as they are generated, at every meaning
of the declarations. -/
example (I : Interpretation vocabulary) :
    meaning I verifier.least = meaning I verifier ∧ meaning I prover.least = meaning I prover :=
  ⟨meaning_least I (statement := false) (by decide +kernel),
    meaning_least I (statement := false) (by decide +kernel)⟩

end QuodSchemesTests.RepeatedRound.Least
