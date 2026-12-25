module

import Demonstrandum.Semantics.Least
import Quod.Datum.Equality
import Quod.Description.Least
import QuodSchemesTests.EqualRatio.Programs

/-!
# The least vocabularies of the equal ratio

What the scheme writes and the two generated programs declare more than they mention. With the
least vocabulary each passes its check, and the programs have the same meaning.
-/

namespace QuodSchemesTests.EqualRatio.Least

open Quod.Datum Demonstrandum QuodSchemesTests.EqualRatio.Programs
open QuodSchemes.EqualRatio (vocabulary check checkProof relation description)

/-- Every definition and every protocol of the scheme passes its check with its least vocabulary. -/
example : [check, checkProof, relation].all (passed ·.least.check) ∧
    [description].all (passed ·.least.check) := by decide +kernel

example : verifier.least ≠ verifier ∧ verifier.least.checked vocabulary = true := by
  decide +kernel

example : prover.least ≠ prover ∧ prover.least.checked vocabulary = true := by decide +kernel

/-- The verdict and the proof are those of the programs as they are generated, at every meaning
of the declarations. -/
example (I : Interpretation vocabulary) :
    meaning I verifier.least = meaning I verifier ∧ meaning I prover.least = meaning I prover :=
  ⟨meaning_least I (statement := false) (by decide +kernel),
    meaning_least I (statement := false) (by decide +kernel)⟩

end QuodSchemesTests.EqualRatio.Least
