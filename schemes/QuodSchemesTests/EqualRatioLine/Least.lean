module

import Demonstrandum.Semantics.Least
import Quod.Description.Least
import QuodSchemesTests.EqualRatioLine.Programs
import QuodSchemesTests.Support.Headers

/-!
# The headers of the equal ratio over the line

What the scheme writes may declare more than it mentions, and passes its check with its least
vocabulary. The programs of the roles declare what they mention and nothing else. The wrappers of
the line declare what the line has at its sizes, of which some items mention a part, so the verifier
and the prover are not their own least forms, and mean the same with their least vocabularies.
-/

namespace QuodSchemesTests.EqualRatioLine.Least

open Quod.Datum Demonstrandum QuodSchemesTests.EqualRatioLine.Programs
open QuodSchemes.EqualRatioLine (vocabulary check.code SameRatio.code Exchange.description)

/-- Every definition and every protocol of the scheme passes its check with its least vocabulary. -/
example : [check.code, SameRatio.code].all (passed ·.least.check) ∧
    [Exchange.description].all (passed ·.least.check) := by decide +kernel

/-- The programs of the roles are their own least forms. -/
example : narrow (QuodSchemes.EqualRatioLine.scheme 64 0) (vocabulary 64) = true := by
  decide +kernel

example : verifier.least ≠ verifier ∧ verifier.least.checked (vocabulary 64) = true := by
  decide +kernel

example : prover.least ≠ prover ∧ prover.least.checked (vocabulary 64) = true := by
  decide +kernel

/-- The verdict and the proof are those of the programs as they are generated, at every meaning
of the declarations. -/
example (I : Interpretation (vocabulary 64)) :
    meaning I verifier.least = meaning I verifier ∧ meaning I prover.least = meaning I prover :=
  ⟨meaning_least I (statement := false) (by decide +kernel),
    meaning_least I (statement := false) (by decide +kernel)⟩

end QuodSchemesTests.EqualRatioLine.Least
