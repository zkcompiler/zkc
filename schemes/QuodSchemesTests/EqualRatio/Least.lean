module

import Demonstrandum.Semantics.Least
import Quod.Description.Least
import QuodSchemesTests.EqualRatio.Programs
import QuodSchemesTests.Support.Headers

/-!
# The headers of the equal ratio

What the scheme writes may declare more than it mentions, and passes its check with its least
vocabulary. The programs of the roles declare what they mention and nothing else. The wrapper of a
proof that is the transcript has the header of the program that it wraps. The verifier is its own
least form, and the prover is not: its wrapper declares functions that the program within alone
mentions. With its least vocabulary each means the same.
-/

namespace QuodSchemesTests.EqualRatio.Least

open Quod.Datum Demonstrandum QuodSchemesTests.EqualRatio.Programs
open QuodSchemes.EqualRatio (vocabulary check checkProof relation description)

/-- Every definition and every protocol of the scheme passes its check with its least vocabulary. -/
example : [check, checkProof, relation].all (passed ·.least.check) ∧
    [description].all (passed ·.least.check) := by decide +kernel

/-- The programs of the roles are their own least forms, and so is the verifier. -/
example : narrow (QuodSchemes.EqualRatio.scheme 0) vocabulary = true ∧
    verifier.least = verifier := by decide +kernel

example : prover.least ≠ prover ∧ prover.least.checked vocabulary = true := by decide +kernel

/-- The verdict and the proof are those of the programs as they are generated, at every meaning
of the declarations. -/
example (I : Interpretation vocabulary) :
    meaning I verifier.least = meaning I verifier ∧ meaning I prover.least = meaning I prover :=
  ⟨meaning_least I (statement := false) (by decide +kernel),
    meaning_least I (statement := false) (by decide +kernel)⟩

end QuodSchemesTests.EqualRatio.Least
