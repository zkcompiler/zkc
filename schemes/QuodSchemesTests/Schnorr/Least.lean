module

import Demonstrandum.Semantics.Least
import Quod.Description.Least
import QuodSchemesTests.Schnorr.Programs
import QuodSchemesTests.Support.Headers
import QuodTests.Support.DescriptionEquality

/-!
# The headers of the Schnorr scheme

Each definition, relation and protocol that the text gives declares what it mentions and nothing
else, and so do the programs of the roles. The wrapper of a proof that is the transcript has the
header of the program that it wraps. The verifier is its own least form, and the prover is not: its
wrapper declares functions that the program within alone mentions. With its least vocabulary each
means the same.
-/

namespace QuodSchemesTests.Schnorr.Least

open Quod.Datum Demonstrandum QuodSchemesTests.Schnorr.Programs
open QuodSchemes.Schnorr

/-- Every definition and every protocol of the scheme is its own least form. -/
example : ([check.code, check_signature.code, extract.code, KeyPair.code].all
      fun code => code.least == code) ∧
    [KeyGeneration.description, Signing.description].all fun code => code.least == code := by
  decide +kernel

/-- The programs of the roles are their own least forms, and so is the verifier. -/
example : narrow (QuodSchemes.Schnorr.scheme 0) vocabulary = true ∧ verifier.least = verifier := by
  decide +kernel

example : prover.least ≠ prover ∧ prover.least.checked vocabulary = true := by decide +kernel

/-- The verdict and the proof are those of the programs as they are generated, at every meaning
of the declarations. -/
example (I : Interpretation vocabulary) :
    meaning I verifier.least = meaning I verifier ∧ meaning I prover.least = meaning I prover :=
  ⟨meaning_least I (statement := false) (by decide +kernel),
    meaning_least I (statement := false) (by decide +kernel)⟩

/-- Without one declaration that it mentions, the scaling in the group, the verifier is refused. -/
example : (verifier.checked vocabulary,
    (without (.function key% "group.scale") verifier).checked vocabulary) = (true, false) := by
  decide +kernel

end QuodSchemesTests.Schnorr.Least
