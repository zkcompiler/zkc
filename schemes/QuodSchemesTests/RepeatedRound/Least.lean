module

import Demonstrandum.Bridge.Program.Restrict
import Demonstrandum.Semantics.Least
import Quod.Description.Least
import QuodSchemesTests.RepeatedRound.Programs
import QuodSchemesTests.Support.Headers
import QuodTests.Support.DescriptionEquality

/-!
# The headers of the repeated round

The text uses no unit, so its definitions, its relation and its protocols declare nothing. The
programs of the roles declare what they mention and nothing else. The wrappers of the line declare
what the line has at its sizes, of which some items mention a part, so the verifier and the prover
are not their own least forms, and mean the same with their least vocabularies.
-/

namespace QuodSchemesTests.RepeatedRound.Least

open Quod.Datum Demonstrandum QuodSchemesTests.RepeatedRound.Programs
open QuodSchemes.RepeatedRound (vocabulary passes.code holds.code Valid.code Round.description
  Repeated.description Repeated.linked)

/-- Every definition and every protocol of the scheme is its own least form. -/
example : ([passes.code, holds.code, Valid.code].all fun code => code.least == code) ∧
    [Round.description, Repeated.description].all fun code => code.least == code := by
  decide +kernel

/-- The programs of the roles are their own least forms. -/
example : narrow (QuodSchemes.RepeatedRound.scheme 0 0) vocabulary = true := by decide +kernel

/-- What projection gives of the decision. -/
def decided : Resolved := (Repeated.linked.program? vocabulary .decide).get (by decide +kernel)

/-- What projection gives of the prover. -/
def spoken : Resolved := (Repeated.linked.program? vocabulary (.live [0])).get (by decide +kernel)

/-- What projection gives of the prover links a definition that it does not reach, and what it gives
of the decision links none. The programs of the roles are the restrictions of the two. -/
example : (QuodSchemes.RepeatedRound.decision = decided ∧ decided.restrict = decided) ∧
    (QuodSchemes.RepeatedRound.speaker = spoken.restrict ∧ spoken.restrict ≠ spoken) := by
  decide +kernel

/-- The restriction means what is restricted (`Demonstrandum.meaning_restrict`). -/
example (I : Interpretation vocabulary) : meaning I spoken.restrict = meaning I spoken :=
  meaning_restrict I (statement := false) (by decide +kernel)

example : verifier.least ≠ verifier ∧ verifier.least.checked vocabulary = true := by
  decide +kernel

example : prover.least ≠ prover ∧ prover.least.checked vocabulary = true := by
  decide +kernel

/-- The verdict and the proof are those of the programs as they are generated, at every meaning
of the declarations. -/
example (I : Interpretation vocabulary) :
    meaning I verifier.least = meaning I verifier ∧ meaning I prover.least = meaning I prover :=
  ⟨meaning_least I (statement := false) (by decide +kernel),
    meaning_least I (statement := false) (by decide +kernel)⟩

end QuodSchemesTests.RepeatedRound.Least
