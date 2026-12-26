module

import Demonstrandum.Bridge.Program.Restrict
import Demonstrandum.Semantics.Least
import Quod.Description.Least
import QuodSchemesTests.RepeatedRound.Programs
import QuodSchemesTests.Support.Headers

/-!
# The headers of the repeated round

What the scheme writes may declare more than it mentions, and passes its check with its least
vocabulary. The programs of the roles declare what they mention and nothing else. The wrappers of
the line declare what the line has at its sizes, of which some items mention a part, so the verifier
and the prover are not their own least forms, and mean the same with their least vocabularies.
-/

namespace QuodSchemesTests.RepeatedRound.Least

open Quod.Datum Demonstrandum QuodSchemesTests.RepeatedRound.Programs
open QuodSchemes.RepeatedRound (vocabulary passes holds relation round)
open QuodSchemes.RepeatedRound.Generated (decisionCode speakerCode)

/-- Every definition and every protocol of the scheme passes its check with its least vocabulary. -/
example : [passes, holds, relation].all (passed ·.least.check) ∧
    [round, QuodSchemes.RepeatedRound.repeated].all (passed ·.least.check) := by decide +kernel

/-- The programs of the roles are their own least forms. -/
example : narrow (QuodSchemes.RepeatedRound.scheme 0 0) vocabulary = true := by decide +kernel

/-- What projection gives of the decision and of the prover declares more. The programs of the roles
are the restrictions of the two, and mean the same (`Demonstrandum.meaning_restrict`). -/
example (I : Interpretation vocabulary) :
    (decisionCode.restrict ≠ decisionCode ∧ speakerCode.restrict ≠ speakerCode) ∧
      meaning I decisionCode.restrict = meaning I decisionCode ∧
      meaning I speakerCode.restrict = meaning I speakerCode :=
  ⟨by decide +kernel, meaning_restrict I (statement := false) (by decide +kernel),
    meaning_restrict I (statement := false) (by decide +kernel)⟩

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
