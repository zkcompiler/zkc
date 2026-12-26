module

import Demonstrandum.Semantics.Least
import Quod.Description.Least
import QuodSchemesTests.OpenedEntry.Programs
import QuodSchemesTests.Support.Headers

/-!
# The headers of the opened entry

What the scheme writes may declare more than it mentions, and passes its check with its least
vocabulary. The programs of the roles declare what they mention and nothing else. The wrappers of
the line declare what the line has at its sizes, of which some items mention a part, so the verifier
and the prover are not their own least forms, and mean the same with their least vocabularies.
-/

namespace QuodSchemesTests.OpenedEntry.Least

open Quod.Datum Demonstrandum QuodSchemesTests.OpenedEntry.Programs
open QuodSchemes.OpenedEntry (vocabulary)

/-- Every definition and every protocol of the scheme passes its check with its least vocabulary. -/
example : [QuodSchemes.OpenedEntry.accepts.code, QuodSchemes.OpenedEntry.Zero.code].all
      (passed ·.least.check) ∧
    [QuodSchemes.OpenedEntry.Opening.description].all (passed ·.least.check) := by decide +kernel

/-- The programs of the roles are their own least forms. -/
example : narrow QuodSchemes.OpenedEntry.scheme vocabulary = true := by decide +kernel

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

/-- Without one declaration that it mentions, the hash of a leaf, the least form of the verifier is
refused. -/
example : (verifier.least.checked vocabulary,
    (without (.operation (QuodLibrary.HashTree.leafHash QuodSchemes.OpenedEntry.entries.key 1).key)
      verifier.least).checked vocabulary) = (true, false) := by
  decide +kernel

end QuodSchemesTests.OpenedEntry.Least
