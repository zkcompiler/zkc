module

import Demonstrandum.Semantics.Least
import Quod.Description.Least
import QuodSchemesTests.OpenedEntry.Programs
import QuodSchemesTests.Support.Headers
import QuodTests.Support.DescriptionEquality

/-!
# The headers of the opened entry

Each definition, relation and protocol that the text gives declares what it mentions and nothing
else, and so do the programs of the roles. The wrappers of the line declare what the line has at its
sizes, of which some items mention a part, so the verifier and the prover are not their own least
forms, and mean the same with their least vocabularies.
-/

namespace QuodSchemesTests.OpenedEntry.Least

open Quod.Datum Demonstrandum QuodSchemesTests.OpenedEntry.Programs
open QuodSchemes.OpenedEntry (vocabulary entries digest)

/-- Every definition and every protocol of the scheme is its own least form. -/
example : ([QuodSchemes.OpenedEntry.accepts.code, QuodSchemes.OpenedEntry.Zero.code].all
      fun code => code.least == code) ∧
    QuodSchemes.OpenedEntry.Opening.description.least ==
      QuodSchemes.OpenedEntry.Opening.description := by decide +kernel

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
    (without (.operation (QuodLibrary.HashTree.leafHash entries.key digest).key)
      verifier.least).checked vocabulary) = (true, false) := by
  decide +kernel

end QuodSchemesTests.OpenedEntry.Least
