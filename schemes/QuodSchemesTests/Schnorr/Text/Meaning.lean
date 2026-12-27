module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Text.Meaning
import QuodSchemes.Schnorr.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of Schnorr signatures says

The theorem has a line for each definition, for the relation, and for the four programs of each of
the two protocols: what the signer does, what both roles do together, which is how the goals run the
key generation, what is heard, and the decision. In a line the code means what the text says: at
every interpretation of the vocabulary, at all static naturals and at all arguments it asks the same
questions in the same order and gives the same value.
-/

namespace QuodSchemesTests.Schnorr.Text

open Demonstrandum.Text QuodSchemes.Schnorr

/-- **The code means what the text says**, in the definitions, the protocols and the relation of
`schnorr.quod`. -/
theorem code_as_said : Says schnorr.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/Schnorr/schnorr.quod") [
      ⟨.definition key% "check", check.linked⟩,
      ⟨.definition key% "check_signature", check_signature.linked⟩,
      ⟨.definition key% "extract", extract.linked⟩,
      ⟨.live key% "KeyGeneration" [key% "Signer"],
        KeyGeneration.linked.roleProgram? schnorr.vocabulary (.live [0])⟩,
      ⟨.live key% "KeyGeneration" [key% "Signer", key% "V"],
        KeyGeneration.linked.roleProgram? schnorr.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "KeyGeneration", KeyGeneration.linked.hearer? schnorr.vocabulary⟩,
      ⟨.decision key% "KeyGeneration",
        KeyGeneration.linked.roleProgram? schnorr.vocabulary .decide⟩,
      ⟨.live key% "Signing" [key% "Signer"],
        Signing.linked.roleProgram? schnorr.vocabulary (.live [0])⟩,
      ⟨.live key% "Signing" [key% "Signer", key% "V"],
        Signing.linked.roleProgram? schnorr.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Signing", Signing.linked.hearer? schnorr.vocabulary⟩,
      ⟨.decision key% "Signing", Signing.linked.roleProgram? schnorr.vocabulary .decide⟩,
      ⟨.definition key% "KeyPair", KeyPair.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.Schnorr.Text
