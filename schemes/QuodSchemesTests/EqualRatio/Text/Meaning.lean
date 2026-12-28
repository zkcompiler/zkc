module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Text.Meaning
import QuodSchemes.EqualRatio.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of the equality of two ratios says

The theorem has a line for each definition, for the relation, and for the four programs of the
protocol: what the prover does, what both roles do together, what the verifier hears, and the
decision. In a line the code means what the text says: at every interpretation of the vocabulary, at
all static naturals and at all arguments it asks the same questions in the same order and gives the
same value.
-/

namespace QuodSchemesTests.EqualRatio.Text

open Demonstrandum.Text QuodSchemes.EqualRatio

/-- **The code means what the text says**, in the definitions, the protocol and the relation of
`equal_ratio.quod`. -/
theorem code_as_said : Says equal_ratio.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/EqualRatio/equal_ratio.quod") [
      ⟨.definition key% "check", check.linked⟩,
      ⟨.definition key% "check_proof", check_proof.linked⟩,
      ⟨.live key% "Proving" [key% "P"],
        Proving.linked.roleProgram? equal_ratio.vocabulary (.live [0])⟩,
      ⟨.live key% "Proving" [key% "P", key% "V"],
        Proving.linked.roleProgram? equal_ratio.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Proving", Proving.linked.hearer? equal_ratio.vocabulary⟩,
      ⟨.decision key% "Proving", Proving.linked.roleProgram? equal_ratio.vocabulary .decide⟩,
      ⟨.definition key% "SameRatio", SameRatio.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.EqualRatio.Text
