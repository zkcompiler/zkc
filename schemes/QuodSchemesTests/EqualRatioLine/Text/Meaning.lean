module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
public import Demonstrandum.Text.Meaning
public import Quod.Description.Hearer
public import QuodSchemes.EqualRatioLine.Datum
public import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of the equality of two ratios with a verifier that answers says

The theorem has a line for the check, for the relation, and for the four programs of the protocol:
what the prover does, what both roles do together, what the verifier hears and draws, and the
decision. In a line the code means what the text says: at every interpretation of the vocabulary, at
all static naturals and at all arguments it asks the same questions in the same order and gives the
same value.
-/

namespace QuodSchemesTests.EqualRatioLine.Text

open Demonstrandum.Text QuodSchemes.EqualRatioLine

/-- **The code means what the text says**, in the check, the protocol and the relation of
`equal_ratio_line.quod`. -/
public theorem code_as_said : Says equal_ratio_line.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod") [
      ⟨.definition key% "check", check.linked⟩,
      ⟨.live key% "Exchange" [key% "P"],
        Exchange.linked.roleProgram? equal_ratio_line.vocabulary (.live [0])⟩,
      ⟨.live key% "Exchange" [key% "P", key% "V"],
        Exchange.linked.roleProgram? equal_ratio_line.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Exchange", Exchange.linked.hearer? equal_ratio_line.vocabulary⟩,
      ⟨.decision key% "Exchange", Exchange.linked.roleProgram? equal_ratio_line.vocabulary .decide⟩,
      ⟨.definition key% "SameRatio", SameRatio.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.EqualRatioLine.Text
