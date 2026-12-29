module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Text.Meaning
import QuodSchemes.SumCheck.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of sum-check and of the tree of products says

The theorem has a line for each definition, for each of the two relations, and for the four programs
of each protocol: what the prover does, what both roles do together, what is heard, and the
decision. In a line the code means what the text says: at every interpretation of the vocabulary, at
all static naturals and at all arguments it asks the same questions in the same order and gives the
same value.
-/

namespace QuodSchemesTests.SumCheck.Text

open Demonstrandum.Text QuodSchemes.SumCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-- **The code means what the text says**, in the definitions, the protocols and the relations of
`sum_check.quod`. -/
theorem code_as_said : Says sum_check.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/SumCheck/sum_check.quod") [
      ⟨.definition key% "repeated", repeated.linked⟩,
      ⟨.definition key% "fixed", fixed.linked⟩,
      ⟨.definition key% "times", times.linked⟩,
      ⟨.definition key% "summed", summed.linked⟩,
      ⟨.definition key% "value", value.linked⟩,
      ⟨.definition key% "ends", ends.linked⟩,
      ⟨.live key% "Round" [key% "P"],
        Round.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Round" [key% "P", key% "V"],
        Round.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Round", Round.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Round", Round.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.live key% "SumCheck" [key% "P"],
        SumCheck.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "SumCheck" [key% "P", key% "V"],
        SumCheck.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "SumCheck", SumCheck.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "SumCheck", SumCheck.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.definition key% "product", product.linked⟩,
      ⟨.live key% "Sum" [key% "P"], Sum.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Sum" [key% "P", key% "V"],
        Sum.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Sum", Sum.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Sum", Sum.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.definition key% "total", total.linked⟩,
      ⟨.definition key% "Adds", Adds.linked⟩,
      ⟨.definition key% "above", above.linked⟩,
      ⟨.definition key% "stacked", stacked.linked⟩,
      ⟨.definition key% "same", same.linked⟩,
      ⟨.definition key% "layers", layers.linked⟩,
      ⟨.definition key% "scaled", scaled.linked⟩,
      ⟨.definition key% "weights", weights.linked⟩,
      ⟨.definition key% "weight", weight.linked⟩,
      ⟨.definition key% "evaluate", evaluate.linked⟩,
      ⟨.definition key% "columns", columns.linked⟩,
      ⟨.definition key% "layered", layered.linked⟩,
      ⟨.live key% "Join" [key% "P"], Join.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Join" [key% "P", key% "V"],
        Join.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Join", Join.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Join", Join.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.live key% "Layer" [key% "P"],
        Layer.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Layer" [key% "P", key% "V"],
        Layer.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Layer", Layer.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Layer", Layer.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.live key% "Product" [key% "P"],
        Product.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Product" [key% "P", key% "V"],
        Product.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Product", Product.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Product", Product.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.definition key% "multiplied", multiplied.linked⟩,
      ⟨.definition key% "Multiplies", Multiplies.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.SumCheck.Text
