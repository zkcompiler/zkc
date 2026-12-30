module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
public import Demonstrandum.Text.Meaning
public import Quod.Description.Hearer
public import QuodSchemes.SumCheck.Datum
public import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text says of its definitions and relations

The lines of all definitions and relations of the text. The theorem of the whole text
(`QuodSchemesTests.SumCheck.Text.code_as_said`) takes them from here.
-/

namespace QuodSchemesTests.SumCheck.Text

open Demonstrandum Demonstrandum.Text QuodSchemes.SumCheck QuodTests.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-- The code of each definition and of each relation means what the text says of it. -/
public theorem functions_as_said (I : Interpretation sum_check.vocabulary) : ∀ line ∈ [
      ⟨.definition key% "repeated", repeated.linked⟩,
      ⟨.definition key% "fixed", fixed.linked⟩,
      ⟨.definition key% "times", times.linked⟩,
      ⟨.definition key% "summed", summed.linked⟩,
      ⟨.definition key% "value", value.linked⟩,
      ⟨.definition key% "ends", ends.linked⟩,
      ⟨.definition key% "product", product.linked⟩,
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
      ⟨.definition key% "multiplied", multiplied.linked⟩,
      ⟨.definition key% "Multiplies", Multiplies.linked⟩,
      ⟨.definition key% "weighed", weighed.linked⟩,
      ⟨.definition key% "plus", plus.linked⟩,
      ⟨.definition key% "computed", computed.linked⟩,
      ⟨.definition key% "flat", flat.linked⟩,
      ⟨.definition key% "place", place.linked⟩,
      ⟨.definition key% "wired", wired.linked⟩,
      ⟨.definition key% "wires", wires.linked⟩,
      ⟨.definition key% "kept", kept.linked⟩,
      ⟨.definition key% "initial", initial.linked⟩,
      ⟨.definition key% "inputs_at", inputs_at.linked⟩,
      ⟨.definition key% "closed", closed.linked⟩,
      ⟨.definition key% "carried", carried.linked⟩,
      ⟨.definition key% "below", below.linked⟩,
      ⟨.definition key% "through", through.linked⟩,
      ⟨.definition key% "ComputesAt", ComputesAt.linked⟩,
      ⟨.definition key% "agree", agree.linked⟩,
      ⟨.definition key% "Computes", Computes.linked⟩],
    (Names.ofFile (I := I) textRecords (tree_of%
      (file_characters% "../../../../QuodSchemes/SumCheck/sum_check.quod"))).Says line := by
  each_member at_once line_holds

end QuodSchemesTests.SumCheck.Text
