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
# What the text says of a layer of the tree

The lines of `Layer`, which calls sum-check and then `Join`. The theorem of the whole text
(`QuodSchemesTests.SumCheck.Text.code_as_said`) takes them from here.
-/

namespace QuodSchemesTests.SumCheck.Text

open Demonstrandum Demonstrandum.Text QuodSchemes.SumCheck QuodTests.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-- The four programs of `Layer` mean what the text says of it. -/
public theorem layer_as_said (I : Interpretation sum_check.vocabulary) : ∀ line ∈ [
      ⟨.live key% "Layer" [key% "P"], Layer.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Layer" [key% "P", key% "V"],
        Layer.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Layer", Layer.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Layer", Layer.linked.roleProgram? sum_check.vocabulary .decide⟩],
    (Names.ofFile (I := I) textRecords (tree_of%
      (file_characters% "../../../../QuodSchemes/SumCheck/sum_check.quod"))).Says line := by
  each_member at_once line_holds

end QuodSchemesTests.SumCheck.Text
