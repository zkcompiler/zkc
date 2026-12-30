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
# What the text says of sum-check

The lines of `SumCheck`, which calls `Round` in each round, and of `Sum`, which calls it at a claim
on the sum of a table. The theorem of the whole text
(`QuodSchemesTests.SumCheck.Text.code_as_said`) takes them from here.
-/

namespace QuodSchemesTests.SumCheck.Text

open Demonstrandum Demonstrandum.Text QuodSchemes.SumCheck QuodTests.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-- The four programs of `SumCheck` and of `Sum` mean what the text says of them. -/
public theorem sumCheck_as_said (I : Interpretation sum_check.vocabulary) : ∀ line ∈ [
      ⟨.live key% "SumCheck" [key% "P"],
        SumCheck.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "SumCheck" [key% "P", key% "V"],
        SumCheck.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "SumCheck", SumCheck.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "SumCheck", SumCheck.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.live key% "Sum" [key% "P"], Sum.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Sum" [key% "P", key% "V"],
        Sum.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Sum", Sum.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Sum", Sum.linked.roleProgram? sum_check.vocabulary .decide⟩],
    (Names.ofFile (I := I) textRecords (tree_of%
      (file_characters% "../../../../QuodSchemes/SumCheck/sum_check.quod"))).Says line := by
  each_member at_once line_holds

end QuodSchemesTests.SumCheck.Text
