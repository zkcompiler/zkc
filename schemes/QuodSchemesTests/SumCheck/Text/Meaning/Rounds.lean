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
# What the text says of its rounds

The lines of the four protocols that call no other: `Round`, `Join`, `Below` and `Pick`. The theorem
of the whole text (`QuodSchemesTests.SumCheck.Text.code_as_said`) takes them from here.
-/

namespace QuodSchemesTests.SumCheck.Text

open Demonstrandum Demonstrandum.Text QuodSchemes.SumCheck QuodTests.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-- The four programs of each round mean what the text says of it. -/
public theorem rounds_as_said (I : Interpretation sum_check.vocabulary) : ∀ line ∈ [
      ⟨.live key% "Round" [key% "P"],
        Round.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Round" [key% "P", key% "V"],
        Round.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Round", Round.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Round", Round.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.live key% "Join" [key% "P"], Join.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Join" [key% "P", key% "V"],
        Join.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Join", Join.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Join", Join.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.live key% "Below" [key% "P"], Below.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Below" [key% "P", key% "V"],
        Below.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Below", Below.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Below", Below.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.live key% "Pick" [key% "P"], Pick.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Pick" [key% "P", key% "V"],
        Pick.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Pick", Pick.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Pick", Pick.linked.roleProgram? sum_check.vocabulary .decide⟩],
    (Names.ofFile (I := I) textRecords (tree_of%
      (file_characters% "../../../../QuodSchemes/SumCheck/sum_check.quod"))).Says line := by
  each_member at_once line_holds

end QuodSchemesTests.SumCheck.Text
