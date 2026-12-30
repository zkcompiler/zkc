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
# What the text says of the outputs of a circuit at a point: the verdict

The lines of what is heard in `OutputAt`, and of its decision. `OutputAt` calls `Gates` in each
round. The theorem of the whole text (`QuodSchemesTests.SumCheck.Text.code_as_said`) takes them from
here.
-/

namespace QuodSchemesTests.SumCheck.Text

open Demonstrandum Demonstrandum.Text QuodSchemes.SumCheck QuodTests.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- What is heard in `OutputAt`, and its decision, is what the text says. -/
public theorem outputAt_verdict_as_said (I : Interpretation sum_check.vocabulary) : ∀ line ∈ [
      ⟨.heard key% "OutputAt", OutputAt.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "OutputAt", OutputAt.linked.roleProgram? sum_check.vocabulary .decide⟩],
    (Names.ofFile (I := I) textRecords (tree_of%
      (file_characters% "../../../../../QuodSchemes/SumCheck/sum_check.quod"))).Says line := by
  each_member at_once line_holds

end QuodSchemesTests.SumCheck.Text
