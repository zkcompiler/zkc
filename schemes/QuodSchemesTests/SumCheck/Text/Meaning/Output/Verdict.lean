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
# What the text says of the outputs of a circuit: the verdict

The lines of what is heard in `Output`, and of its decision. `Output` calls `Pick` in each round and
then `OutputAt`. The theorem of the whole text (`QuodSchemesTests.SumCheck.Text.code_as_said`) takes
them from here.
-/

namespace QuodSchemesTests.SumCheck.Text

open Demonstrandum Demonstrandum.Text QuodSchemes.SumCheck QuodTests.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- What is heard in `Output`, and its decision, is what the text says. -/
public theorem output_verdict_as_said (I : Interpretation sum_check.vocabulary) : ∀ line ∈ [
      ⟨.heard key% "Output", Output.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Output", Output.linked.roleProgram? sum_check.vocabulary .decide⟩],
    (Names.ofFile (I := I) textRecords (tree_of%
      (file_characters% "../../../../../QuodSchemes/SumCheck/sum_check.quod"))).Says line := by
  each_member at_once line_holds

end QuodSchemesTests.SumCheck.Text
