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
# What the text says of the outputs of a circuit at a point: the roles

The lines of what the roles of `OutputAt` do: the prover by itself, and the prover with the
verifier. `OutputAt` calls `Gates` in each round. The theorem of the whole text
(`QuodSchemesTests.SumCheck.Text.code_as_said`) takes them from here.
-/

namespace QuodSchemesTests.SumCheck.Text

open Demonstrandum Demonstrandum.Text QuodSchemes.SumCheck QuodTests.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- What the prover of `OutputAt` does, and what both roles do together, is what the text says. -/
public theorem outputAt_roles_as_said (I : Interpretation sum_check.vocabulary) : ∀ line ∈ [
      ⟨.live key% "OutputAt" [key% "P"],
        OutputAt.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "OutputAt" [key% "P", key% "V"],
        OutputAt.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩],
    (Names.ofFile (I := I) textRecords (tree_of%
      (file_characters% "../../../../../QuodSchemes/SumCheck/sum_check.quod"))).Says line := by
  each_member at_once line_holds

end QuodSchemesTests.SumCheck.Text
