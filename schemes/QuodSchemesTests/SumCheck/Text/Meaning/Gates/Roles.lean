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
# What the text says of a layer of gates: the roles

The lines of what the roles of `Gates` do: the prover by itself, and the prover with the verifier.
`Gates` calls sum-check and then `Below`. The theorem of the whole text
(`QuodSchemesTests.SumCheck.Text.code_as_said`) takes them from here.
-/

namespace QuodSchemesTests.SumCheck.Text

open Demonstrandum Demonstrandum.Text QuodSchemes.SumCheck QuodTests.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- What the prover of `Gates` does, and what both roles do together, is what the text says. -/
public theorem gates_roles_as_said (I : Interpretation sum_check.vocabulary) : ∀ line ∈ [
      ⟨.live key% "Gates" [key% "P"], Gates.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Gates" [key% "P", key% "V"],
        Gates.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩],
    (Names.ofFile (I := I) textRecords (tree_of%
      (file_characters% "../../../../../QuodSchemes/SumCheck/sum_check.quod"))).Says line := by
  each_member at_once line_holds

end QuodSchemesTests.SumCheck.Text
