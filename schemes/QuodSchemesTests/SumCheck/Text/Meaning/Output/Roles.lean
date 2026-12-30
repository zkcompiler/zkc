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
# What the text says of the outputs of a circuit: the roles

The lines of what the roles of `Output` do: the prover by itself, and the prover with the verifier.
`Output` calls `Pick` in each round and then `OutputAt`. The theorem of the whole text
(`QuodSchemesTests.SumCheck.Text.code_as_said`) takes them from here.
-/

namespace QuodSchemesTests.SumCheck.Text

open Demonstrandum Demonstrandum.Text QuodSchemes.SumCheck QuodTests.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- What the prover of `Output` does, and what both roles do together, is what the text says. -/
public theorem output_roles_as_said (I : Interpretation sum_check.vocabulary) : ∀ line ∈ [
      ⟨.live key% "Output" [key% "P"],
        Output.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Output" [key% "P", key% "V"],
        Output.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩],
    (Names.ofFile (I := I) textRecords (tree_of%
      (file_characters% "../../../../../QuodSchemes/SumCheck/sum_check.quod"))).Says line := by
  each_member at_once line_holds

end QuodSchemesTests.SumCheck.Text
