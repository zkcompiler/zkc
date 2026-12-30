module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
public import Demonstrandum.Text.Meaning
public import Quod.Description.Hearer
public import QuodSchemes.SumCheck.Datum
import QuodSchemesTests.SumCheck.Text.Meaning.Functions
import QuodSchemesTests.SumCheck.Text.Meaning.Gates.Roles
import QuodSchemesTests.SumCheck.Text.Meaning.Gates.Verdict
import QuodSchemesTests.SumCheck.Text.Meaning.Layer
import QuodSchemesTests.SumCheck.Text.Meaning.Output.Roles
import QuodSchemesTests.SumCheck.Text.Meaning.Output.Verdict
import QuodSchemesTests.SumCheck.Text.Meaning.OutputAt.Roles
import QuodSchemesTests.SumCheck.Text.Meaning.OutputAt.Verdict
import QuodSchemesTests.SumCheck.Text.Meaning.Product
import QuodSchemesTests.SumCheck.Text.Meaning.Rounds
import QuodSchemesTests.SumCheck.Text.Meaning.SumCheck
public import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of sum-check, of a tree of products and of a circuit says

The theorem has a line for each definition, for each relation, and for the four programs of each
protocol: what the prover does, what both roles do together, what is heard, and the decision. In a
line the code means what the text says: at every interpretation of the vocabulary, at all static
naturals and at all arguments it asks the same questions in the same order and gives the same value.

What a protocol does has in it what the protocols do that it calls, so the kernel is longest at the
lines of the outputs of a circuit. The lines are proved in modules of their own, each of which it
checks beside the others.
-/

namespace QuodSchemesTests.SumCheck.Text

open Demonstrandum.Text QuodSchemes.SumCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-- **The code means what the text says**, in the definitions, the protocols and the relations of
`sum_check.quod`. -/
public theorem code_as_said : Says sum_check.vocabulary textRecords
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
      ⟨.live key% "Below" [key% "P"], Below.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Below" [key% "P", key% "V"],
        Below.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Below", Below.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Below", Below.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.live key% "Gates" [key% "P"], Gates.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Gates" [key% "P", key% "V"],
        Gates.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Gates", Gates.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Gates", Gates.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.definition key% "carried", carried.linked⟩,
      ⟨.definition key% "below", below.linked⟩,
      ⟨.live key% "OutputAt" [key% "P"],
        OutputAt.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "OutputAt" [key% "P", key% "V"],
        OutputAt.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "OutputAt", OutputAt.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "OutputAt", OutputAt.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.definition key% "through", through.linked⟩,
      ⟨.definition key% "ComputesAt", ComputesAt.linked⟩,
      ⟨.definition key% "agree", agree.linked⟩,
      ⟨.live key% "Pick" [key% "P"], Pick.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Pick" [key% "P", key% "V"],
        Pick.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Pick", Pick.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Pick", Pick.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.live key% "Output" [key% "P"],
        Output.linked.roleProgram? sum_check.vocabulary (.live [0])⟩,
      ⟨.live key% "Output" [key% "P", key% "V"],
        Output.linked.roleProgram? sum_check.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Output", Output.linked.hearer? sum_check.vocabulary⟩,
      ⟨.decision key% "Output", Output.linked.roleProgram? sum_check.vocabulary .decide⟩,
      ⟨.definition key% "Computes", Computes.linked⟩] := by
  text_says using functions_as_said, rounds_as_said, sumCheck_as_said, layer_as_said,
    product_as_said, gates_roles_as_said, gates_verdict_as_said, outputAt_roles_as_said,
    outputAt_verdict_as_said, output_roles_as_said, output_verdict_as_said

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.SumCheck.Text
