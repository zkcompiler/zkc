module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
public import Demonstrandum.Text.Meaning
public import Quod.Description.Hearer
public import QuodSchemes.RepeatedRound.Datum
public import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of the repeated round says

The theorem has a line for each definition, for the relation, and for the four programs of each of
the two protocols: what the prover does, what both roles do together, what the verifier hears and
draws, and the decision. In a line the code means what the text says: at every interpretation of the
vocabulary, at all static naturals and at all arguments it asks the same questions in the same order
and gives the same value.

A line is of all static naturals. So the number of rounds is any number, and so is the top value of
a challenge.
-/

namespace QuodSchemesTests.RepeatedRound.Text

open Demonstrandum.Text QuodSchemes.RepeatedRound

/-- **The code means what the text says**, in the definitions, the protocols and the relation of
`repeated_round.quod`. -/
public theorem code_as_said : Says repeated_round.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/RepeatedRound/repeated_round.quod") [
      ⟨.definition key% "passes", passes.linked⟩,
      ⟨.definition key% "holds", holds.linked⟩,
      ⟨.live key% "Round" [key% "P"],
        Round.linked.roleProgram? repeated_round.vocabulary (.live [0])⟩,
      ⟨.live key% "Round" [key% "P", key% "V"],
        Round.linked.roleProgram? repeated_round.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Round", Round.linked.hearer? repeated_round.vocabulary⟩,
      ⟨.decision key% "Round", Round.linked.roleProgram? repeated_round.vocabulary .decide⟩,
      ⟨.live key% "Repeated" [key% "P"],
        Repeated.linked.roleProgram? repeated_round.vocabulary (.live [0])⟩,
      ⟨.live key% "Repeated" [key% "P", key% "V"],
        Repeated.linked.roleProgram? repeated_round.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Repeated", Repeated.linked.hearer? repeated_round.vocabulary⟩,
      ⟨.decision key% "Repeated", Repeated.linked.roleProgram? repeated_round.vocabulary .decide⟩,
      ⟨.definition key% "Valid", Valid.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.RepeatedRound.Text
