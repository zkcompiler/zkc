module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
public import Demonstrandum.Text.Meaning
public import Quod.Description.Hearer
public import QuodSchemes.OpenedEntry.Datum
public import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of the opened entry says

The theorem has a line for the check, which asks for an entry of the vector, for the relation, and
for the four programs of the protocol: what the prover does, what both roles do together, what the
verifier hears and draws, and the decision. In a line the code means what the text says: at every
interpretation of the vocabulary, at all static naturals and at all arguments it asks the same
questions in the same order and gives the same value.
-/

namespace QuodSchemesTests.OpenedEntry.Text

open Demonstrandum.Text QuodSchemes.OpenedEntry

/-- **The code means what the text says**, in the check, the protocol and the relation of
`opened_entry.quod`. -/
public theorem code_as_said : Says opened_entry.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/OpenedEntry/opened_entry.quod") [
      ⟨.definition key% "accepts", accepts.linked⟩,
      ⟨.live key% "Opening" [key% "P"],
        Opening.linked.roleProgram? opened_entry.vocabulary (.live [0])⟩,
      ⟨.live key% "Opening" [key% "P", key% "V"],
        Opening.linked.roleProgram? opened_entry.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Opening", Opening.linked.hearer? opened_entry.vocabulary⟩,
      ⟨.decision key% "Opening", Opening.linked.roleProgram? opened_entry.vocabulary .decide⟩,
      ⟨.definition key% "Zero", Zero.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.OpenedEntry.Text
