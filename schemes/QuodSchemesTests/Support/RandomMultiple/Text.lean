module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Text.Meaning
import QuodSchemesTests.Support.RandomMultiple.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.PrintedText
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines
meta import QuodSchemesTests.Support.RandomMultiple.Datum
meta import QuodSchemesTests.Support.Units

/-!
# Random multiples of an element as a text

`random_multiple.quod` is a scheme of these tests and of no release. It is small and has a check, a
coin, a loop that calls, a relation and two goals, and the modules of its rules stand beside it. The
kernel finds that the text gives the values of `QuodSchemesTests.Support.RandomMultiple.Datum`, and
that the code means what the text says.
-/

namespace QuodSchemesTests.Support.RandomMultiple.Text

open Demonstrandum.Text Quod.Frontend QuodTests.Frontend QuodSchemesTests.Support.RandomMultiple

file_gives_data "random_multiple.quod" textUnits textRecords QuodSchemesTests.Support.RandomMultiple

/-- **The code means what the text says**, in the check, the two protocols and the relation of
`random_multiple.quod`. -/
theorem code_as_said : Says random_multiple.vocabulary textRecords
    (file_characters% "random_multiple.quod") [
      ⟨.definition key% "is_zero", is_zero.linked⟩,
      ⟨.live key% "Multiple" [key% "P"],
        Multiple.linked.roleProgram? random_multiple.vocabulary (.live [0])⟩,
      ⟨.live key% "Multiple" [key% "P", key% "V"],
        Multiple.linked.roleProgram? random_multiple.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Multiple", Multiple.linked.hearer? random_multiple.vocabulary⟩,
      ⟨.decision key% "Multiple",
        Multiple.linked.roleProgram? random_multiple.vocabulary .decide⟩,
      ⟨.live key% "Multiples" [key% "P"],
        Multiples.linked.roleProgram? random_multiple.vocabulary (.live [0])⟩,
      ⟨.live key% "Multiples" [key% "P", key% "V"],
        Multiples.linked.roleProgram? random_multiple.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Multiples", Multiples.linked.hearer? random_multiple.vocabulary⟩,
      ⟨.decision key% "Multiples",
        Multiples.linked.roleProgram? random_multiple.vocabulary .decide⟩,
      ⟨.definition key% "Zero", Zero.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.Support.RandomMultiple.Text
