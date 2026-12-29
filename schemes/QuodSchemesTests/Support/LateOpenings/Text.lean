module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Text.Meaning
import QuodSchemesTests.Support.LateOpenings.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.PrintedText
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines
meta import QuodSchemesTests.Support.LateOpenings.Datum
meta import QuodSchemesTests.Support.Units

/-!
# Openings that come after a later message as a text

`late_openings.quod` is a scheme of these tests and of no release. The native side is tried on its
proofs (`QuodSchemesTests.Support.ReleaseCases.lateOpenings`), and so are the rules for the bytes of
a proof: three openings stand at the end of a proof in the order in which the checks ask for them,
though the first check stands before a natural that is said and before the second commitment. The
two commitments are of two kinds, by two units. The kernel finds that the text gives the values of
`QuodSchemesTests.Support.LateOpenings.Datum`, and that the code means what the text says.
-/

namespace QuodSchemesTests.Support.LateOpenings.Text

open Demonstrandum.Text Quod.Frontend QuodTests.Frontend QuodSchemesTests.Support.LateOpenings

file_gives_data "late_openings.quod" textUnits textRecords QuodSchemesTests.Support.LateOpenings

/-- **The code means what the text says**, in the two checks, the protocol and the relation of
`late_openings.quod`. -/
theorem code_as_said : Says late_openings.vocabulary textRecords
    (file_characters% "late_openings.quod") [
      ⟨.definition key% "above", above.linked⟩,
      ⟨.definition key% "adds", adds.linked⟩,
      ⟨.live key% "Above" [key% "P"],
        Above.linked.roleProgram? late_openings.vocabulary (.live [0])⟩,
      ⟨.live key% "Above" [key% "P", key% "V"],
        Above.linked.roleProgram? late_openings.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Above", Above.linked.hearer? late_openings.vocabulary⟩,
      ⟨.decision key% "Above", Above.linked.roleProgram? late_openings.vocabulary .decide⟩,
      ⟨.definition key% "Over", Over.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.Support.LateOpenings.Text
