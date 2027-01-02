module

import Demonstrandum.Text.Meaning
import DemonstrandumTests.Support.TextLines
import QuodSchemesTests.Support.Inverses.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.PrintedText
import QuodTests.Support.SourceText
meta import QuodSchemesTests.Support.Inverses.Datum
meta import QuodSchemesTests.Support.Units

/-!
# Two inverses as a text

`inverses.quod` is a scheme of these tests and of no release. It is one round in which the prover
speaks before the coin and after it, with a sample of its own and a witness, and its check and its
relation are a conjunction. The modules of its rules stand beside it. The kernel finds that the text
gives the values of `QuodSchemesTests.Support.Inverses.Datum`, and that the code means what the text
says.
-/

namespace QuodSchemesTests.Support.Inverses.Text

open Demonstrandum.Text Quod.Frontend QuodTests.Frontend QuodSchemesTests.Support.Inverses

file_gives_data "inverses.quod" textUnits textRecords QuodSchemesTests.Support.Inverses

/-- **The code means what the text says**, in the check, the protocol and the relation of
`inverses.quod`. -/
theorem code_as_said : Says inverses.vocabulary textRecords
    (file_characters% "inverses.quod") [
      ⟨.definition key% "taken", taken.linked⟩,
      ⟨.live key% "Divides" [key% "P"],
        Divides.linked.roleProgram? inverses.vocabulary (.live [0])⟩,
      ⟨.live key% "Divides" [key% "P", key% "V"],
        Divides.linked.roleProgram? inverses.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Divides", Divides.linked.hearer? inverses.vocabulary⟩,
      ⟨.decision key% "Divides",
        Divides.linked.roleProgram? inverses.vocabulary .decide⟩,
      ⟨.definition key% "Inverse", Inverse.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.Support.Inverses.Text
