module

import Demonstrandum.Text.Meaning
import DemonstrandumTests.Support.TextLines
import QuodSchemesTests.Support.TwoRows.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.PrintedText
import QuodTests.Support.SourceText
meta import QuodSchemesTests.Support.TwoRows.Datum
meta import QuodSchemesTests.Support.Units

/-!
# The sums of two rows as a text

`two_rows.quod` is a scheme of these tests and of no release. It is over a group with its scalars
and says elements of both, one of them a scalar that the prover samples, and the modules of its
rules stand beside it. Three of its protocols belong to no scheme. In one both sides draw a scalar
that nothing reads, and in another the prover says a scalar with a whole row. The third samples a
scalar and then calls the first in a loop, and the second in a loop of its body. The kernel finds
that the text gives the values of `QuodSchemesTests.Support.TwoRows.Datum`, and that the code means
what the text says.
-/

namespace QuodSchemesTests.Support.TwoRows.Text

open Demonstrandum.Text Quod.Frontend QuodTests.Frontend QuodSchemesTests.Support.TwoRows

file_gives_data "two_rows.quod" textUnits textRecords QuodSchemesTests.Support.TwoRows

/-- **The code means what the text says**, in the definitions, the protocols and the relation of
`two_rows.quod`. -/
theorem code_as_said : Says two_rows.vocabulary textRecords (file_characters% "two_rows.quod") [
      ⟨.definition key% "added", added.linked⟩,
      ⟨.definition key% "folded", folded.linked⟩,
      ⟨.live key% "Folded" [key% "P"],
        Folded.linked.roleProgram? two_rows.vocabulary (.live [0])⟩,
      ⟨.live key% "Folded" [key% "P", key% "V"],
        Folded.linked.roleProgram? two_rows.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Folded", Folded.linked.hearer? two_rows.vocabulary⟩,
      ⟨.decision key% "Folded", Folded.linked.roleProgram? two_rows.vocabulary .decide⟩,
      ⟨.live key% "Sums" [key% "P"],
        Sums.linked.roleProgram? two_rows.vocabulary (.live [0])⟩,
      ⟨.live key% "Sums" [key% "P", key% "V"],
        Sums.linked.roleProgram? two_rows.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Sums", Sums.linked.hearer? two_rows.vocabulary⟩,
      ⟨.decision key% "Sums", Sums.linked.roleProgram? two_rows.vocabulary .decide⟩,
      ⟨.live key% "Scalars" [key% "P"],
        Scalars.linked.roleProgram? two_rows.vocabulary (.live [0])⟩,
      ⟨.live key% "Scalars" [key% "P", key% "V"],
        Scalars.linked.roleProgram? two_rows.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Scalars", Scalars.linked.hearer? two_rows.vocabulary⟩,
      ⟨.decision key% "Scalars", Scalars.linked.roleProgram? two_rows.vocabulary .decide⟩,
      ⟨.live key% "Moved" [key% "P"],
        Moved.linked.roleProgram? two_rows.vocabulary (.live [0])⟩,
      ⟨.live key% "Moved" [key% "P", key% "V"],
        Moved.linked.roleProgram? two_rows.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Moved", Moved.linked.hearer? two_rows.vocabulary⟩,
      ⟨.decision key% "Moved", Moved.linked.roleProgram? two_rows.vocabulary .decide⟩,
      ⟨.live key% "Repeated" [key% "P"],
        Repeated.linked.roleProgram? two_rows.vocabulary (.live [0])⟩,
      ⟨.live key% "Repeated" [key% "P", key% "V"],
        Repeated.linked.roleProgram? two_rows.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Repeated", Repeated.linked.hearer? two_rows.vocabulary⟩,
      ⟨.decision key% "Repeated", Repeated.linked.roleProgram? two_rows.vocabulary .decide⟩,
      ⟨.definition key% "Totals", Totals.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.Support.TwoRows.Text
