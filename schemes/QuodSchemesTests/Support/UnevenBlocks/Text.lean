module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Text.Meaning
import QuodSchemesTests.Support.UnevenBlocks.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.PrintedText
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines
meta import QuodSchemesTests.Support.UnevenBlocks.Datum
meta import QuodSchemesTests.Support.Units

/-!
# Coins in blocks of one, three and one as a text

`uneven_blocks.quod` is a scheme of these tests and of no release. The native side is tried on its
proofs (`QuodSchemesTests.Support.ReleaseCases.unevenBlocks`), and so are the rules for the bytes of
a proof: a block has fewer coins than another one, the first block comes before any message, the
static natural has two digits, a coin has more values than the square root of the number of the
strings that it is read from, and the use of the line has another name than `line`. The kernel finds
that the text gives the values of `QuodSchemesTests.Support.UnevenBlocks.Datum`, and that the code
means what the text says.
-/

namespace QuodSchemesTests.Support.UnevenBlocks.Text

open Demonstrandum.Text Quod.Frontend QuodTests.Frontend QuodSchemesTests.Support.UnevenBlocks

file_gives_data "uneven_blocks.quod" textUnits textRecords QuodSchemesTests.Support.UnevenBlocks

/-- **The code means what the text says**, in the check, the protocol and the relation of
`uneven_blocks.quod`. -/
theorem code_as_said : Says uneven_blocks.vocabulary textRecords
    (file_characters% "uneven_blocks.quod") [
      ⟨.definition key% "compare", compare.linked⟩,
      ⟨.live key% "Uneven" [key% "P"],
        Uneven.linked.roleProgram? uneven_blocks.vocabulary (.live [0])⟩,
      ⟨.live key% "Uneven" [key% "P", key% "V"],
        Uneven.linked.roleProgram? uneven_blocks.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Uneven", Uneven.linked.hearer? uneven_blocks.vocabulary⟩,
      ⟨.decision key% "Uneven", Uneven.linked.roleProgram? uneven_blocks.vocabulary .decide⟩,
      ⟨.definition key% "Same", Same.linked⟩] := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end QuodSchemesTests.Support.UnevenBlocks.Text
