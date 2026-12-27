module

public import Demonstrandum.Text.Meaning
public import DemonstrandumTests.Text.Forms
public import QuodTests.Cli.Linear.Datum
import QuodTests.Cli.Row.Datum
import QuodTests.Cli.Shapes.Datum
import QuodTests.Frontend.Schemes
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the texts of the tests say

The code of each definition and of each relation in a text means what the text says: in the text
with each form of the language, and in the texts of the tests that have files. A definition with
static naturals has a line at some of them.
-/

namespace DemonstrandumTests.Text

open Demonstrandum.Text QuodTests.Frontend

namespace Forms

/-- The code of the text with each form, by its names. -/
@[expose] public def lines : List Line := [
  ⟨key% "asked", Printed.asked.linked, []⟩,
  ⟨key% "second", Printed.second.linked, []⟩,
  ⟨key% "constants", Printed.constants.linked, []⟩,
  ⟨key% "sizes", Printed.sizes.linked, [3, 5]⟩,
  ⟨key% "parts", Printed.parts.linked, []⟩,
  ⟨key% "single", Printed.single.linked, []⟩,
  ⟨key% "items", Printed.items.linked, []⟩,
  ⟨key% "choices", Printed.choices.linked, []⟩,
  ⟨key% "signs", Printed.signs.linked, []⟩,
  ⟨key% "longer", Printed.longer.linked, [2, 5]⟩,
  ⟨key% "twice", Printed.twice.linked, []⟩,
  ⟨key% "updates", Printed.updates.linked, []⟩,
  ⟨key% "questions", Printed.questions.linked, []⟩,
  ⟨key% "orders", Printed.orders.linked, []⟩,
  ⟨key% "skips", Printed.skips.linked, []⟩,
  ⟨key% "declines", Printed.declines.linked, []⟩,
  ⟨key% "rounds", Printed.rounds.linked, []⟩,
  ⟨key% "grows", Printed.grows.linked, []⟩,
  ⟨key% "widens", Printed.widens.linked, []⟩,
  ⟨key% "table", Printed.table.linked, [2, 3]⟩,
  ⟨key% "collects", Printed.collects.linked, []⟩,
  ⟨key% "keeps", Printed.keeps.linked, []⟩,
  ⟨key% "Scaled", Printed.Scaled.linked, [3]⟩,
  ⟨key% "Tripled", Printed.Tripled.linked, []⟩,
  ⟨key% "Summed", Printed.Summed.linked, [2]⟩,
  ⟨key% "Shown", Printed.Shown.linked, []⟩]

set_option maxHeartbeats 800000 in
-- One proof has the lines of the whole text, and a loop with values that are not known is long.
/-- **The code means what the text says**, in each form of the language. -/
theorem code_as_said : Says Printed.forms.vocabulary records characters lines := by
  text_says

end Forms

namespace Linear

open QuodTests.Cli.Linear

/-- The code of `linear.quod`, by its names. -/
@[expose] public def lines : List Line := [
  ⟨key% "check", check.linked, []⟩, ⟨key% "tagged", tagged.linked, []⟩,
  ⟨key% "Known", Known.linked, []⟩]

/-- The code of `linear.quod` means what the text says. -/
theorem code_as_said : Says linear.vocabulary (Units.records ++ Schemes.records)
    (file_characters% "../../../quod/QuodTests/Cli/Linear/linear.quod") lines := by
  text_says

end Linear

namespace Row

open QuodTests.Cli.Row

/-- The code of `row.quod` means what the text says, the check at the size at which the protocol of
the text calls it. -/
theorem code_as_said : Says row.vocabulary (Units.records ++ Schemes.records)
    (file_characters% "../../../quod/QuodTests/Cli/Row/row.quod") [
      ⟨key% "same", same.linked, [2]⟩, ⟨key% "All", All.linked, []⟩] := by
  text_says

end Row

namespace Shapes

open QuodTests.Cli.Shapes

/-- The code of `shapes.quod` means what the text says: the relations of two of its protocols. -/
theorem code_as_said : Says shapes.vocabulary (Units.records ++ Schemes.records)
    (file_characters% "../../../quod/QuodTests/Cli/Shapes/shapes.quod") [
      ⟨key% "Kept", Kept.linked, []⟩, ⟨key% "Held", Held.linked, []⟩] := by
  text_says

end Shapes

end DemonstrandumTests.Text
