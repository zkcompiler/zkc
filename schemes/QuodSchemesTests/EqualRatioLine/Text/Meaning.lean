module

import Demonstrandum.Text.Meaning
import QuodSchemes.EqualRatioLine.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of the equality of two ratios with a verifier that answers says

The theorem has a line for each definition and for the relation of the text. In a line the code that
the reader gave means what the text says: at every interpretation of the vocabulary and at all
arguments it asks the same questions in the same order and gives the same value.
-/

namespace QuodSchemesTests.EqualRatioLine.Text

open Demonstrandum.Text QuodSchemes.EqualRatioLine

/-- **The code means what the text says**, in every definition and in the relation of
`equal_ratio_line.quod`. -/
theorem code_as_said : Says equal_ratio_line.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod") [
      ⟨key% "check", check.linked, []⟩,
      ⟨key% "SameRatio", SameRatio.linked, []⟩] := by
  text_says

end QuodSchemesTests.EqualRatioLine.Text
