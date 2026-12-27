module

import Demonstrandum.Text.Meaning
import QuodSchemes.EqualRatio.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of the equality of two ratios says

The theorem has a line for each definition and for the relation of the text. In a line the code that
the reader gave means what the text says: at every interpretation of the vocabulary and at all
arguments it asks the same questions in the same order and gives the same value.
-/

namespace QuodSchemesTests.EqualRatio.Text

open Demonstrandum.Text QuodSchemes.EqualRatio

/-- **The code means what the text says**, in every definition and in the relation of
`equal_ratio.quod`. -/
theorem code_as_said : Says equal_ratio.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/EqualRatio/equal_ratio.quod") [
      ⟨key% "check", check.linked, []⟩,
      ⟨key% "check_proof", check_proof.linked, []⟩,
      ⟨key% "SameRatio", SameRatio.linked, []⟩] := by
  text_says

end QuodSchemesTests.EqualRatio.Text
