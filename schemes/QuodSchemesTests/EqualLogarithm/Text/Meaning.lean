module

import Demonstrandum.Text.Meaning
import QuodSchemes.EqualLogarithm.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of the equality of two logarithms says

The theorem has a line for the definition and for the relation of the text. In a line the code that
the reader gave means what the text says: at every interpretation of the vocabulary and at all
arguments it asks the same questions in the same order and gives the same value.
-/

namespace QuodSchemesTests.EqualLogarithm.Text

open Demonstrandum.Text QuodSchemes.EqualLogarithm

/-- **The code means what the text says**, in the definition and in the relation of
`equal_logarithm.quod`. -/
theorem code_as_said : Says equal_logarithm.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/EqualLogarithm/equal_logarithm.quod") [
      ⟨key% "check", check.linked, []⟩,
      ⟨key% "SameLogarithm", SameLogarithm.linked, []⟩] := by
  text_says

end QuodSchemesTests.EqualLogarithm.Text
