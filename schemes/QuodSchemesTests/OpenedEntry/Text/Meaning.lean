module

import Demonstrandum.Text.Meaning
import QuodSchemes.OpenedEntry.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of the opened entry says

The theorem has a line for the check, which asks for an entry of the vector, and for the relation.
In a line the code that the reader gave means what the text says: at every interpretation of the
vocabulary and at all arguments it asks the same questions in the same order and gives the same
value.
-/

namespace QuodSchemesTests.OpenedEntry.Text

open Demonstrandum.Text QuodSchemes.OpenedEntry

/-- **The code means what the text says**, in the check and in the relation of
`opened_entry.quod`. -/
theorem code_as_said : Says opened_entry.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/OpenedEntry/opened_entry.quod") [
      ⟨key% "accepts", accepts.linked, []⟩,
      ⟨key% "Zero", Zero.linked, []⟩] := by
  text_says

end QuodSchemesTests.OpenedEntry.Text
