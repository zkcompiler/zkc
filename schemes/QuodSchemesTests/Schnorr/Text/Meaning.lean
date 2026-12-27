module

import Demonstrandum.Text.Meaning
import QuodSchemes.Schnorr.Datum
import QuodSchemesTests.Support.Units
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the text of Schnorr signatures says

The theorem has a line for each definition and for the relation of the text. In a line the code that
the reader gave means what the text says: at every interpretation of the vocabulary and at all
arguments it asks the same questions in the same order and gives the same value.
-/

namespace QuodSchemesTests.Schnorr.Text

open Demonstrandum.Text QuodSchemes.Schnorr

/-- **The code means what the text says**, in every definition and in the relation of
`schnorr.quod`. -/
theorem code_as_said : Says schnorr.vocabulary textRecords
    (file_characters% "../../../QuodSchemes/Schnorr/schnorr.quod") [
      ⟨key% "check", check.linked, []⟩,
      ⟨key% "check_signature", check_signature.linked, []⟩,
      ⟨key% "extract", extract.linked, []⟩,
      ⟨key% "KeyPair", KeyPair.linked, []⟩] := by
  text_says

end QuodSchemesTests.Schnorr.Text
