module

public import DemonstrandumTests.Text.Sequences
import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import QuodTests.Support.TextLines

/-!
# The code of the text with sequences that rounds make

The code of each definition and the programs of each protocol of the text mean what the text says,
at every length and every number of rounds.
-/

namespace DemonstrandumTests.Text.Sequences

open Demonstrandum.Text QuodTests.Frontend
open Forms (records)

/-- **The code means what the text says.** -/
theorem code_as_said : Says Printed.sequences.vocabulary records characters lines := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end DemonstrandumTests.Text.Sequences
