module

public import DemonstrandumTests.Text.Layers
import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import QuodTests.Support.TextLines

/-!
# The code of the text whose rounds call a protocol

The code of each definition and the programs of each protocol of the text mean what the text says,
at every number of rounds.
-/

namespace DemonstrandumTests.Text.Layers

open Demonstrandum.Text QuodTests.Frontend
open Forms (records)

/-- **The code means what the text says.** -/
theorem code_as_said : Says Printed.layers.vocabulary records characters lines := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end DemonstrandumTests.Text.Layers
