module

public import QuodTests.Support.PrintedText
meta import QuodSchemesTests.OpenedEntry.Text
import QuodSchemesTests.OpenedEntry.Text

/-!
# The data of the text of the opened entry

The data that the text gives is printed as a module, which Lean reads here under `Printed`. The
kernel finds that the text gives these values.
-/

namespace QuodSchemesTests.OpenedEntry

open Quod.Frontend

printed_text (elaborateWith Text.units Text.text Text.records)

end QuodSchemesTests.OpenedEntry
