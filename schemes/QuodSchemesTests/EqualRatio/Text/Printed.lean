module

public import QuodTests.Support.PrintedText
meta import QuodSchemesTests.EqualRatio.Text
import QuodSchemesTests.EqualRatio.Text

/-!
# The data of the text of the equal ratio

The data that the text gives is printed as a module, which Lean reads here under `Printed`. The
kernel finds that the text gives these values.
-/

namespace QuodSchemesTests.EqualRatio

open Quod.Frontend

printed_text (elaborateWith Text.units Text.text QuodLibrary.records)

end QuodSchemesTests.EqualRatio
