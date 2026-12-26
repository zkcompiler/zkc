module

public import QuodTests.Support.PrintedText
meta import QuodLibrary.Catalogue.Datum
meta import QuodSchemesTests.EqualRatioLine.Text
import QuodLibrary.Catalogue.Datum
import QuodSchemesTests.EqualRatioLine.Text

/-!
# The data of the text of the equal ratio over the line

The data that the text gives is printed as a module, which Lean reads here under `Printed`. The
kernel finds that the text gives these values.
-/

namespace QuodSchemesTests.EqualRatioLine

open Quod.Frontend

printed_text (elaborateWith Text.units Text.text QuodLibrary.records)

end QuodSchemesTests.EqualRatioLine
