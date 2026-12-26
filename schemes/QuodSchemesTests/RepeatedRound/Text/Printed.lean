module

public import QuodTests.Support.PrintedText
meta import QuodLibrary.Catalogue.Datum
meta import QuodSchemesTests.RepeatedRound.Text
import QuodLibrary.Catalogue.Datum
import QuodSchemesTests.RepeatedRound.Text

/-!
# The data of the text of the repeated round

The data that the text gives is printed as a module, which Lean reads here under `Printed`. The
kernel finds that the text gives these values.
-/

namespace QuodSchemesTests.RepeatedRound

open Quod.Frontend

printed_text (elaborateWith Text.units Text.text QuodLibrary.records)

end QuodSchemesTests.RepeatedRound
