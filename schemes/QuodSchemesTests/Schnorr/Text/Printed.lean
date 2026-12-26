module

public import QuodTests.Support.PrintedText
meta import QuodSchemesTests.Schnorr.Text
import QuodSchemesTests.Schnorr.Text

/-!
# The data of the text of the signature of Schnorr

The data that the text gives is printed as a module, which Lean reads here under `Printed`. The
kernel finds that the text gives these values.
-/

namespace QuodSchemesTests.Schnorr

open Quod.Frontend

printed_text (elaborateWith Text.units Text.text Text.records)

end QuodSchemesTests.Schnorr
