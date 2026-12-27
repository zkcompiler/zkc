module

public import QuodTests.Frontend.Whole
meta import QuodTests.Frontend.Whole
import QuodTests.Support.SourceText

/-!
# Another token in a text of protocols

No replacement of one token (`silent`) leaves what these texts give as it is.
-/

namespace QuodTests.Frontend.Whole

open Quod.Datum Quod.Frontend

#guard silent Description.Sumcheck.vocabulary checks = some []
#guard silent Description.Thread.vocabulary Texts.threeMoves = some []
#guard silent ⟨[], [], [], []⟩ opened = some []

end QuodTests.Frontend.Whole
