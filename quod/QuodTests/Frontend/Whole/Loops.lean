module

public import QuodTests.Frontend.Whole
meta import QuodTests.Frontend.Whole
import QuodTests.Support.SourceText

/-!
# Another token in a text of protocols with loops

No replacement of one token (`silent`) leaves what these texts give as it is.
-/

namespace QuodTests.Frontend.Whole

open Quod.Datum Quod.Frontend

#guard silent Description.Thread.rounds.vocabulary Texts.rounds = some []
#guard silent Description.Sumcheck.vocabulary Texts.sumcheckRounds = some []

end QuodTests.Frontend.Whole
