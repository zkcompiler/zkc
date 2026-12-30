module

public import QuodTests.Frontend.Whole
meta import QuodTests.Frontend.Whole
import QuodTests.Support.SourceText

/-!
# Another token in a text of definitions

No replacement of one token (`silent`) leaves what these texts give as it is.
-/

namespace QuodTests.Frontend.Whole

open Quod.Datum Quod.Frontend

#guard silent Description.Thread.vocabulary Texts.schnorr = some []
#guard silent Description.Thread.halve.vocabulary Texts.halving = some []
#guard silent Description.Folding.vocabulary Texts.folding = some []
#guard silent Description.Sumcheck.vocabulary calls = some []
#guard silent ⟨[], [], [], []⟩ related = some []

-- The test sees a replacement that makes no difference: a name in a body that nothing reads can be
-- any name of the lines before it but those of the definition.
#guard silent Description.Sumcheck.vocabulary (characters% "module m
def f(x: field) -> field:
    y = field::mul(x, x)
    return x") = some ([key% "m", key% "use", key% "vocabulary"].map (⟨4, 5⟩, .name ·))

end QuodTests.Frontend.Whole
