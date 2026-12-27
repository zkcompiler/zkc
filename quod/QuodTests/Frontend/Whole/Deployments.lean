module

public import QuodTests.Frontend.Whole
meta import QuodTests.Frontend.Whole
import QuodTests.Support.SourceText

/-!
# Another token in a text of schemes

No replacement of one token (`silent`) leaves what the text with two schemes gives as it is, nor
what the text gives whose bounds read numbers and have parts under names. In a text of a protocol
among three roles, the names that nothing reads can be others.
-/

namespace QuodTests.Frontend.Whole

open Quod.Datum Quod.Frontend

#guard silent Schemes.vocabulary deployed = some []
#guard silent Schemes.vocabulary measured = some []

-- In this text those are the names of two messages and of a coin that nothing reads.
#guard (silent ⟨[], [], [], []⟩ Texts.dealing).map (fun found => (found.map (·.1)).eraseDups) =
  some [⟨17, 5⟩, ⟨23, 5⟩, ⟨24, 5⟩]

end QuodTests.Frontend.Whole
