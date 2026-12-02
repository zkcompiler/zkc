module

public import Zkc.Core.Statements
import Zkc.Core.Scheme.Identity

public section

/-!
The statements about a scheme's identity and resolution that are proved.

`schemeIdentity` meets `Statements.identityReads`: it reads the declaration and the erased
definitions that the entry and the declaration reach.
-/

namespace Zkc.Core

variable {V : Vocabulary}

/-- `schemeIdentity` satisfies `Statements.identityReads`. -/
theorem schemeIdentity_identityReads (enc : VocabEncoder V) (c : Functions V)
    (hid : c.identity = schemeIdentity enc) : Statements.identityReads c := by
  intro a a' declaration same
  rw [hid]
  unfold schemeIdentity
  dsimp only
  rw [same]

end Zkc.Core
