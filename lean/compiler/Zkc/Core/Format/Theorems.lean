module

public import Zkc.Core.Statements
import Zkc.Core.Format.Canonical

public section

/-!
The canonical format meets the statement about formats.
-/

namespace Zkc.Core

variable {V : Vocabulary}

/-- `canonicalFormat` satisfies `Statements.formats`. -/
theorem canonicalFormat_formats (c : Functions V)
    (hfmt : c.format = fun M codecs τ => canonicalFormat M codecs τ) :
    Statements.formats c := by
  intro M codecs τ
  rw [hfmt]
  exact ⟨canonicalFormat_lawful M codecs τ, canonicalFormat_bytes M codecs τ⟩

end Zkc.Core
