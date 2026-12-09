module

import Demonstrandum.Semantics.Spec.Eval

/-! The meaning of code in hand, checked. -/

namespace DemonstrandumTests.Semantics.Resolved

open Demonstrandum Quod.Datum

-- The meaning of code in hand is the interpreter's on the definition, in the environment of
-- the meanings of what fills its slots: by structure, with no digest and no lookup.
example (I : Interpretation) (outer inner : Def) (family : Ty) :
    meaning I (.mk outer [family] [.mk inner [] [] []] []) =
      eval I ⟨[⟨family, [], [], []⟩], [eval I ⟨[], [], []⟩ inner], []⟩ outer :=
  rfl

end DemonstrandumTests.Semantics.Resolved
