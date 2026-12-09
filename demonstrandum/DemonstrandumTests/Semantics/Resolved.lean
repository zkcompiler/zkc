module

import Demonstrandum.Semantics.Spec.Eval

/-! The meaning of code in hand, checked. The interpreter is not exposed, so an equation here
holds only if both sides are the interpreter at the same environment and definition. -/

namespace DemonstrandumTests.Semantics.Resolved

open Demonstrandum Quod.Datum

-- The meaning of code in hand is the interpreter's on the definition, in the environment of
-- the meanings of what fills its slots: by structure, with no digest and no lookup.
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (outer first second : Def) (family : Ty) :
    meaning I (.mk outer [family] [.mk first [] [] [], .mk second [] [] []] []) =
      eval I ⟨[Ty.family [] [] [] family],
        [eval I ⟨[], [], []⟩ first, eval I ⟨[], [], []⟩ second], []⟩ outer :=
  rfl

-- With the fillers in the other order the equation is refused.
set_option linter.unusedVariables false in
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (outer first second : Def) : True := by
  fail_if_success
    exact (rfl :
      meaning I (.mk outer [] [.mk first [] [] [], .mk second [] [] []] []) =
        eval I ⟨[], [eval I ⟨[], [], []⟩ second, eval I ⟨[], [], []⟩ first], []⟩ outer)
  trivial

end DemonstrandumTests.Semantics.Resolved
