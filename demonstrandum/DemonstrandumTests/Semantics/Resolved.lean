module

import Demonstrandum.Semantics.Spec.Eval

/-! The meaning of code in hand, checked. The interpreter is not exposed, so an equation here
holds only if both sides are the interpreter at the same environment and definition. -/

namespace DemonstrandumTests.Semantics.Resolved

open Demonstrandum Quod.Datum

-- The meaning of code in hand is the interpreter's on the definition, in the environment of
-- the meanings of what fills its slots: by structure, with no digest and no lookup.
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (outer first second : Def) (family : Ty)
    (naturals : List Nat) :
    meaning I (.mk outer 0 [family] [] [(.mk first 0 [] [] [] [], []), (.mk second 0 [] [] [] [], [])] [])
        naturals =
      eval I ⟨[Ty.family [] [] [] family],
        [eval I ⟨[], [], []⟩ first, eval I ⟨[], [], []⟩ second], []⟩ outer naturals :=
  rfl

-- With the fillers in the other order the equation is refused.
set_option linter.unusedVariables false in
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (outer first second : Def) : True := by
  fail_if_success
    exact (rfl :
      meaning I (.mk outer 0 [] [] [(.mk first 0 [] [] [] [], []), (.mk second 0 [] [] [] [], [])] []) [] =
        eval I ⟨[], [eval I ⟨[], [], []⟩ second, eval I ⟨[], [], []⟩ first], []⟩ outer [])
  trivial

-- An instance with one natural of its own, called at `m` and then `n`: its family is read at
-- `m`, the definition runs at `n`, and its filler, which has two naturals, is at twice `m`
-- and then whatever the definition calls it at.
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (outer callee : Def) (family : Ty)
    (m n : Nat) :
    meaning I (.mk outer 1 [family] []
        [(.mk callee 0 [] [] [] [], [.mul (.literal 2) (.parameter 0)])] []) [m, n] =
      eval I ⟨[Ty.family [m] [] [] family],
        [fun naturals => eval I ⟨[], [], []⟩ callee (2 * m :: naturals)], []⟩ outer [n] :=
  rfl

end DemonstrandumTests.Semantics.Resolved
