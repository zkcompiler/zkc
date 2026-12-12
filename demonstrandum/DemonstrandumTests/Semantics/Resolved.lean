module

import Demonstrandum.Semantics.Spec.Eval
import Demonstrandum.Semantics.Checked.Strict
import Demonstrandum.Semantics.Types.Size

/-! The meaning of code in hand. The definitions here are variables, so an equation holds
only where both sides are the interpreter at the same environment and definition. -/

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

/-- The leading natural of a filler: twice the instance's own natural. -/
def twice : Size := (Size.literal 2).mul (.parameter 0)

/-- The leading natural, a size, has its value at the instance's natural: twice `m`. -/
theorem twice_at (m : Nat) : [twice].mapM (sized [m] []) = .ok [2 * m] := by
  rw [mapM_sized_of_wellScoped [m] [] [twice] rfl, List.map_cons, List.map_nil, twice,
    Size.eval_mul, Size.eval_literal, Size.eval_parameter]
  rfl

-- An instance with one natural of its own, called at `m` and then `n`: its family is read at
-- `m`, the definition runs at `n`, and its filler, which has two naturals, is at twice `m`
-- and then whatever the definition calls it at.
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (outer callee : Def) (family : Ty)
    (m n : Nat) :
    meaning I (.mk outer 1 [family] [] [(.mk callee 0 [] [] [] [], [twice])] []) [m, n] =
      eval I ⟨[Ty.family [m] [] [] family],
        [fun naturals => eval I ⟨[], [], []⟩ callee (2 * m :: naturals)], []⟩ outer [n] := by
  show eval I ⟨[Ty.family [m] [] [] family],
      [fun given values =>
        match [twice].mapM (sized [m] []) with
        | .ok sizes => meaning I (.mk callee 0 [] [] [] []) (sizes ++ given) values
        | .error which => exit which], []⟩ outer [n] = _
  rw [twice_at]
  rfl

end DemonstrandumTests.Semantics.Resolved
