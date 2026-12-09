module

import Demonstrandum.Semantics.Instantiate

/-! The law of instantiation at an instance, and the cases outside its conditions. -/

namespace DemonstrandumTests.Semantics.Instantiate

open Demonstrandum Quod.Datum

/-- A table of the declaration's first natural many items, each below its second. -/
def table : Ty := .sequence (.bounded (.parameter 1)) (.parameter 0)

-- Used in round `i` of a loop at the length `n / 2 ^ i`: the instance, at the place of use, is
-- the declaration's type at the values of the arguments there.
example (n q i : Nat) :
    (Ty.instantiate [.div (.parameter 0) (.pow (.literal 2) (.index 0)), .parameter 1] []
        table).eval [n, q] [] [i] = table.eval [n / 2 ^ i, q] [] [] := rfl

-- The same, as an instance of the law.
example (n q i : Nat) :
    (Ty.instantiate [.div (.parameter 0) (.pow (.literal 2) (.index 0)), .parameter 1] []
        table).eval [n, q] [] [i] =
      table.eval ([NatExpr.div (.parameter 0) (.pow (.literal 2) (.index 0)), .parameter 1].map
        (·.eval [n, q] [i])) ([].map (Ty.family [n, q] [] [i])) [] :=
  eval_instantiate table _ [] [] rfl rfl [n, q] [] [i]

-- With a family: the declaration's type is its family at its natural; the family given at
-- the use mentions the round of the use, and the instance is the family there.
example (n i : Nat) :
    (Ty.instantiate [.parameter 0]
        [.sequence .bool (.div (.index 0) (.pow (.literal 2) (.index 1)))]
        (.parameter 0 [.parameter 0])).eval [n] [] [i] =
      .sequence (n / 2 ^ i) (fun _ => .bool) := rfl

example (n i : Nat) :
    (Ty.parameter 0 [.parameter 0]).eval ([NatExpr.parameter 0].map (·.eval [n] [i]))
        ([Ty.sequence .bool (.div (.index 0) (.pow (.literal 2) (.index 1)))].map
          (Ty.family [n] [] [i])) [] =
      .sequence (n / 2 ^ i) (fun _ => .bool) := rfl

-- Outside the law: a type that mentions a public natural of its own place, such as the state
-- of a loop at a round. Its round is taken for a public natural of the place of use.
example :
    (Ty.instantiate [.index 0] [] (.bounded (.add (.parameter 0) (.index 0)))).eval [] [] [3, 10] ≠
      (Ty.bounded (.add (.parameter 0) (.index 0))).eval [10] [] [3] :=
  fun same => absurd (GroundTy.bounded.inj same) (by decide)

end DemonstrandumTests.Semantics.Instantiate
