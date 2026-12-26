module

import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Semantics.Types.SizeScope

/-!
The scope of sizes that the operations build: the sum of a natural parameter and a literal, and
the product of a power of two with a literal, are in scope where the parameter is. The sum, the
product and the power are out of scope where the parameter is not given, so each law needs its
premises: a law of the sum with no premise on the first summand contradicts the control.
-/

namespace DemonstrandumTests.Semantics.Types.SizeScope

open Quod.Datum

example : ((Size.parameter 0).add (Size.literal 3)).wellScoped 1 0 = true :=
  Size.wellScoped_add _ _ (by rw [Size.wellScoped_parameter]; rfl) (Size.wellScoped_literal _ _ _)

example : ((Size.two (Size.parameter 0)).mul (Size.literal 5)).wellScoped 1 0 = true :=
  Size.wellScoped_mul _ _ (Size.wellScoped_two _ (by rw [Size.wellScoped_parameter]; rfl))
    (Size.wellScoped_literal _ _ _)

-- Control: the sum names the second natural, which one natural does not give.
example : ((Size.parameter 1).add (Size.literal 3)).wellScoped 1 0 = false := by decide +kernel

-- Controls: the product and the power name it too.
example : ((Size.two (Size.parameter 1)).mul (Size.literal 5)).wellScoped 1 0 = false := by
  decide +kernel
example : (Size.two (Size.parameter 1)).wellScoped 1 0 = false := by decide +kernel

-- Control: the law of the sum needs its premise on the first summand.
example (law : ∀ (naturals indices : Nat) (first second : Size),
    second.wellScoped naturals indices = true →
      (first.add second).wellScoped naturals indices = true) : False := by
  have control : ((Size.parameter 1).add (Size.literal 3)).wellScoped 1 0 = false := by
    decide +kernel
  exact absurd (law 1 0 _ _ (Size.wellScoped_literal _ _ _)) (by rw [control]; decide)

end DemonstrandumTests.Semantics.Types.SizeScope
