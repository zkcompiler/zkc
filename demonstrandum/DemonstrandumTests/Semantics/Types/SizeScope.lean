module

import Demonstrandum.Semantics.Types.SizeScope

/-!
The scope of sizes that the operations build: the sum of a natural parameter and a literal, and
the product of a power of two with a literal, are in scope where the parameter is. The sum is out
of scope where the parameter is not given.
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

end DemonstrandumTests.Semantics.Types.SizeScope
