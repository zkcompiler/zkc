module

public import Demonstrandum.Statement.Published
public import QuodLibrary.Arithmetic.Primes

/-!
# The records of the text `inverses` as a reader has them

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.

Of each are the types of a claim and of a witness, and the bound of its goal of soundness.
-/

namespace QuodSchemesTests.Support.InversesRules

open Quod.Datum Demonstrandum QuodLibrary.Arithmetic

@[expose] public section

/-! ## The record `Nonzero` of `Divides` -/

/-- The type of a claim of `Nonzero`. -/
abbrev Nonzero.claim : GroundTy :=
  .tuple [.primitive key% "field", .primitive key% "field"]

/-- The type of a witness of `Nonzero`. -/
abbrev Nonzero.witness : GroundTy :=
  .tuple [.primitive key% "field", .primitive key% "field"]

/-- The bound of the goal of soundness of `Nonzero`, as the text has it. -/
noncomputable def Nonzero.bound (budget : Budget) : ENNReal :=
  (budget key% "line.queries" + (1 : Nat)) *
      ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * ((1 : Nat) / (Primes.p25519 : Nat)))

end

end QuodSchemesTests.Support.InversesRules
