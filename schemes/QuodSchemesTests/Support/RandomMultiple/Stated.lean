module

public import Demonstrandum.Statement.Published
public import QuodLibrary.Arithmetic.Primes

/-!
# The records of the text `random_multiple` as a reader has them

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.

Of each are the types of a claim and of a witness, and the bound of its goal of soundness.
-/

namespace QuodSchemesTests.Support.RandomMultipleRules

open Quod.Datum Demonstrandum QuodLibrary.Arithmetic

@[expose] public section

/-! ## The record `Line` of `Multiples` -/

/-- The type of a claim of `Line`. -/
abbrev Line.claim : GroundTy :=
  .primitive key% "field"

/-- The type of a witness of `Line`. -/
abbrev Line.witness : GroundTy :=
  .tuple []

/-- The bound of the goal of soundness of `Line`, as the text has it. -/
noncomputable def Line.bound (n : Nat) (budget : Budget) : ENNReal :=
  (budget key% "line.queries" + n) *
      ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * ((1 : Nat) / (Primes.p25519 : Nat)))

end

end QuodSchemesTests.Support.RandomMultipleRules
