module

public import Demonstrandum.Statement.Published
public import QuodLibrary.Arithmetic.Primes

/-!
# The records of the text `two_rows` as a reader has them

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.

Of each are the types of a claim and of a witness, and the bound of its goal of soundness.

Of the numbers over which the goals are published those stand here too for which the library has no
name.
-/

namespace QuodSchemesTests.Support.TwoRowsRules

open Quod.Datum Demonstrandum QuodLibrary.Arithmetic

@[expose] public section

/-! ## The record `Rows` of `Sums` -/

/-- The type of a claim of `Rows`. -/
abbrev Rows.claim (n : Nat) : GroundTy :=
  .tuple [.primitive key% "group", .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]

/-- The type of a witness of `Rows`. -/
abbrev Rows.witness : GroundTy :=
  .tuple []

/-- The `modulus` of `Rows`, as the text has it. -/
abbrev Rows.modulus : Nat :=
  98784247763

/-- The bound of the goal of soundness of `Rows`, as the text has it. -/
noncomputable def Rows.bound (budget : Budget) : ENNReal :=
  (budget key% "line.queries" + (1 : Nat)) *
      ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * ((1 : Nat) / (Primes.mersenne : Nat)))

end

end QuodSchemesTests.Support.TwoRowsRules
