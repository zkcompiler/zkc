module

public import Demonstrandum.Statement.Published
public import QuodLibrary.Arithmetic.Primes

/-!
# The records of the text `sum_check` as a reader has them

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.

Of each are the types of a claim and of a witness, and the bound of its goal of soundness.
-/

namespace QuodSchemes.SumCheckRules

open Quod.Datum Demonstrandum QuodLibrary.Arithmetic

@[expose] public section

/-! ## The record `Table` of `Sum` -/

/-- The type of a claim of `Table`. -/
abbrev Table.claim (d n : Nat) : GroundTy :=
  .tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ => .primitive key% "field",
      .primitive key% "field"]

/-- The type of a witness of `Table`. -/
abbrev Table.witness : GroundTy :=
  .tuple []

/-- The bound of the goal of soundness of `Table`, as the text has it. -/
noncomputable def Table.bound (d n : Nat) (budget : Budget) : ENNReal :=
  (budget key% "line.queries" + n) *
      ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * (d / (Primes.p25519 : Nat)))

/-! ## The record `Tree` of `Product` -/

/-- The type of a claim of `Tree`. -/
abbrev Tree.claim (n : Nat) : GroundTy :=
  .tuple [.sequence (2 ^ n) fun _ => .primitive key% "field", .primitive key% "field"]

/-- The type of a witness of `Tree`. -/
abbrev Tree.witness : GroundTy :=
  .tuple []

/-- The bound of the goal of soundness of `Tree`, as the text has it. -/
noncomputable def Tree.bound (n : Nat) (budget : Budget) : ENNReal :=
  (budget key% "line.queries" + (n * (n + 1) : Nat) / (2 : Nat)) *
      ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * ((3 : Nat) / (Primes.p25519 : Nat)))

/-! ## The record `CircuitAt` of `OutputAt` -/

/-- The type of a claim of `CircuitAt`. -/
abbrev CircuitAt.claim (w n : Nat) : GroundTy :=
  .tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
      [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
      .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence w
      fun _ => .primitive key% "field", .primitive key% "field"]

/-- The type of a witness of `CircuitAt`. -/
abbrev CircuitAt.witness : GroundTy :=
  .tuple []

/-- The bound of the goal of soundness of `CircuitAt`, as the text has it. -/
noncomputable def CircuitAt.bound (w n : Nat) (budget : Budget) : ENNReal :=
  (budget key% "line.queries" + (n * (2 * w + 2) : Nat)) *
      ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) * ((3 : Nat) / (Primes.p25519 : Nat)))

/-! ## The record `Circuit` of `Output` -/

/-- The type of a claim of `Circuit`. -/
abbrev Circuit.claim (w n : Nat) : GroundTy :=
  .tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
      [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
      .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence
      (2 ^ w) fun _ => .primitive key% "field"]

/-- The type of a witness of `Circuit`. -/
abbrev Circuit.witness : GroundTy :=
  .tuple []

/-- The bound of the goal of soundness of `Circuit`, as the text has it. -/
noncomputable def Circuit.bound (w n : Nat) (budget : Budget) : ENNReal :=
  (budget key% "line.queries" + (1 + n * (2 * w + 2) : Nat)) *
      (((2 ^ 256 + 1) ^ (w + 1) : Nat) / (2 ^ (256 * (w + 1)) : Nat) *
      ((w + 3 : Nat) / (Primes.p25519 : Nat)))

end

end QuodSchemes.SumCheckRules
