module

public import Demonstrandum.Semantics.Unsized.Code
public import QuodLibrary.PrimeGroup.Unsized
public import QuodSchemesTests.Support.TwoRows.Datum

/-!
# The functions of the text `two_rows`, as typed code and as functions

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.
-/

namespace QuodSchemesTests.Support.TwoRowsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary.PrimeGroup
    QuodSchemesTests.Support.TwoRows

@[expose] public section

variable {F G : Type} [Ring F] [AddCommGroup G] [Module F G]

/-- `added` as typed code. -/
def added.typed : Function primitives where
  parameters := [.tuple [.primitive key% "group", .sequence (.primitive key% "group")]]
  result := .primitive key% "group"
  body :=
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.function (.at 2 rfl) [] (.at [0, 1] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `added<n>(row)`. -/
def added (n : Nat) (row : G × (Nat → G) × Unit) : G :=
  stateAt (fun i s => s + row.2.1 i) row.1 n

/-- `folded` as typed code. -/
def folded.typed : Function primitives where
  parameters := [.tuple [.primitive key% "group", .sequence (.primitive key% "group")], .tuple
      [.primitive key% "group", .sequence (.primitive key% "group")], .primitive key% "field"]
  result := .tuple [.primitive key% "group", .sequence (.primitive key% "group")]
  body :=
    .compute (.part (.at 2 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 1 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more (.more .none (.at 2 rfl)) (.at 1 rfl))
      (.compute (.function (.at 3 rfl) [] (.at [6, 1] rfl)) <|
      .compute (.function (.at 2 rfl) [] (.at [3, 0] rfl)) <|
      .compute (.tuple (.at [2, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 6 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 6 rfl) (.at 0 rfl)) <|
    .compute (.function (.at 3 rfl) [] (.at [6, 0] rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [2, 0] rfl)) <|
    .compute (.part (.at 4 rfl) (.at 1 rfl)) <|
    .compute (.tuple (.at [1, 0] rfl)) <|
    .result (.at 0 rfl)

/-- The function `folded<n>(xs, ys, point)`. -/
def folded (_n : Nat) (xs : G × (Nat → G) × Unit) (ys : G × (Nat → G) × Unit) (point : F) : G ×
    (Nat → G) × Unit :=
  (xs.1 + point • ys.1, fun j => xs.2.1 j + point • ys.2.1 j, ())

/-- `Totals` as typed code. -/
def Totals.typed : Function primitives where
  parameters := [.tuple [.primitive key% "group", .tuple
      [.primitive key% "group", .sequence (.primitive key% "group")], .tuple
      [.primitive key% "group", .sequence (.primitive key% "group")]], .tuple []]
  result := .bool
  body :=
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .call added.typed.body [.parameter 0] (.at [0] rfl) <|
    .compute (.part (.at 3 rfl) (.at 2 rfl)) <|
    .call added.typed.body [.parameter 0] (.at [0] rfl) <|
    .compute (.function (.at 2 rfl) [] (.at [2, 0] rfl)) <|
    .compute (.part (.at 6 rfl) (.at 0 rfl)) <|
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `Totals<n>(claim, witness)`. -/
def Totals [DecidableEq G] (n : Nat)
    (claim : G × (G × (Nat → G) × Unit) × (G × (Nat → G) × Unit) × Unit) (_witness : Unit) : Bool :=
  decide (added n claim.2.1 + added n claim.2.2.1 = claim.1)

end

end QuodSchemesTests.Support.TwoRowsRules
