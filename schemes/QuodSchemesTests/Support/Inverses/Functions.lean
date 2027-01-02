module

public import Demonstrandum.Semantics.Unsized.Code
public import QuodLibrary.Arithmetic.Unsized
public import QuodSchemesTests.Support.Inverses.Datum

/-!
# The functions of the text `inverses`, as typed code and as functions

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.
-/

namespace QuodSchemesTests.Support.InversesRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary.Arithmetic
    QuodSchemesTests.Support.Inverses

@[expose] public section

variable {F : Type} [Ring F]

/-- `taken` as typed code. -/
def taken.typed : Function primitives where
  parameters := [.tuple [.primitive key% "field", .primitive key% "field"], .tuple
      [.primitive key% "field", .primitive key% "field"], .primitive key% "field"]
  result := .bool
  body :=
    .compute (.part (.at 2 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 0 rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [1, 0] rfl)) <|
    .compute (.equal .primitive (.at 0 rfl) (.at 3 rfl)) <|
    .compute (.part (.at 6 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 6 rfl) (.at 1 rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [1, 0] rfl)) <|
    .compute (.equal .primitive (.at 0 rfl) (.at 7 rfl)) <|
    .compute (.truth (.at 1 rfl) (.at [4, 0] rfl)) <|
    .result (.at 0 rfl)

/-- The function `taken(values, factors, element)`. -/
def taken [DecidableEq F] (values : F × F × Unit) (factors : F × F × Unit) (element : F) : Bool :=
  decide (values.1 * factors.1 = element) && decide (values.2.1 * factors.2.1 = element)

/-- `Inverse` as typed code. -/
def Inverse.typed : Function primitives where
  parameters := [.tuple [.primitive key% "field", .primitive key% "field"], .tuple
      [.primitive key% "field", .primitive key% "field"]]
  result := .bool
  body :=
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .call taken.typed.body [] (.at [3, 2, 0] rfl) <|
    .result (.at 0 rfl)

/-- The function `Inverse(claim, witness)`. -/
def Inverse [DecidableEq F] (claim : F × F × Unit) (witness : F × F × Unit) : Bool :=
  taken claim witness ((1 : Nat) : F)

end

end QuodSchemesTests.Support.InversesRules
