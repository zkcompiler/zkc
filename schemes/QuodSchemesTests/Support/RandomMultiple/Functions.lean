module

public import Demonstrandum.Semantics.Unsized.Code
public import QuodLibrary.Arithmetic.Unsized
public import QuodSchemesTests.Support.RandomMultiple.Datum

/-!
# The functions of the text `random_multiple`, as typed code and as functions

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.
-/

namespace QuodSchemesTests.Support.RandomMultipleRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary.Arithmetic
    QuodSchemesTests.Support.RandomMultiple

@[expose] public section

variable {F : Type} [Ring F]

/-- `is_zero` as typed code. -/
def is_zero.typed : Function primitives where
  parameters := [.primitive key% "field"]
  result := .bool
  body :=
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .compute (.equal .primitive (.at 2 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `is_zero(value)`. -/
def is_zero [DecidableEq F] (value : F) : Bool :=
  decide (value = ((0 : Nat) : F))

/-- `Zero` as typed code. -/
def Zero.typed : Function primitives where
  parameters := [.primitive key% "field", .tuple []]
  result := .bool
  body :=
    .call is_zero.typed.body [] (.at [1] rfl) <|
    .result (.at 0 rfl)

/-- The function `Zero<n>(claim, witness)`. -/
def Zero [DecidableEq F] (_n : Nat) (claim : F) (_witness : Unit) : Bool :=
  is_zero claim

end

end QuodSchemesTests.Support.RandomMultipleRules
