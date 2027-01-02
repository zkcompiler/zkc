module

public import Demonstrandum.Semantics.Unsized.Code
public import QuodLibrary.Arithmetic.Unsized
public import QuodSchemesTests.Support.Forms.Datum

/-!
# The functions of the text `forms`, as typed code and as functions

`just data` writes this module from `forms.quod`, the text beside it, and nothing here is written by
hand.
-/

namespace QuodSchemesTests.Support.FormsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary.Arithmetic
    QuodSchemesTests.Support.Forms

@[expose] public section

variable {F : Type} [Ring F]

/-- `swept` as typed code. -/
def swept.typed : Function primitives where
  parameters := [.tuple [.sequence .bool, .bool]]
  result := .bool
  body :=
    .loop (.parameter 0) (.at 0 rfl) .none
      (.compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
      .compute (.get (.literal 0) (.parameter 0) (.at 0 rfl)) <|
      .compute (.truth (.at 2 rfl) (.at [0] rfl)) <|
      .compute (.tuple (.at [3, 0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.get (.literal 0) (.parameter 0) (.at 0 rfl)) <|
    .compute (.truth (.at 0 rfl) (.at [3, 0] rfl)) <|
    .result (.at 0 rfl)

/-- The function `swept<n>(start)`. -/
def swept (n : Nat) (start : (Nat → Bool) × Bool × Unit) : Bool :=
  let x := stateAt (fun _ (s : (Nat → Bool) × Bool × Unit) => (s.1, !s.1 0, ())) start n
  x.2.1 || x.1 0

/-- `newest` as typed code. -/
def newest.typed : Function primitives where
  parameters := [.sequence .bytes, .bytes]
  result := .bytes
  body :=
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [2, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `newest<n>(names, first)`. -/
def newest (n : Nat) (names : Nat → ByteArray) (first : ByteArray) : ByteArray :=
  stateAt (fun i _ => names i) first n

/-- `check` as typed code. -/
def check.typed : Function primitives where
  parameters := [.primitive key% "field", .primitive key% "field"]
  result := .bool
  body :=
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .compute (.equal .primitive (.at 3 rfl) (.at 0 rfl)) <|
    .compute (.truth (.at 2 rfl) (.at [0] rfl)) <|
    .compute (.truth (.at 0 rfl) (.at [4, 0] rfl)) <|
    .result (.at 0 rfl)

/-- The function `check(x, y)`. -/
def check [DecidableEq F] (x : F) (y : F) : Bool :=
  decide (x = y) || !decide (y = ((0 : Nat) : F))

/-- `plain` as typed code. -/
def plain.typed : Function primitives where
  parameters := [.primitive key% "field"]
  result := .primitive key% "field"
  body :=
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .compute (.function (.at 0 rfl) [] (.at [2, 0] rfl)) <|
    .result (.at 0 rfl)

/-- The function `plain(x)`. -/
def plain (x : F) : F :=
  x + ((1 : Nat) : F)

/-- `not_` as typed code. -/
def not_.typed : Function primitives where
  parameters := [.bool]
  result := .bool
  body :=
    .compute (.truth (.at 2 rfl) (.at [0] rfl)) <|
    .result (.at 0 rfl)

/-- The function `not_(x)`. -/
def not_ (x : Bool) : Bool :=
  !x

end

end QuodSchemesTests.Support.FormsRules
