module

public import Demonstrandum.Semantics.Unsized.Decision
public import QuodSchemesTests.Support.RandomMultiple.Functions

/-!
# What the protocols of the text `random_multiple` decide, as typed code and as functions

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.
-/

namespace QuodSchemesTests.Support.RandomMultipleRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary.Arithmetic
    QuodSchemesTests.Support.RandomMultiple

@[expose] public section

variable {F : Type} [Ring F] [DecidableEq F]

/-- `Multiple.check` as typed code. -/
def Multiple.check.typed : Function primitives where
  parameters := [.primitive key% "field", .primitive key% "field"]
  result := .bool
  body :=
    .compute (.equal .primitive (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- The function `Multiple.check(claim, message)`. -/
def Multiple.check (claim : F) (message : F) : Bool :=
  decide (message = claim)

/-- The decision of `Multiple` as typed code. -/
def Multiple.judged : Judgement primitives where
  parameters := [.primitive key% "field", .tuple [.primitive key% "field", .primitive key% "field"]]
  result := .primitive key% "field"
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .call Multiple.check.typed.body [] (.at [2, 0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [3, 0] rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Multiple` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Multiple.decision (claim : F) (wire : F × F × Unit) : Option F :=
  if Multiple.check claim wire.1 then some (wire.1 * wire.2.1) else none

/-- The decision of `Multiples` as typed code. -/
def Multiples.judged : Judgement primitives where
  parameters := [.primitive key% "field", .tuple
      [.sequence (.tuple [.tuple [.primitive key% "field", .primitive key% "field"]])]]
  result := .tuple []
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [2] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.part (.at 2 rfl) (.at 0 rfl)) <|
      .ask Multiple.judged.body [] (.at [1, 0] rfl) <|
      .compute (.tuple (.at [0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .call is_zero.typed.body [] (.at [0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 0 rfl)

/-- **What `Multiples<n>` decides** at a claim and what is on its wire: the output claim, or none
where it rejects. -/
def Multiples.decision (n : Nat) (claim : F) (wire : (Nat → (F × F × Unit) × Unit) × Unit) :
    Option Unit :=
  (passAt (fun i s => (Multiple.decision s.1 (wire.1 i).1).bind fun out => some (out, ()))
      (claim, ()) n).bind fun next => if is_zero next.1 then some () else none

end

end QuodSchemesTests.Support.RandomMultipleRules
