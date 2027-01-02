module

public import Demonstrandum.Semantics.Unsized.Decision
public import QuodSchemesTests.Support.Forms.Functions

/-!
# What the protocols of the text `forms` decide, as typed code and as functions

`just data` writes this module from `forms.quod`, the text beside it, and nothing here is written by
hand.
-/

namespace QuodSchemesTests.Support.FormsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary.Arithmetic
    QuodSchemesTests.Support.Forms

@[expose] public section

variable {F : Type} [Ring F] [DecidableEq F]

/-- `Answers.check1` as typed code. -/
def Answers.check1.typed : Function primitives where
  parameters := []
  result := .bool
  body :=
    .compute (.boolean false) <|
    .compute (.truth (.at 2 rfl) (.at [0] rfl)) <|
    .result (.at 0 rfl)

/-- The function `Answers.check1<message'>()`. -/
def Answers.check1 (_message' : Nat) : Bool :=
  !false

/-- `Answers.check2` as typed code. -/
def Answers.check2.typed : Function primitives where
  parameters := [.primitive key% "field", .primitive key% "field", .primitive key% "field"]
  result := .bool
  body :=
    .compute (.function (.at 0 rfl) [] (.at [2, 1] rfl)) <|
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .compute (.truth (.at 2 rfl) (.at [0] rfl)) <|
    .result (.at 0 rfl)

/-- The function `Answers.check2<message'>(message, coin, message2)`. -/
def Answers.check2 (_message' : Nat) (message : F) (coin : F) (message2 : F) : Bool :=
  !decide (message2 = message + coin)

/-- The decision of `Answers` as typed code. -/
def Answers.judged : Judgement primitives where
  parameters := [.sequence (.primitive key% "field"), .tuple
      [.primitive key% "field", .primitive key% "field", .primitive key% "field", .sequence
      (.primitive key% "field")]]
  result := .primitive key% "field"
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .call Answers.check1.typed.body [.parameter 0] (.at [] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 4 rfl) (.at 2 rfl)) <|
    .compute (.part (.at 5 rfl) (.at 3 rfl)) <|
    .call check.typed.body [] (.at [1, 5] rfl) <|
    .demand (.at 0 rfl) <|
    .call Answers.check2.typed.body [.parameter 0] (.at [7, 4, 3] rfl) <|
    .demand (.at 0 rfl) <|
    .call FormsRules.plain.typed.body [] (.at [6] rfl) <|
    .compute (.equal .primitive (.at 6 rfl) (.at 0 rfl)) <|
    .call not_.typed.body [] (.at [0] rfl) <|
    .demand (.at 0 rfl) <|
    .call FormsRules.plain.typed.body [] (.at [13] rfl) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Answers<message'>` decides** at a claim and what is on its wire: the output claim, or
none where it rejects. -/
def Answers.decision (message' : Nat) (_claim : Nat → F) (wire : F × F × F × (Nat → F) × Unit) :
    Option F :=
  if Answers.check1 message' then if check wire.2.2.1 wire.1 then if Answers.check2 message' wire.1
      wire.2.1 wire.2.2.1 then if not_ (decide (wire.2.2.1 = FormsRules.plain wire.2.1)) then some
      (FormsRules.plain wire.1) else none else none else none else none

/-- The decision of `Powers` as typed code. -/
def Powers.judged : Judgement primitives where
  parameters := [.primitive key% "field", .tuple
      [.primitive key% "field", .primitive key% "field", .sequence (.tuple [])]]
  result := .primitive key% "field"
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .compute (.natural 1) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .compute (.part (.at 4 rfl) (.at 2 rfl)) <|
    .compute (.tuple (.at [1] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.function (.at 2 rfl) [] (.at [0, 8] rfl)) <|
      .compute (.tuple (.at [0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [0, 7] rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Powers<n>` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Powers.decision (n : Nat) (_claim : F) (wire : F × F × (Nat → Unit) × Unit) : Option F :=
  (passAt (fun _ s => some (s.1 * wire.1, ())) (((1 : Nat) : F), ()) n).bind fun out => some
      (out.1 * wire.2.1)

/-- `Names.check` as typed code. -/
def Names.check.typed : Function primitives where
  parameters := [.tuple [.tuple [.sequence .bool, .bool], .sequence .bytes], .bool]
  result := .bool
  body :=
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .call swept.typed.body [.parameter 0] (.at [0] rfl) <|
    .compute (.truth (.at 0 rfl) (.at [0, 2] rfl)) <|
    .result (.at 0 rfl)

/-- The function `Names.check<n>(message, coin)`. -/
def Names.check (n : Nat) (message : ((Nat → Bool) × Bool × Unit) × (Nat → ByteArray) × Unit)
    (coin : Bool) : Bool :=
  swept n message.1 || coin

/-- The decision of `Names` as typed code. -/
def Names.judged : Judgement primitives where
  parameters := [.tuple [.tuple [.sequence .bool, .bool], .sequence .bytes, .bytes], .tuple
      [.tuple [.tuple [.sequence .bool, .bool], .sequence .bytes], .bool]]
  result := .tuple [.bytes, .sequence .bytes]
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .call Names.check.typed.body [.parameter 0] (.at [1, 0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 6 rfl) (.at 2 rfl)) <|
    .call newest.typed.body [.parameter 0] (.at [1, 0] rfl) <|
    .compute (.part (.at 8 rfl) (.at 1 rfl)) <|
    .compute (.tuple (.at [1, 0] rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Names<n>` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Names.decision (n : Nat) (claim : ((Nat → Bool) × Bool × Unit) × (Nat → ByteArray) × ByteArray ×
    Unit) (wire : (((Nat → Bool) × Bool × Unit) × (Nat → ByteArray) × Unit) × Bool × Unit) :
    Option (ByteArray × (Nat → ByteArray) × Unit) :=
  if Names.check n wire.1 wire.2.1 then some (newest n wire.1.2.1 claim.2.2.1, claim.2.1, ()) else
      none

end

end QuodSchemesTests.Support.FormsRules
