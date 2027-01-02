module

public import Demonstrandum.Semantics.Unsized.Decision
public import QuodSchemesTests.Support.TwoRows.Functions

/-!
# What the protocols of the text `two_rows` decide, as typed code and as functions

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.
-/

namespace QuodSchemesTests.Support.TwoRowsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary.PrimeGroup
    QuodSchemesTests.Support.TwoRows

@[expose] public section

variable {F G : Type} [Ring F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G]

/-- `Folded.check` as typed code. -/
def Folded.check.typed : Function primitives where
  parameters := [.tuple [.primitive key% "group", .tuple
      [.primitive key% "group", .sequence (.primitive key% "group")], .tuple
      [.primitive key% "group", .sequence (.primitive key% "group")]], .tuple
      [.primitive key% "group", .primitive key% "group", .primitive key% "field"]]
  result := .bool
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [1, 0] rfl)) <|
    .compute (.part (.at 4 rfl) (.at 0 rfl)) <|
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `Folded.check<n>(claim, message)`. -/
def Folded.check (_n : Nat) (claim : G × (G × (Nat → G) × Unit) × (G × (Nat → G) × Unit) × Unit)
    (message : G × G × F × Unit) : Bool :=
  decide (message.1 + message.2.1 = claim.1)

/-- The decision of `Folded` as typed code. -/
def Folded.judged : Judgement primitives where
  parameters := [.tuple [.primitive key% "group", .tuple
      [.primitive key% "group", .sequence (.primitive key% "group")], .tuple
      [.primitive key% "group", .sequence (.primitive key% "group")]], .tuple
      [.tuple [.primitive key% "group", .primitive key% "group", .primitive key% "field"],
      .primitive key% "field"]]
  result := .tuple [.primitive key% "group", .primitive key% "field"]
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .call Folded.check.typed.body [.parameter 0] (.at [2, 0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 3 rfl) (.at 2 rfl)) <|
    .compute (.function (.at 0 rfl) [] (.at [0, 1] rfl)) <|
    .compute (.part (.at 5 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 6 rfl) (.at 1 rfl)) <|
    .compute (.function (.at 3 rfl) [] (.at [2, 0] rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [2, 0] rfl)) <|
    .compute (.tuple (.at [0, 4] rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Folded<n>` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Folded.decision (n : Nat) (claim : G × (G × (Nat → G) × Unit) × (G × (Nat → G) × Unit) × Unit)
    (wire : (G × G × F × Unit) × F × Unit) : Option (G × F × Unit) :=
  if Folded.check n claim wire.1 then some
      (wire.1.1 + (wire.1.2.2.1 + wire.2.1) • wire.1.2.1, wire.1.2.2.1 + wire.2.1, ()) else none

/-- `Sums.check` as typed code. -/
def Sums.check.typed : Function primitives where
  parameters := [.tuple [.primitive key% "group", .tuple
      [.primitive key% "group", .sequence (.primitive key% "group")], .tuple
      [.primitive key% "group", .sequence (.primitive key% "group")]], .tuple
      [.primitive key% "group", .primitive key% "field"]]
  result := .bool
  body :=
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 2 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 1 rfl)) <|
    .call folded.typed.body [.parameter 0] (.at [2, 1, 0] rfl) <|
    .call added.typed.body [.parameter 0] (.at [0] rfl) <|
    .compute (.part (.at 5 rfl) (.at 0 rfl)) <|
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `Sums.check<n>(claim, output)`. -/
def Sums.check (n : Nat) (claim : G × (G × (Nat → G) × Unit) × (G × (Nat → G) × Unit) × Unit)
    (output : G × F × Unit) : Bool :=
  decide (added n (folded n claim.2.1 claim.2.2.1 output.2.1) = output.1)

/-- The decision of `Sums` as typed code. -/
def Sums.judged : Judgement primitives where
  parameters := [.tuple [.primitive key% "group", .tuple
      [.primitive key% "group", .sequence (.primitive key% "group")], .tuple
      [.primitive key% "group", .sequence (.primitive key% "group")]], .tuple
      [.tuple [.tuple [.primitive key% "group", .primitive key% "group", .primitive key% "field"],
      .primitive key% "field"]]]
  result := .tuple []
  body :=
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 3 rfl) (.at 2 rfl)) <|
    .compute (.tuple (.at [2, 1, 0] rfl)) <|
    .compute (.part (.at 4 rfl) (.at 0 rfl)) <|
    .ask Folded.judged.body [.parameter 0] (.at [1, 0] rfl) <|
    .call Sums.check.typed.body [.parameter 0] (.at [7, 0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 0 rfl)

/-- **What `Sums<n>` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Sums.decision (n : Nat) (claim : G × (G × (Nat → G) × Unit) × (G × (Nat → G) × Unit) × Unit)
    (wire : ((G × G × F × Unit) × F × Unit) × Unit) : Option Unit :=
  (Folded.decision n (claim.1, claim.2.1, claim.2.2.1, ()) wire.1).bind fun out => if Sums.check n
      claim out then some () else none

/-- The decision of `Scalars` as typed code. -/
def Scalars.judged : Judgement primitives where
  parameters := [.tuple [], .tuple [.primitive key% "field", .primitive key% "field"]]
  result := .tuple []
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 0 rfl)

/-- **What `Scalars` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Scalars.decision (_claim : Unit) (_wire : F × F × Unit) : Option Unit :=
  some ()

/-- The decision of `Moved` as typed code. -/
def Moved.judged : Judgement primitives where
  parameters := [.primitive key% "group", .tuple [.primitive key% "group", .primitive key% "field"]]
  result := .primitive key% "group"
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .compute (.function (.at 3 rfl) [] (.at [0, 3] rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [2, 0] rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Moved` decides** at a claim and what is on its wire: the output claim, or none where it
rejects. -/
def Moved.decision (claim : G) (wire : G × F × Unit) : Option G :=
  some (wire.1 + wire.2.1 • claim)

/-- The decision of `Repeated` as typed code. -/
def Repeated.judged : Judgement primitives where
  parameters := [.primitive key% "group", .tuple
      [.sequence (.tuple [.tuple [.primitive key% "field", .primitive key% "field"], .tuple
      [.primitive key% "group", .primitive key% "field"]])]]
  result := .primitive key% "group"
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [2] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.part (.at 3 rfl) (.at 0 rfl)) <|
      .ask Scalars.judged.body [] (.at [1, 0] rfl) <|
      .compute (.part (.at 5 rfl) (.at 1 rfl)) <|
      .ask Moved.judged.body [] (.at [4, 0] rfl) <|
      .compute (.tuple (.at [0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Repeated<n>` decides** at a claim and what is on its wire: the output claim, or none
where it rejects. -/
def Repeated.decision (n : Nat) (claim : G)
    (wire : (Nat → (F × F × Unit) × (G × F × Unit) × Unit) × Unit) : Option G :=
  (passAt (fun i s => (Scalars.decision () (wire.1 i).1).bind fun _ =>
      (Moved.decision s.1 (wire.1 i).2.1).bind fun next => some (next, ())) (claim, ()) n).bind
      fun last => some last.1

end

end QuodSchemesTests.Support.TwoRowsRules
