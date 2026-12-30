module

public import Demonstrandum.Semantics.Unsized.Decision
public import QuodSchemes.SumCheck.Functions

/-!
# What the protocols of the text `sum_check` decide, as typed code and as functions

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.
-/

namespace QuodSchemes.SumCheckRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary.Arithmetic QuodSchemes.SumCheck

@[expose] public section

variable {F : Type} [Ring F] [DecidableEq F]

/-- `Round.check` as typed code. -/
def Round.check.typed : Function primitives where
  parameters := [.tuple [.sequence (.primitive key% "field"), .primitive key% "field"], .sequence
      (.primitive key% "field")]
  result := .bool
  body :=
    .call ends.typed.body [.parameter 0] (.at [0] rfl) <|
    .compute (.part (.at 2 rfl) (.at 1 rfl)) <|
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `Round.check<d, i, m>(claim, message)`. -/
def Round.check (d _i _m : Nat) (claim : (Nat → F) × F × Unit) (message : Nat → F) : Bool :=
  decide (ends d message = claim.2.1)

/-- The decision of `Round` as typed code. -/
def Round.judged : Judgement primitives where
  parameters := [.tuple [.sequence (.primitive key% "field"), .primitive key% "field"], .tuple
      [.sequence (.primitive key% "field"), .primitive key% "field"]]
  result := .tuple [.sequence (.primitive key% "field"), .primitive key% "field"]
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .call Round.check.typed.body [.parameter 0, .parameter 1, .parameter 2] (.at [2, 0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 5 rfl) (.at 0 rfl)) <|
    .compute (.list (.at 1 rfl) []) <|
    .compute (.append (.parameter 1) (.literal 1) (.at 1 rfl) (.at 0 rfl)) <|
    .call value.typed.body [.parameter 0] (.at [6, 3] rfl) <|
    .compute (.tuple (.at [1, 0] rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Round<d, i, m>` decides** at a claim and what is on its wire: the output claim, or none
where it rejects. -/
def Round.decision (d i m : Nat) (claim : (Nat → F) × F × Unit) (wire : (Nat → F) × F × Unit) :
    Option ((Nat → F) × F × Unit) :=
  if Round.check d i m claim wire.1 then some
      (fun j => if j < i then claim.1 j else wire.2.1, value d wire.1 wire.2.1, ()) else none

/-- The decision of `SumCheck` as typed code. -/
def SumCheck.judged : Judgement primitives where
  parameters := [.primitive key% "field", .tuple
      [.sequence (.tuple [.tuple [.sequence (.primitive key% "field"), .primitive key% "field"]])]]
  result := .tuple [.sequence (.primitive key% "field"), .primitive key% "field"]
  body :=
    .call repeated.typed.body [.literal 0] (.at [1] rfl) <|
    .compute (.tuple (.at [0, 2] rfl)) <|
    .compute (.part (.at 2 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [1] rfl)) <|
    .loop (.parameter 1) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.part (.at 2 rfl) (.at 0 rfl)) <|
      .ask Round.judged.body [.parameter 0, .index 0, .two (.index 1)] (.at [1, 0] rfl) <|
      .compute (.tuple (.at [0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `SumCheck<d, n>` decides** at a claim and what is on its wire: the output claim, or none
where it rejects. -/
def SumCheck.decision (d n : Nat) (claim : F) (wire : (Nat → ((Nat → F) × F × Unit) × Unit) × Unit)
    : Option ((Nat → F) × F × Unit) :=
  (passAt (fun i s => (Round.decision d i (2 ^ (n - i - 1)) s.1 (wire.1 i).1).bind fun out => some
      (out, ())) ((repeated 0 claim, claim, ()), ()) n).bind fun next => some next.1

/-- `Sum.check` as typed code. -/
def Sum.check.typed : Function primitives where
  parameters := [.tuple [.sequence (.sequence (.primitive key% "field")), .primitive key% "field"],
      .tuple [.sequence (.primitive key% "field"), .primitive key% "field"]]
  result := .bool
  body :=
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .call product.typed.body [.parameter 0, .parameter 1] (.at [1, 0] rfl) <|
    .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `Sum.check<d, n>(claim, output)`. -/
def Sum.check (d n : Nat) (claim : (Nat → Nat → F) × F × Unit) (output : (Nat → F) × F × Unit) :
    Bool :=
  decide (product d n claim.1 output.1 = output.2.1)

/-- The decision of `Sum` as typed code. -/
def Sum.judged : Judgement primitives where
  parameters := [.tuple [.sequence (.sequence (.primitive key% "field")), .primitive key% "field"],
      .tuple [.tuple [.sequence (.tuple
      [.tuple [.sequence (.primitive key% "field"), .primitive key% "field"]])]]]
  result := .tuple []
  body :=
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .ask SumCheck.judged.body [.parameter 0, .parameter 1] (.at [1, 0] rfl) <|
    .call Sum.check.typed.body [.parameter 0, .parameter 1] (.at [4, 0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 0 rfl)

/-- **What `Sum<d, n>` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Sum.decision (d n : Nat) (claim : (Nat → Nat → F) × F × Unit)
    (wire : ((Nat → ((Nat → F) × F × Unit) × Unit) × Unit) × Unit) : Option Unit :=
  (SumCheck.decision d n claim.2.1 wire.1).bind fun out => if Sum.check d n claim out then some ()
      else none

/-- The decision of `Join` as typed code. -/
def Join.judged : Judgement primitives where
  parameters := [.tuple [.sequence (.primitive key% "field"), .tuple
      [.sequence (.primitive key% "field"), .primitive key% "field"]], .tuple
      [.primitive key% "field", .primitive key% "field", .primitive key% "field"]]
  result := .tuple [.sequence (.primitive key% "field"), .primitive key% "field"]
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 3 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 4 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 6 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .call layered.typed.body [.parameter 0] (.at [4, 2, 6, 5, 0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.part (.at 9 rfl) (.at 2 rfl)) <|
    .compute (.part (.at 11 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.list (.at 2 rfl) []) <|
    .compute (.append (.parameter 0) (.literal 1) (.at 1 rfl) (.at 0 rfl)) <|
    .compute (.function (.at 1 rfl) [] (.at [12, 13] rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [5, 0] rfl)) <|
    .compute (.function (.at 0 rfl) [] (.at [15, 0] rfl)) <|
    .compute (.tuple (.at [3, 0] rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Join<i>` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Join.decision (i : Nat) (claim : (Nat → F) × ((Nat → F) × F × Unit) × Unit)
    (wire : F × F × F × Unit) : Option ((Nat → F) × F × Unit) :=
  if layered i claim.1 claim.2.1.1 wire.1 wire.2.1 claim.2.1.2.1 then some
      (fun j => if j < i then claim.2.1.1 j else wire.2.2.1, wire.1 + wire.2.2.1 *
      (wire.2.1 - wire.1), ()) else none

/-- The decision of `Layer` as typed code. -/
def Layer.judged : Judgement primitives where
  parameters := [.tuple [.sequence (.primitive key% "field"), .primitive key% "field"], .tuple
      [.tuple [.sequence (.tuple [.tuple
      [.sequence (.primitive key% "field"), .primitive key% "field"]])], .tuple
      [.primitive key% "field", .primitive key% "field", .primitive key% "field"]]]
  result := .tuple [.sequence (.primitive key% "field"), .primitive key% "field"]
  body :=
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .ask SumCheck.judged.body [.literal 3, .parameter 0] (.at [1, 0] rfl) <|
    .compute (.part (.at 4 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [0, 1] rfl)) <|
    .compute (.part (.at 5 rfl) (.at 1 rfl)) <|
    .ask Join.judged.body [.parameter 0] (.at [1, 0] rfl) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Layer<i>` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Layer.decision (i : Nat) (claim : (Nat → F) × F × Unit)
    (wire : ((Nat → ((Nat → F) × F × Unit) × Unit) × Unit) × (F × F × F × Unit) × Unit) :
    Option ((Nat → F) × F × Unit) :=
  (SumCheck.decision 3 i claim.2.1 wire.1).bind fun out =>
      (Join.decision i (claim.1, out, ()) wire.2.1).bind fun next => some next

/-- `Product.check` as typed code. -/
def Product.check.typed : Function primitives where
  parameters := [.tuple [.sequence (.primitive key% "field"), .primitive key% "field"], .tuple
      [.sequence (.primitive key% "field"), .primitive key% "field"]]
  result := .bool
  body :=
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .call evaluate.typed.body [.parameter 0] (.at [1, 0] rfl) <|
    .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `Product.check<n>(claim, last)`. -/
def Product.check (n : Nat) (claim : (Nat → F) × F × Unit) (last : (Nat → F) × F × Unit) : Bool :=
  decide (evaluate n claim.1 last.1 = last.2.1)

/-- The decision of `Product` as typed code. -/
def Product.judged : Judgement primitives where
  parameters := [.tuple [.sequence (.primitive key% "field"), .primitive key% "field"], .tuple
      [.sequence (.tuple [.tuple [.tuple
      [.sequence (.tuple [.tuple [.sequence (.primitive key% "field"), .primitive key% "field"]])],
      .tuple [.primitive key% "field", .primitive key% "field", .primitive key% "field"]]])]]
  result := .tuple []
  body :=
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .call repeated.typed.body [.literal 0] (.at [0] rfl) <|
    .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
    .compute (.tuple (.at [1, 0] rfl)) <|
    .compute (.part (.at 4 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [1] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.part (.at 2 rfl) (.at 0 rfl)) <|
      .ask Layer.judged.body [.index 0] (.at [1, 0] rfl) <|
      .compute (.tuple (.at [0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .call Product.check.typed.body [.parameter 0] (.at [10, 0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 0 rfl)

/-- **What `Product<n>` decides** at a claim and what is on its wire: the output claim, or none
where it rejects. -/
def Product.decision (n : Nat) (claim : (Nat → F) × F × Unit)
    (wire : (Nat → (((Nat → ((Nat → F) × F × Unit) × Unit) × Unit) × (F × F × F × Unit) × Unit) ×
    Unit) × Unit) : Option Unit :=
  (passAt (fun i s => (Layer.decision i s.1 (wire.1 i).1).bind fun out => some (out, ()))
      ((repeated 0 claim.2.1, claim.2.1, ()), ()) n).bind fun next => if Product.check n claim
      next.1 then some () else none

/-- `Below.check` as typed code. -/
def Below.check.typed : Function primitives where
  parameters := [.tuple [.sequence
      (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]), .sequence (.primitive key% "field"), .tuple
      [.sequence (.primitive key% "field"), .primitive key% "field"]], .sequence
      (.primitive key% "field")]
  result := .bool
  body :=
    .compute (.part (.at 1 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 3 rfl) (.at 2 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .call closed.typed.body [.parameter 0] (.at [3, 2, 0, 4] rfl) <|
    .compute (.part (.at 6 rfl) (.at 2 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .compute (.equal .primitive (.at 2 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `Below.check<w>(claim, message)`. -/
def Below.check (w : Nat) (claim : (Nat → F × (Nat → F) × (Nat → F) × Unit) × (Nat → F) ×
    ((Nat → F) × F × Unit) × Unit) (message : Nat → F) : Bool :=
  decide (closed w claim.1 claim.2.1 claim.2.2.1.1 message = claim.2.2.1.2.1)

/-- The decision of `Below` as typed code. -/
def Below.judged : Judgement primitives where
  parameters := [.tuple [.sequence
      (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]), .sequence (.primitive key% "field"), .tuple
      [.sequence (.primitive key% "field"), .primitive key% "field"]], .tuple
      [.sequence (.primitive key% "field"), .primitive key% "field"]]
  result := .tuple [.sequence (.primitive key% "field"), .primitive key% "field"]
  body :=
    .compute (.part (.at 1 rfl) (.at 2 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .call inputs_at.typed.body [.parameter 0] (.at [0] rfl) <|
    .compute (.part (.at 3 rfl) (.at 0 rfl)) <|
    .call Below.check.typed.body [.parameter 0] (.at [5, 0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.part (.at 6 rfl) (.at 1 rfl)) <|
    .compute (.get (.literal 0) (.literal 1) (.at 4 rfl)) <|
    .call weights.typed.body [.parameter 0] (.at [0] rfl) <|
    .compute (.get (.literal 1) (.literal 0) (.at 6 rfl)) <|
    .call weights.typed.body [.parameter 0] (.at [0] rfl) <|
    .call scaled.typed.body [.two (.parameter 0)] (.at [0, 4] rfl) <|
    .call plus.typed.body [.two (.parameter 0)] (.at [3, 0] rfl) <|
    .compute (.get (.literal 0) (.literal 1) (.at 9 rfl)) <|
    .compute (.get (.literal 1) (.literal 0) (.at 10 rfl)) <|
    .compute (.function (.at 2 rfl) [] (.at [8, 0] rfl)) <|
    .compute (.function (.at 0 rfl) [] (.at [2, 0] rfl)) <|
    .compute (.tuple (.at [4, 0] rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Below<w>` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Below.decision (w : Nat) (claim : (Nat → F × (Nat → F) × (Nat → F) × Unit) × (Nat → F) ×
    ((Nat → F) × F × Unit) × Unit) (wire : (Nat → F) × F × Unit) : Option ((Nat → F) × F × Unit) :=
  if Below.check w claim wire.1 then some
      (plus (2 ^ w) (weights w (inputs_at w claim.2.2.1.1 0))
      (scaled (2 ^ w) (weights w (inputs_at w claim.2.2.1.1 1)) wire.2.1), wire.1 0 + wire.2.1 *
      wire.1 1, ()) else none

/-- The decision of `Gates` as typed code. -/
def Gates.judged : Judgement primitives where
  parameters := [.tuple [.sequence
      (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]), .tuple
      [.sequence (.primitive key% "field"), .primitive key% "field"]], .tuple
      [.tuple [.sequence (.tuple [.tuple
      [.sequence (.primitive key% "field"), .primitive key% "field"]])], .tuple
      [.sequence (.primitive key% "field"), .primitive key% "field"]]]
  result := .tuple [.sequence (.primitive key% "field"), .primitive key% "field"]
  body :=
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 0 rfl)) <|
    .ask SumCheck.judged.body [.literal 3, .add (.mul (.literal 2) (.parameter 0)) (.literal 1)]
        (.at [1, 0] rfl) <|
    .compute (.part (.at 5 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 6 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [2, 0, 3] rfl)) <|
    .compute (.part (.at 8 rfl) (.at 1 rfl)) <|
    .ask Below.judged.body [.parameter 0] (.at [1, 0] rfl) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Gates<w>` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Gates.decision (w : Nat) (claim : (Nat → F × (Nat → F) × (Nat → F) × Unit) ×
    ((Nat → F) × F × Unit) × Unit) (wire : ((Nat → ((Nat → F) × F × Unit) × Unit) × Unit) ×
    ((Nat → F) × F × Unit) × Unit) : Option ((Nat → F) × F × Unit) :=
  (SumCheck.decision 3 (2 * w + 1) claim.2.1.2.1 wire.1).bind fun out =>
      (Below.decision w (claim.1, claim.2.1.1, out, ()) wire.2.1).bind fun next => some next

/-- `OutputAt.check` as typed code. -/
def OutputAt.check.typed : Function primitives where
  parameters := [.tuple [.sequence
      (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")])), .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field"), .primitive key% "field"], .tuple
      [.sequence (.primitive key% "field"), .primitive key% "field"]]
  result := .bool
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 1 rfl)) <|
    .call weighed.typed.body [.two (.parameter 0)] (.at [1, 0] rfl) <|
    .compute (.part (.at 3 rfl) (.at 1 rfl)) <|
    .compute (.equal .primitive (.at 1 rfl) (.at 0 rfl)) <|
    .result (.at 0 rfl)

/-- The function `OutputAt.check<w, n>(claim, last)`. -/
def OutputAt.check (w _n : Nat)
    (claim : (Nat → Nat → F × (Nat → F) × (Nat → F) × Unit) × (Nat → F) × (Nat → F) × F × Unit)
    (last : (Nat → F) × F × Unit) : Bool :=
  decide (weighed (2 ^ w) last.1 claim.2.1 = last.2.1)

/-- The decision of `OutputAt` as typed code. -/
def OutputAt.judged : Judgement primitives where
  parameters := [.tuple [.sequence
      (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")])), .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field"), .primitive key% "field"], .tuple
      [.sequence (.tuple [.tuple [.tuple
      [.sequence (.tuple [.tuple [.sequence (.primitive key% "field"), .primitive key% "field"]])],
      .tuple [.sequence (.primitive key% "field"), .primitive key% "field"]]])]]
  result := .tuple []
  body :=
    .compute (.part (.at 1 rfl) (.at 2 rfl)) <|
    .call weights.typed.body [.parameter 0] (.at [0] rfl) <|
    .compute (.part (.at 3 rfl) (.at 3 rfl)) <|
    .compute (.tuple (.at [1, 0] rfl)) <|
    .compute (.part (.at 5 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 5 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [2, 1] rfl)) <|
    .loop (.parameter 1) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
      .compute (.get (.index 1) (.index 0) (.at 0 rfl)) <|
      .compute (.tuple (.at [0, 2] rfl)) <|
      .compute (.part (.at 5 rfl) (.at 0 rfl)) <|
      .ask Gates.judged.body [.parameter 0] (.at [1, 0] rfl) <|
      .call carried.typed.body [.parameter 0, .index 0, .add (.index 1) (.literal 1)] (.at [4] rfl)
          <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .call OutputAt.check.typed.body [.parameter 0, .parameter 1] (.at [12, 1] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 0 rfl)

/-- **What `OutputAt<w, n>` decides** at a claim and what is on its wire: the output claim, or none
where it rejects. -/
def OutputAt.decision (w n : Nat)
    (claim : (Nat → Nat → F × (Nat → F) × (Nat → F) × Unit) × (Nat → F) × (Nat → F) × F × Unit)
    (wire : (Nat → (((Nat → ((Nat → F) × F × Unit) × Unit) × Unit) × ((Nat → F) × F × Unit) × Unit)
    × Unit) × Unit) : Option Unit :=
  (passAt (fun i (s : ((Nat → F) × F × Unit) × (Nat → Nat → F × (Nat → F) × (Nat → F) × Unit) ×
      Unit) => (Gates.decision w (s.2.1 (n - i - 1), s.1, ()) (wire.1 i).1).bind fun out => some
      (out, carried w i (n - i - 1 + 1) s.2.1, ()))
      ((weights w claim.2.2.1, claim.2.2.2.1, ()), claim.1, ()) n).bind fun next => if
      OutputAt.check w n claim next.1 then some () else none

/-- The decision of `Pick` as typed code. -/
def Pick.judged : Judgement primitives where
  parameters := [.sequence (.primitive key% "field"), .tuple [.primitive key% "field"]]
  result := .sequence (.primitive key% "field")
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.list (.at 0 rfl) []) <|
    .compute (.append (.parameter 0) (.literal 1) (.at 3 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 1 rfl)

/-- **What `Pick<i>` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Pick.decision (i : Nat) (claim : Nat → F) (wire : F × Unit) : Option (Nat → F) :=
  some (fun j => if j < i then claim j else wire.1)

/-- The decision of `Output` as typed code. -/
def Output.judged : Judgement primitives where
  parameters := [.tuple [.sequence
      (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")])), .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")], .tuple
      [.sequence (.tuple [.tuple [.primitive key% "field"]]), .tuple
      [.sequence (.tuple [.tuple [.tuple
      [.sequence (.tuple [.tuple [.sequence (.primitive key% "field"), .primitive key% "field"]])],
      .tuple [.sequence (.primitive key% "field"), .primitive key% "field"]]])]]]
  result := .tuple []
  body :=
    .compute (.natural 0) <|
    .compute (.function (.at 3 rfl) [] (.at [0] rfl)) <|
    .call repeated.typed.body [.literal 0] (.at [0] rfl) <|
    .compute (.part (.at 3 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [1] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.part (.at 0 rfl) (.at 0 rfl)) <|
      .compute (.part (.at 2 rfl) (.at 0 rfl)) <|
      .ask Pick.judged.body [.index 0] (.at [1, 0] rfl) <|
      .compute (.tuple (.at [0] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 9 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 10 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 11 rfl) (.at 2 rfl)) <|
    .call evaluate.typed.body [.parameter 0] (.at [0, 3] rfl) <|
    .compute (.tuple (.at [3, 2, 4, 0] rfl)) <|
    .compute (.part (.at 13 rfl) (.at 1 rfl)) <|
    .ask OutputAt.judged.body [.parameter 0, .parameter 1] (.at [1, 0] rfl) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 0 rfl)

/-- **What `Output<w, n>` decides** at a claim and what is on its wire: the output claim, or none
where it rejects. -/
def Output.decision (w n : Nat)
    (claim : (Nat → Nat → F × (Nat → F) × (Nat → F) × Unit) × (Nat → F) × (Nat → F) × Unit)
    (wire : (Nat → (F × Unit) × Unit) ×
    ((Nat → (((Nat → ((Nat → F) × F × Unit) × Unit) × Unit) × ((Nat → F) × F × Unit) × Unit) × Unit)
    × Unit) × Unit) : Option Unit :=
  (passAt (fun i s => (Pick.decision i s.1 (wire.1 i).1).bind fun out => some (out, ()))
      (repeated 0 ((0 : Nat) : F), ()) w).bind fun next =>
      (OutputAt.decision w n (claim.1, claim.2.1, next.1, evaluate w claim.2.2.1 next.1, ())
      wire.2.1).bind fun _ => some ()

end

end QuodSchemes.SumCheckRules
