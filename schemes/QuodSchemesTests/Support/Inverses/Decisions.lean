module

public import Demonstrandum.Semantics.Unsized.Decision
public import QuodSchemesTests.Support.Inverses.Functions

/-!
# What the protocols of the text `inverses` decide, as typed code and as functions

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.
-/

namespace QuodSchemesTests.Support.InversesRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized QuodLibrary.Arithmetic
    QuodSchemesTests.Support.Inverses

@[expose] public section

variable {F : Type} [Ring F] [DecidableEq F]

/-- The decision of `Divides` as typed code. -/
def Divides.judged : Judgement primitives where
  parameters := [.tuple [.primitive key% "field", .primitive key% "field"], .tuple
      [.primitive key% "field", .primitive key% "field", .tuple
      [.primitive key% "field", .primitive key% "field"]]]
  result := .tuple []
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.part (.at 1 rfl) (.at 1 rfl)) <|
    .compute (.part (.at 2 rfl) (.at 2 rfl)) <|
    .compute (.function (.at 0 rfl) [] (.at [2, 1] rfl)) <|
    .call taken.typed.body [] (.at [5, 1, 0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 0 rfl)

/-- **What `Divides` decides** at a claim and what is on its wire: the output claim, or none where
it rejects. -/
def Divides.decision (claim : F × F × Unit) (wire : F × F × (F × F × Unit) × Unit) : Option Unit :=
  if taken claim wire.2.2.1 (wire.1 + wire.2.1) then some () else none

end

end QuodSchemesTests.Support.InversesRules
