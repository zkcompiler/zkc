module

import Demonstrandum.Semantics.Checked.Class

/-! A class of types is decided on a written type and holds of its ground type at every
natural. So it holds where no computation goes through the type: at a length that is a
natural of the instance, over a family parameter, and at a length of a million items, where
the fact at the ground type is one of every position. -/

namespace DemonstrandumTests.Semantics.Checked.Class

open Demonstrandum Quod.Datum

/-- Items of a family, as many as a natural says. -/
def table : Ty := .sequence (.parameter 0 []) (.parameter 0)

/-- One family, of a class. -/
def oneOf (bound : TypeClass) : Nat → Option TypeClass
  | 0 => some bound
  | _ => none

/-- What a law of a class asks of the one family: it is of its class at every argument. -/
theorem known (coin : Key → Bool) (bound : TypeClass) (item : List Nat → GroundTy)
    (given : ∀ arguments, ofClass coin bound (item arguments) = true) :
    ∀ position found, oneOf bound position = some found → ∀ arguments : List Nat,
      ofClass coin found
        (([item] : List (List Nat → GroundTy)).getD position (fun _ => .tuple []) arguments) =
        true := fun position found known arguments => by
  match position, known with
  | 0, known =>
    cases Option.some.inj known
    exact given arguments

-- Written over a family of data, the table is of data at every length and at every family
-- of data: it has a value and holds no handle. The decision is on the written type, and
-- holds where the length is a variable.
example (length : Nat) (item : List Nat → GroundTy)
    (data : ∀ arguments, ofClass (fun _ => false) .data (item arguments) = true) :
    ofClass (fun _ => false) .data (table.eval [length] [item] []) = true :=
  ofClass_eval (fun _ => false) (oneOf .data) .data table [length] [item] [] (by decide)
    (known _ .data item data)

-- A family of coin types is of data too, and the table over it is a coin type.
example (length : Nat) (item : List Nat → GroundTy)
    (coin : ∀ arguments, ofClass (fun _ => false) .coin (item arguments) = true) :
    ofClass (fun _ => false) .data (table.eval [length] [item] []) = true ∧
      ofClass (fun _ => false) .coin (table.eval [length] [item] []) = true :=
  ⟨ofClass_eval (fun _ => false) (oneOf .coin) .data table [length] [item] [] (by decide)
      (known _ .coin item coin),
    ofClass_eval (fun _ => false) (oneOf .coin) .coin table [length] [item] [] (by decide)
      (known _ .coin item coin)⟩

-- Over a family of any class the table is not written as data, so the law says nothing of it:
-- the family may be a handle.
example : TypeClass.admitsWritten (fun _ => false) (oneOf .any) .data table = false := by decide

/-! ## A bound that is positive by its form -/

-- A natural below one more than a natural of the instance is a coin type at every natural:
-- no run finds it without a value.
example (natural : Nat) :
    ofClass (fun _ => false) .coin
      ((Ty.bounded ((Size.parameter 0).add (.literal 1))).eval [natural] [] []) = true :=
  ofClass_eval _ (fun _ => none) .coin _ [natural] [] [] (by decide)
    (fun _ _ found => nomatch found)

-- Below the bare natural it is not written as a type of any class, and at zero its ground
-- type has no value: the form refuses what one run would refute.
example : [TypeClass.any, .data, .coin].map (fun bound =>
    bound.admitsWritten (fun _ => false) (fun _ => none) (.bounded (.parameter 0))) =
    [false, false, false] := by decide
example : ofClass (fun _ => false) .any ((Ty.bounded (.parameter 0)).eval [0] [] []) = false := by
  decide +kernel

/-! ## A length that no computation goes through -/

/-- A table of two to the twentieth field elements. -/
def largeTable : Ty := .sequence (.primitive key% "field") (Size.two (.literal 20))

/-- A million pairs of a natural below seven and a field element. -/
def largeCoins : Ty :=
  .sequence (.tuple [.bounded (.literal 7), .primitive key% "field"]) (Size.two (.literal 20))

-- The ground type has a million positions, and its class is a fact of each. The law gives it
-- from the written type, which has one item.
example : ((largeTable.eval [] [] []) matches .sequence 1048576 _) = true := by decide +kernel
example : ofClass (· == key% "field") .data (largeTable.eval [] [] []) = true :=
  ofClass_eval _ (fun _ => none) .data largeTable [] [] [] (by decide +kernel)
    (fun _ _ found => nomatch found)
example : ofClass (· == key% "field") .coin (largeCoins.eval [] [] []) = true :=
  ofClass_eval _ (fun _ => none) .coin largeCoins [] [] [] (by decide +kernel)
    (fun _ _ found => nomatch found)

-- At two to a natural of the instance: every natural.
example (exponent : Nat) :
    ofClass (· == key% "field") .coin
      ((Ty.sequence (.primitive key% "field") (Size.two (.parameter 0))).eval [exponent] [] []) =
        true :=
  ofClass_eval _ (fun _ => none) .coin _ [exponent] [] [] (by decide +kernel)
    (fun _ _ found => nomatch found)

end DemonstrandumTests.Semantics.Checked.Class
