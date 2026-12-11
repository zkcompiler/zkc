module

import Demonstrandum.Semantics.Checked.Class

/-! A class of types that is decided on a written type, at instances that no computation goes
through: a sequence whose length is a natural of the instance, over a family parameter. -/

namespace DemonstrandumTests.Semantics.Checked.Class

open Demonstrandum Quod.Datum

/-- Items of a family, as many as a natural says. -/
def table : Ty := .sequence (.parameter 0 []) (.parameter 0)

/-- One family, of a class. -/
def oneOf (bound : TypeClass) : Nat → Option TypeClass
  | 0 => some bound
  | _ => none

-- Written over a family of data, the table is data at every length and at every family that
-- is data: the decision is on the written type, and holds where the length is a variable.
example (length : Nat) (item : List Nat → GroundTy)
    (data : ∀ arguments, isData (item arguments) = true) :
    isData (table.eval [length] [item] []) = true :=
  ofClassForm_eval (fun _ => false) (oneOf .data) .data table [length] [item] [] (by decide)
    (fun position found known arguments => by
      match position, known with
      | 0, known =>
        cases Option.some.inj known
        exact data arguments)

-- A family of coin types is data too, and the table over it has the form of a coin type.
example (length : Nat) (item : List Nat → GroundTy)
    (coin : ∀ arguments, isCoinForm (fun _ => false) (item arguments) = true) :
    isData (table.eval [length] [item] []) = true ∧
      isCoinForm (fun _ => false) (table.eval [length] [item] []) = true :=
  have known : ∀ position found, oneOf .coin position = some found → ∀ arguments : List Nat,
      ofClassForm (fun _ => false) found
        (([item] : List (List Nat → GroundTy)).getD position (fun _ => .tuple []) arguments) =
        true := fun position found known arguments => by
    match position, known with
    | 0, known =>
      cases Option.some.inj known
      exact coin arguments
  ⟨ofClassForm_eval (fun _ => false) (oneOf .coin) .data table [length] [item] [] (by decide)
      known,
    ofClassForm_eval (fun _ => false) (oneOf .coin) .coin table [length] [item] [] (by decide)
      known⟩

-- Over a family of any class the table is not written as data, so the law says nothing of it:
-- the family may be a handle.
example : TypeClass.admitsWritten (fun _ => false) (oneOf .any) .data table = false := by decide

end DemonstrandumTests.Semantics.Checked.Class
