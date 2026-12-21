module

public import QuodLibrary.Arithmetic.Datum
public import Demonstrandum.Statement.Ownership
public import Mathlib.Algebra.Field.Basic

/-!
# The arithmetic unit over a field

Each operation has the ordinary per-key counter of a function. Field
equality uses the supplied decision procedure for actual equality.
-/

namespace QuodLibrary.Arithmetic

open Demonstrandum Quod.Datum

@[expose] public section

variable (F : Type) [Field F] [DecidableEq F]

def same (left right : F) : Bool := decide (left = right)
def plus (left right : F) : F := left + right
def times (left right : F) : F := left * right

/-- The carriers, by key. -/
def carrier : Carriers := fun key => if key = key% "field" then F else Unit

omit [DecidableEq F] in
theorem inhabited (key : Key) : Nonempty (carrier F key) := by
  unfold carrier
  split
  · exact ⟨(0 : F)⟩
  · exact ⟨()⟩

/-- Equality of each carrier is decided: the field's, and the unit type's. -/
def equal (key : Key) : DecidableEq (carrier F key) :=
  if field : key = key% "field" then
    cast (congrArg DecidableEq (by simp [carrier, field] : F = carrier F key))
      (inferInstance : DecidableEq F)
  else
    cast (congrArg DecidableEq (by simp [carrier, field] : Unit = carrier F key))
      (inferInstance : DecidableEq Unit)

def entry : UnitSpec (carrier F) where
  declarations := declarations
  functions :=
    ((.total fun _ (left, right, ()) => left && right :
        FunctionMeaning (carrier F) (function key% "bool.and" [.bool, .bool] .bool)),
     (.total fun _ (left, right, ()) => same F left right :
        FunctionMeaning (carrier F) (function key% "field.eq" [field, field] .bool)),
     (.total fun _ (left, right, ()) => plus F left right :
        FunctionMeaning (carrier F) (function key% "field.add" [field, field] field)),
     (.total fun _ (left, right, ()) => times F left right :
        FunctionMeaning (carrier F) (function key% "field.mul" [field, field] field)), ())

end

end QuodLibrary.Arithmetic
