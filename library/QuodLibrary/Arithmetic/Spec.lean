module

public import QuodLibrary.Arithmetic.Datum
public import Demonstrandum.Statement.Ownership
public import Mathlib.Algebra.Field.Basic

/-!
# The arithmetic unit over a field

The sum, the difference and the product of two elements, the inverse of an element, where that of
zero is zero, and the element that a natural is: each is that of the field. Each has the ordinary
per-key counter of a function. The equality of the field's carrier is decided by the field's own
decision (`equal`), which the core's equality of data reads.

**The meanings of the five functions are written once** (`functionsAt`), over any ring and at any
carriers that hold it at the key of the field. So the unit over a field (`entry`), the unit beside a
group and the unit that a deployment has by its record are the same functions. An element of a ring
has one inverse at most. `Ring.inverse` gives it, and zero where there is none, and it asks by
choice which of the two is so. The unit is run, so it takes a function that is computed and gives
the same (`Inverses`). A ring has one such function, in whatever way it is computed.
-/

namespace QuodLibrary.Arithmetic

open Demonstrandum Quod.Datum

@[expose] public section

/-! ## The functions -/

/-- **The inverses of a ring, computed**: the inverse of an element that has one, and zero of an
element that has none. -/
structure Inverses (F : Type) [Ring F] where
  inverse : F → F
  inverse_eq (value : F) : inverse value = Ring.inverse value

instance {F : Type} [Ring F] : Subsingleton (Inverses F) where
  allEq := fun ⟨one, first⟩ ⟨other, second⟩ => by
    obtain rfl : one = other := funext fun value => (first value).trans (second value).symm
    rfl

/-- The inverses of a field, where that of zero is zero. -/
def Inverses.ofField (F : Type) [Field F] : Inverses F :=
  ⟨fun value => value⁻¹, fun value => (Ring.inverse_eq_inv value).symm⟩

/-- **The meanings of the unit's functions** at carriers that hold a ring at the key of the field,
with the inverses of the ring. -/
def functionsAt {F : Type} [Ring F] (inverses : Inverses F) {carrier : Carriers}
    (held : F = carrier key% "field") : FunctionMeanings carrier declarations.owned.functions :=
  (.total fun _ (natural, ()) => cast held ((show Nat from natural) : F),
    .total fun _ (left, right, ()) => cast held (cast held.symm left + cast held.symm right),
    .total fun _ (value, ()) => cast held (inverses.inverse (cast held.symm value)),
    .total fun _ (left, right, ()) => cast held (cast held.symm left * cast held.symm right),
    .total fun _ (left, right, ()) => cast held (cast held.symm left - cast held.symm right), ())

/-! ## The unit over a field -/

variable (F : Type) [Field F] [DecidableEq F]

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
  functions := functionsAt (.ofField F) rfl

end

end QuodLibrary.Arithmetic
