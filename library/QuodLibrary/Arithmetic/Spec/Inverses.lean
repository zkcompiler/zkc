module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The inverses of a ring, computed

An element of a ring has one inverse at most. The function `Ring.inverse` gives it, and zero where
there is none, and it asks by choice which of the two is so. The arithmetic unit is run, so it takes
a function that is computed and gives the same (`Inverses`). A ring has one such function, in
whatever way it is computed. In a field it is the inverse of the field (`Inverses.ofField`).

In the integers modulo a positive number an element has an inverse where its residue is coprime to
the number (`inverses`). The inverse that Mathlib writes `value⁻¹` there is another one where the
number is no prime: at an element with no inverse it is not always zero.
-/

namespace QuodLibrary.Arithmetic

@[expose] public section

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

/-- The inverses of the integers modulo a positive number: that of a residue which is coprime to the
number, and zero of any other. -/
def inverses (modulus : Nat) [NeZero modulus] : Inverses (ZMod modulus) where
  inverse value := if value.val.Coprime modulus then value⁻¹ else 0
  inverse_eq value := by
    have coprime : IsUnit value ↔ value.val.Coprime modulus := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    split
    · next held =>
      obtain ⟨unit, rfl⟩ := coprime.mpr held
      rw [ZMod.inv_coe_unit, Ring.inverse_unit]
    · next none => exact (Ring.inverse_non_unit _ (mt coprime.mp none)).symm

end

end QuodLibrary.Arithmetic
