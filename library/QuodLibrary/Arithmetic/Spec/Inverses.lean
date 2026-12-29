module

public import QuodLibrary.Arithmetic.Spec
public import Mathlib.Data.ZMod.Basic

/-!
# The inverses of the integers modulo a number

An integer modulo a positive number has an inverse where its residue is coprime to the number
(`inverses`). The inverse that Mathlib writes `value⁻¹` there is not always zero at an element that
has none: modulo six it takes two to one.
-/

namespace QuodLibrary.Arithmetic

@[expose] public section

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
