module

public import Mathlib.Algebra.Module.ZMod
public import QuodLibrary.PrimeGroup.Spec

/-!
# The residues are a group over their scalars

The residues modulo a number whose power by an order is one are a commutative group, with the sum
of `QuodLibrary.PrimeGroup.Spec`, and the integers modulo the order are its scalars. It is asked
that the two numbers are not zero, and nothing else of them. So a theorem about a group with scalars
holds of the group that a deployment has, once what it asks of the scalars and of the number of
elements is proved of the numbers of that deployment.
-/

namespace QuodLibrary.PrimeGroup.Element

@[expose] public section

variable {modulus order : Nat}

theorem residue_add (x y : Element modulus order) :
    (x + y).residue = x.residue * y.residue % modulus := rfl

theorem residue_scale (scalar : Nat) (x : Element modulus order) :
    (x.scale scalar).residue = x.residue ^ scalar % modulus := power_eq _ _ _

/-- **The residue of a multiple is the power.** -/
theorem residue_smul (scalar : ZMod order) (x : Element modulus order) :
    (scalar • x).residue = x.residue ^ scalar.val % modulus := power_eq _ _ _

/-- A multiple goes by the scalar modulo the order. -/
theorem scale_mod (scalar : Nat) (x : Element modulus order) :
    x.scale (scalar % order) = x.scale scalar := by
  apply ext
  rw [residue_scale, residue_scale]
  conv_rhs => rw [← Nat.div_add_mod scalar order, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
    x.member, ← Nat.pow_mod, one_pow, ← Nat.mul_mod, one_mul]

theorem scale_succ (scalar : Nat) (x : Element modulus order) :
    x.scale (scalar + 1) = x.scale scalar + x := by
  apply ext
  rw [residue_scale, residue_add, residue_scale, pow_succ, Nat.mod_mul_mod]

variable [NeZero modulus]

theorem residue_zero : (0 : Element modulus order).residue = 1 % modulus := rfl

theorem scale_zero (x : Element modulus order) : x.scale 0 = 0 := by
  apply ext
  rw [residue_scale, pow_zero, residue_zero]

theorem scale_order (x : Element modulus order) : x.scale order = 0 := by
  apply ext
  rw [residue_scale, x.member, residue_zero]

/-- The negative of an element: its multiple by the order less one. -/
instance : Neg (Element modulus order) := ⟨scale (order - 1)⟩

variable [NeZero order]

/-- **The elements are a commutative group.** -/
instance : AddCommGroup (Element modulus order) where
  add_assoc x y z := by
    apply ext
    simp only [residue_add, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  zero_add x := by
    apply ext
    rw [residue_add, residue_zero, Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt x.below]
  add_zero x := by
    apply ext
    rw [residue_add, residue_zero, Nat.mul_mod_mod, Nat.mul_one, Nat.mod_eq_of_lt x.below]
  add_comm x y := by
    apply ext
    rw [residue_add, residue_add, Nat.mul_comm]
  neg_add_cancel x := by
    change x.scale (order - 1) + x = 0
    rw [← scale_succ, Nat.sub_add_cancel (Nat.pos_of_neZero order), scale_order x]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- **The integers modulo the order are its scalars.** -/
instance : Module (ZMod order) (Element modulus order) where
  one_smul x := by
    apply ext
    change (x.scale (1 : ZMod order).val).residue = _
    rw [ZMod.val_one_eq_one_mod, scale_mod, residue_scale, pow_one, Nat.mod_eq_of_lt x.below]
  mul_smul s t x := by
    change x.scale (s * t).val = (x.scale t.val).scale s.val
    apply ext
    rw [ZMod.val_mul, scale_mod, residue_scale, residue_scale, residue_scale, ← Nat.pow_mod,
      ← pow_mul, Nat.mul_comm]
  smul_zero s := by
    change (0 : Element modulus order).scale s.val = 0
    apply ext
    rw [residue_scale, residue_zero, ← Nat.pow_mod, one_pow]
  smul_add s x y := by
    change (x + y).scale s.val = x.scale s.val + y.scale s.val
    apply ext
    rw [residue_scale, residue_add, residue_add, residue_scale, residue_scale, ← Nat.pow_mod,
      mul_pow, ← Nat.mul_mod]
  add_smul s t x := by
    change x.scale (s + t).val = x.scale s.val + x.scale t.val
    apply ext
    rw [ZMod.val_add, scale_mod, residue_add, residue_scale, residue_scale, residue_scale,
      pow_add, ← Nat.mul_mod]
  zero_smul x := by
    change x.scale (0 : ZMod order).val = 0
    rw [ZMod.val_zero, scale_zero]

end

end QuodLibrary.PrimeGroup.Element
