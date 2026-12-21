module

public import Demonstrandum.Semantics.Spec.Interpretation
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size

/-!
# The laws of the core's functions of positions

A position below a bound is a value of a bounded type, the type at which the core reads an item
of a sequence. The core relates it to a natural by three functions, and each is what it says at
every interpretation: the comparison of a natural with a position is whether the two are one
natural (`Interpretation.apply_boundedIs`), a natural as a position is the natural where it
is below the bound, and none otherwise (`Interpretation.apply_boundedOf`), and a position as a
natural is the natural that it is (`Interpretation.apply_boundedNatural`).
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The core's comparison of a natural with a position below a bound, applied through an
interpretation: whether the natural is the position. -/
theorem Interpretation.apply_boundedIs (bound value : Nat) (position : Fin bound) :
    I.apply Core.boundedIs.key ⟨[bound], []⟩ [.nat value, .nat position.val] =
      .ok (.bool (decide (value = position.val))) := by
  have typed : I.typed? Core.boundedIs.key = some ⟨Core.boundedIs, boundedIs I.carrier⟩ := rfl
  unfold Interpretation.apply
  rw [typed]
  dsimp only
  unfold FunctionMeaning.call
  split
  · have below : position.val < (Size.parameter 0).eval [bound] [] := by
      rw [Size.eval_parameter]
      exact position.isLt
    have decoded : decodeAll I.carrier (Ty.evalAll [bound] [] [] Core.boundedIs.parameters)
        [.nat value, .nat position.val] = some (value, ⟨position.val, below⟩, ()) :=
      decodeAll_encodeAll I.carrier [.nat, .bounded ((Size.parameter 0).eval [bound] [])]
        (value, ⟨position.val, below⟩, ())
    dsimp only
    erw [decoded]
    rfl
  · rename_i apart
    exact absurd rfl apart

/-- A natural as a position below a bound, in the universal form. -/
theorem encode_belowBound (carrier : Carriers) (bound value : Nat) :
    encode carrier (.variant [.tuple [], .bounded bound]) (belowBound carrier bound value) =
      if value < bound then .inject 1 (.nat value) else .inject 0 (.tuple []) := by
  unfold belowBound
  by_cases below : value < bound <;> simp only [below, ↓reduceDIte, ↓reduceIte] <;> rfl

/-- The core's conversion of a natural to a position below a bound, applied through an
interpretation: the second case with the natural where it is below the bound, and the first
case otherwise. -/
theorem Interpretation.apply_boundedOf (bound value : Nat) :
    I.apply Core.boundedOf.key ⟨[bound], []⟩ [.nat value] =
      .ok (if value < bound then .inject 1 (.nat value) else .inject 0 (.tuple [])) := by
  have typed : I.typed? Core.boundedOf.key = some ⟨Core.boundedOf, boundedOf I.carrier⟩ := rfl
  unfold Interpretation.apply
  rw [typed]
  dsimp only
  unfold FunctionMeaning.call
  split
  · have decoded : decodeAll I.carrier (Ty.evalAll [bound] [] [] Core.boundedOf.parameters)
        [.nat value] = some (value, ()) :=
      decodeAll_encodeAll I.carrier [.nat] (value, ())
    dsimp only
    erw [decoded]
    rename_i fits
    have size : (Size.parameter 0).eval
        ((Statics.mk [bound] []).declared Core.boundedOf.statics fits).values.naturals [] =
        bound := by
      rw [Size.eval_parameter]
      rfl
    simp only [inScope, Except.bind, FunctionMeaning.finish, boundedOf, FunctionMeaning.total,
      inDomain, Except.map]
    exact (congrArg Except.ok (encode_belowBound I.carrier _ value)).trans (by rw [size])
  · rename_i apart
    exact absurd rfl apart

/-- The core's natural of a position below a bound, applied through an interpretation: the
natural that the position is. -/
theorem Interpretation.apply_boundedNatural (bound : Nat) (position : Fin bound) :
    I.apply Core.boundedNatural.key ⟨[bound], []⟩ [.nat position.val] =
      .ok (.nat position.val) := by
  have typed : I.typed? Core.boundedNatural.key =
      some ⟨Core.boundedNatural, boundedNatural I.carrier⟩ := rfl
  unfold Interpretation.apply
  rw [typed]
  dsimp only
  unfold FunctionMeaning.call
  split
  · have below : position.val < (Size.parameter 0).eval [bound] [] := by
      rw [Size.eval_parameter]
      exact position.isLt
    have decoded : decodeAll I.carrier (Ty.evalAll [bound] [] [] Core.boundedNatural.parameters)
        [.nat position.val] = some (⟨position.val, below⟩, ()) :=
      decodeAll_encodeAll I.carrier [.bounded ((Size.parameter 0).eval [bound] [])]
        (⟨position.val, below⟩, ())
    dsimp only
    erw [decoded]
    rfl
  · rename_i apart
    exact absurd rfl apart

end

end Demonstrandum
