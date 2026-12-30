module

public import Demonstrandum.Semantics.Spec.Interpretation
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size

/-!
# The laws of the core's functions of positions

A position below a bound is a value of a bounded type, the type at which the core reads an item
of a sequence. Two of the core's functions that relate it to a natural are each what they say at
every interpretation: the comparison of a natural with a position is whether the two are one
natural (`Interpretation.apply_boundedIs`), and a position as a natural is the natural that it is
(`Interpretation.apply_boundedNatural`).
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
