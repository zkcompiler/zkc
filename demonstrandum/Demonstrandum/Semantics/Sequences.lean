module

public import Demonstrandum.Semantics.Spec.Interpretation
public import Demonstrandum.Semantics.Binders.Rules
import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.Types.Size

/-!
# The laws of the core's functions of sequences

The update of a sequence at a position below its length, whose type of item is a static argument,
a family of arity zero, as for the item of a sequence (`apply_sequenceItem_typed`), is what it
says at every interpretation, on a sequence written from a typed sequence: the sequence with the
fresh item at the position and every other item kept (`apply_sequenceUpdate_typed`).

The items of a typed sequence are read through `itemAt`, as in the laws of code with binders.
A typed sequence is written at the length that its type says, and the function reads it at the
length that its declaration computes from the static naturals: the two are equal and not one
term, and a sequence written at one length is the same sequence written at an equal one
(`encode_sequence_cast`).
-/

namespace Demonstrandum

open Quod.Datum

public section

/-- A typed sequence of one type of item, written, is the same sequence written at an equal
length. -/
private theorem encode_sequence_cast {carrier : Carriers} {type : GroundTy}
    {written length : Nat} (same : written = length)
    (value : El carrier (.sequence length fun _ => type)) :
    encode carrier (.sequence written fun _ => type) (fun place => value (Fin.cast same place)) =
      encode carrier (.sequence length fun _ => type) value := by
  subst same
  rfl

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- **The core's update of a typed sequence of one type at a position below its length**, the
position written as a natural: the sequence with the fresh item at the position and every other
item kept. The type of the items is a static argument (a family of arity zero), as for the
item. -/
theorem apply_sequenceUpdate_typed (type : GroundTy) (count : Nat)
    (value : El I.carrier (.sequence count fun _ => type)) (position : Fin count)
    (fresh : El I.carrier type) :
    I.apply Core.sequenceUpdate.key ⟨[count], [fun _ => type]⟩
        [encode I.carrier (.sequence count fun _ => type) value, .nat position.val,
          encode I.carrier type fresh] =
      .ok (encode I.carrier (.sequence count fun _ => type)
        fun place => if place.val = position.val then fresh else itemAt value place) := by
  have length : (Size.parameter 0).eval [count] [] = count := Size.eval_parameter _ _ 0
  rw [← encode_sequence_cast length value]
  exact (I.apply_encodeAll Core.sequenceUpdate.key Core.sequenceUpdate
    (sequenceUpdate I.carrier) rfl ⟨[count], [fun _ => type]⟩ rfl
    (fun place => value (Fin.cast length place),
      ⟨position.val, by rw [Size.eval_parameter]; exact position.isLt⟩, fresh, ())).trans
    (congrArg Except.ok (encode_sequence_cast length
      fun place => if place.val = position.val then fresh else itemAt value place))

end

end Demonstrandum
