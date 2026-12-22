module

public import Demonstrandum.Semantics.Spec.Interpretation
import Demonstrandum.Semantics.Function

/-!
# The laws of the core's functions of naturals, bytes and equality

Three of the core's functions of plain data, the sum of naturals, the join of two byte strings
and the comparison of two values of a type of data, are each what they say at every
interpretation. The sum of two naturals is their sum (`Interpretation.apply_natAdd`). Two byte
strings as one are the bytes of the first, then the bytes of the second
(`Interpretation.apply_bytesConcat`).

Two values of one type of data, written from typed values, are compared by the
interpretation's equality of the type (`Interpretation.apply_dataEq`). At bytes, as
code calls it at any static values, it is whether the two byte strings are one list of bytes
(`Interpretation.apply_dataEq_bytes`).
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The core's sum of two naturals, applied through an interpretation: their sum. -/
theorem Interpretation.apply_natAdd (first second : Nat) :
    I.apply Core.natAdd.key ⟨[], []⟩ [.nat first, .nat second] =
      .ok (.nat (first + second)) :=
  I.apply_encodeAll Core.natAdd.key Core.natAdd (natAdd I.carrier) rfl ⟨[], []⟩ rfl
    (first, second, ())

/-- The core's join of two byte strings, applied through an interpretation: the bytes of the
first, then the bytes of the second. -/
theorem Interpretation.apply_bytesConcat (first second : ByteArray) :
    I.apply Core.bytesConcat.key ⟨[], []⟩ [.bytes first, .bytes second] =
      .ok (.bytes ⟨(first.data.toList ++ second.data.toList).toArray⟩) :=
  I.apply_encodeAll Core.bytesConcat.key Core.bytesConcat (bytesConcat I.carrier) rfl ⟨[], []⟩
    rfl (first, second, ())

/-- The core's comparison of two values of one type of data, written from typed values and
applied through an interpretation at that type: the decision of their equality by the
interpretation's equality of the type. -/
theorem Interpretation.apply_dataEq (type : GroundTy) (first second : El I.carrier type) :
    I.apply Core.dataEq.key ⟨[], [fun _ => type]⟩
        [encode I.carrier type first, encode I.carrier type second] =
      .ok (.bool (@decide (first = second) (El.decEq I.carrier I.equal type first second))) :=
  I.apply_encodeAll Core.dataEq.key Core.dataEq (dataEq I.carrier I.equal) rfl
    ⟨[], [fun _ => type]⟩ rfl (first, second, ())

/-- The core's equality of data at bytes, as code calls it at any static values: whether the
two byte strings are one list of bytes. -/
theorem Interpretation.apply_dataEq_bytes (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) (left right : ByteArray) :
    I.apply Core.dataEq.key ⟨[], [Ty.family naturals families indices .bytes]⟩
        [.bytes left, .bytes right] =
      .ok (.bool (decide (left.data.toList = right.data.toList))) := by
  have same : left = right ↔ left.data.toList = right.data.toList := by
    rw [Array.toList_inj]
    exact ByteArray.ext_iff
  exact (I.apply_dataEq .bytes left right).trans
    (congrArg (fun result => Except.ok (Val.bool result)) (decide_eq_decide.mpr same))

end

end Demonstrandum
