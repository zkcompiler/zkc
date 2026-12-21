module

public import Demonstrandum.Semantics.Spec.Interpretation
import Demonstrandum.Semantics.Function

/-!
# The laws of the core's functions of Booleans, naturals and equality

The core's functions of plain data that read Booleans and naturals, and the one that compares
two values of a type of data, are each what they say at every interpretation. The sum and the
product of two naturals are their sum and their product (`Interpretation.apply_natAdd`,
`Interpretation.apply_natMul`), and the comparison of two naturals is whether the first is
below the second (`Interpretation.apply_natLt`). Whether one of two Booleans holds is their
disjunction, and whether a Boolean does not hold is its negation
(`Interpretation.apply_boolOr`, `Interpretation.apply_boolNot`).

Two values of one type of data, written from typed values, are compared by the
interpretation's equality of the type (`Interpretation.apply_dataEq`), so the comparison is true
exactly where the two typed values are one (`Interpretation.apply_dataEq_iff`).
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

/-- The core's product of two naturals, applied through an interpretation: their product. -/
theorem Interpretation.apply_natMul (first second : Nat) :
    I.apply Core.natMul.key ⟨[], []⟩ [.nat first, .nat second] =
      .ok (.nat (first * second)) :=
  I.apply_encodeAll Core.natMul.key Core.natMul (natMul I.carrier) rfl ⟨[], []⟩ rfl
    (first, second, ())

/-- The core's comparison of two naturals, applied through an interpretation: whether the first
is below the second. -/
theorem Interpretation.apply_natLt (first second : Nat) :
    I.apply Core.natLt.key ⟨[], []⟩ [.nat first, .nat second] =
      .ok (.bool (decide (first < second))) :=
  I.apply_encodeAll Core.natLt.key Core.natLt (natLt I.carrier) rfl ⟨[], []⟩ rfl
    (first, second, ())

/-- The core's disjunction of two Booleans, applied through an interpretation: whether one of
them holds. -/
theorem Interpretation.apply_boolOr (first second : Bool) :
    I.apply Core.boolOr.key ⟨[], []⟩ [.bool first, .bool second] =
      .ok (.bool (first || second)) :=
  I.apply_encodeAll Core.boolOr.key Core.boolOr (boolOr I.carrier) rfl ⟨[], []⟩ rfl
    (first, second, ())

/-- The core's negation of a Boolean, applied through an interpretation: whether it does not
hold. -/
theorem Interpretation.apply_boolNot (value : Bool) :
    I.apply Core.boolNot.key ⟨[], []⟩ [.bool value] = .ok (.bool (!value)) :=
  I.apply_encodeAll Core.boolNot.key Core.boolNot (boolNot I.carrier) rfl ⟨[], []⟩ rfl
    (value, ())

/-- The core's comparison of two values of one type of data, written from typed values and
applied through an interpretation at that type: the decision of their equality by the
interpretation's equality of the type. -/
theorem Interpretation.apply_dataEq (type : GroundTy) (first second : El I.carrier type) :
    I.apply Core.dataEq.key ⟨[], [fun _ => type]⟩
        [encode I.carrier type first, encode I.carrier type second] =
      .ok (.bool (@decide (first = second) (El.decEq I.carrier I.equal type first second))) :=
  I.apply_encodeAll Core.dataEq.key Core.dataEq (dataEq I.carrier I.equal) rfl
    ⟨[], [fun _ => type]⟩ rfl (first, second, ())

/-- **The core's comparison of two values of one type of data is true exactly where they are
one value.** -/
theorem Interpretation.apply_dataEq_iff (type : GroundTy) (first second : El I.carrier type) :
    I.apply Core.dataEq.key ⟨[], [fun _ => type]⟩
        [encode I.carrier type first, encode I.carrier type second] = .ok (.bool true) ↔
      first = second := by
  rw [I.apply_dataEq]
  simp only [Except.ok.injEq, Val.bool.injEq, decide_eq_true_iff]

end

end Demonstrandum
