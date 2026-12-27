module

public import QuodLibrary.Digest.Spec
public import Demonstrandum.Semantics.Types.Size
public import Demonstrandum.Semantics.Plain

/-!
# The two functions of a digest as the code of a commitment takes them

What a hash replies is at any static values one type (`digest_eval`), whose values are the digests
(`digestIs`). **What the code of a commitment rests on** is that an interpretation applies the two
functions so (`Packs`): the type of a digest that is said holds the digests, the function that packs
gives a digest as it is said, and the function that unpacks gives it back. So a digest and what is
said of it are one to one (`Packs.say`, `Packs.hear`), and two are said to be equal exactly where
they are (`Packs.compared`).
-/

namespace QuodLibrary.Digest

open Quod.Datum Demonstrandum

@[expose] public section

/-- What a hash replies, at any static values and indices. -/
theorem digest_eval (width : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (digest width).eval naturals families indices = digestType width := by
  simp only [digestType, digest, Ty.eval, Size.eval_literal]
  rw [Size.eval_literal, Size.eval_literal]

/-- The family of what a hash replies is its ground type wherever it is evaluated. -/
theorem digest_family (width : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    Ty.family naturals families indices (digest width) = fun _ => digestType width :=
  funext fun _ => digest_eval _ _ _ _

variable {v : Vocabulary} {width : Nat}

/-- A digest as a value of an interpretation, as a hash replies it. -/
abbrev D (I : Interpretation v) (width : Nat) := El I.carrier (digestType width)

/-- These values are the digests. -/
theorem digestIs (I : Interpretation v) (width : Nat) : D I width = Digest width :=
  (digest_values I.carrier width [] []).symm

/-- Whether two digests are equal, by the interpretation's equality of values. -/
def equal (I : Interpretation v) (first second : D I width) : Bool :=
  @decide (first = second) (El.decEq I.carrier I.equal (digestType width) first second)

/-- **The two functions as an interpretation applies them.** -/
structure Packs (I : Interpretation v) (names : Names) (width : Nat) : Prop where
  /-- The type of a digest that is said holds the digests. -/
  held : D I width = I.carrier names.type
  /-- Packing a digest gives it as a value of that type. -/
  pack : ∀ value : D I width,
    I.apply names.pack ⟨[], []⟩ [encode I.carrier (digestType width) value] =
      .ok (.primitive names.type (cast held value))
  /-- Unpacking such a value gives the digest. -/
  unpack : ∀ said : I.carrier names.type,
    I.apply names.unpack ⟨[], []⟩ [.primitive names.type said] =
      .ok (encode I.carrier (digestType width) (cast held.symm said))

namespace Packs

variable {I : Interpretation v} {names : Names} (packs : Packs I names width)

/-- A digest as it is said. -/
def say (value : D I width) : I.carrier names.type := cast packs.held value

/-- What is said, as the digest that a hash replies. -/
def hear (said : I.carrier names.type) : D I width := cast packs.held.symm said

/-- A digest said is heard as itself. -/
theorem hear_say (value : D I width) : packs.hear (packs.say value) = value :=
  (cast_cast _ _ value).trans (cast_eq _ value)

/-- What is heard is said as it was. -/
theorem say_hear (said : I.carrier names.type) : packs.say (packs.hear said) = said :=
  (cast_cast _ _ said).trans (cast_eq _ said)

/-- Two digests are said as one value only where they are one. -/
theorem say_injective : Function.Injective packs.say := fun first second same => by
  rw [← packs.hear_say first, same, packs.hear_say]

/-- Two values that are said are heard as one digest only where they are one. -/
theorem hear_injective : Function.Injective packs.hear := fun first second same => by
  rw [← packs.say_hear first, same, packs.say_hear]

/-- A digest as it is said, in the universal form. -/
def written (value : D I width) : Val I.carrier := .primitive names.type (packs.say value)

/-- What is said is the digest heard, as it is said. -/
theorem written_hear (said : I.carrier names.type) :
    packs.written (packs.hear said) = .primitive names.type said :=
  congrArg (Val.primitive names.type) (packs.say_hear said)

/-- Digests as they are said, a sequence in the universal form. -/
def sequence (values : List (D I width)) : Val I.carrier :=
  .sequence (values.map packs.written).toArray

/-- A typed sequence of digests that are said is written as the list of the digests is said. -/
theorem sequence_ofFn {count : Nat} (values : Fin count → D I width) :
    encode I.carrier (.sequence count fun _ => .primitive names.type)
        (fun place => packs.say (values place)) = packs.sequence (List.ofFn values) := by
  simp only [encode, sequence, ← List.toArray_ofFn, List.map_ofFn]
  rfl

/-- Packing a digest gives it as it is said. -/
theorem packed (value : D I width) :
    I.apply names.pack ⟨[], []⟩ [encode I.carrier (digestType width) value] =
      .ok (packs.written value) :=
  packs.pack value

/-- Unpacking a digest as it is said gives the digest. -/
theorem unpacked (value : D I width) :
    I.apply names.unpack ⟨[], []⟩ [packs.written value] =
      .ok (encode I.carrier (digestType width) value) :=
  (packs.unpack (packs.say value)).trans
    (congrArg (fun value => Except.ok (encode I.carrier (digestType width) value))
      (packs.hear_say value))

/-- **The core's equality of two digests as they are said is the equality of the digests.** -/
theorem compared (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) (first second : D I width) :
    I.apply Core.dataEq.key ⟨[], [Ty.family naturals families indices names.said]⟩
        [packs.written first, packs.written second] =
      .ok (.bool (equal I first second)) :=
  (I.apply_dataEq (.primitive names.type) (packs.say first) (packs.say second)).trans
    (congrArg (fun result => Except.ok (Val.bool result))
      (decide_eq_decide.mpr packs.say_injective.eq_iff))

end Packs

end

end QuodLibrary.Digest
