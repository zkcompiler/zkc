module

public import QuodLibrary.Commitment.Interfaces
public import Demonstrandum.Theory.Opening.Composition

/-!
# A presentation by the side of each label

Code has one type of labels, and a list of uses serves them by kind: the labels of one use by its
commitment, the others by those of the rest. The theory joins the rules of two kinds of labels over
two primitives (`Opening.Rules.separate`). A presentation of each side, at the labels of its side,
gives one of the two rules together (`Presentation.split`): the label of the rules at a label is
that of its side, and each value goes to its image at that side.

The parts of a presentation at one label are a record (`Presentation.Point`), so that the side is
chosen once for the label and its five maps, with no value moved along an equation of types.

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Commitment

open Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

section Points

variable {M : Type}

/-- **The parts of a presentation at one label**: the label of the rules, and the image of a
commitment, a position, a reply and the evidence there, with the payload taken back. -/
structure Presentation.Point (C Y N R E : Type) (C' Y' N' R' E' : M → Type) where
  /-- The label of the rules. -/
  label : M
  /-- The commitment of the rules at a commitment. -/
  com : C → C' label
  /-- The position of the rules at a position. -/
  position : N → N' label
  /-- The reply of the rules at a reply. -/
  reply : R → R' label
  /-- The evidence of the rules at the evidence. -/
  evidence : E → E' label
  /-- The payload, from a payload of the rules. -/
  back : Y' label → Y

end Points

section Split

variable {ι κ : Type} {prim : OracleSpec.{0, 0} ι} {other : OracleSpec.{0, 0} κ}
  {L M₁ M₂ : Type} {C Y N R E : L → Type}
  {C₁ Y₁ N₁ R₁ E₁ : M₁ → Type} {C₂ Y₂ N₂ R₂ E₂ : M₂ → Type}
  {P₁ : Opening.Rules prim C₁ Y₁ N₁ R₁ E₁} {P₂ : Opening.Rules other C₂ Y₂ N₂ R₂ E₂}
  {read : ∀ l, Y l → N l → R l}

/-- The parts of a presentation at a label. -/
def Presentation.point (across : Presentation (C := C) (E := E) P₁ read) (l : L) :
    Presentation.Point (C l) (Y l) (N l) (R l) (E l) C₁ Y₁ N₁ R₁ E₁ :=
  ⟨across.label l, across.com l, across.position l, across.reply l, across.evidence l,
    across.back l⟩

/-- The parts at a label of the first side, among the labels of two sides. -/
def Presentation.Point.first {C Y N R E : Type}
    (point : Presentation.Point C Y N R E C₁ Y₁ N₁ R₁ E₁) :
    Presentation.Point C Y N R E (Sum.elim C₁ C₂) (Sum.elim Y₁ Y₂) (Sum.elim N₁ N₂)
      (Sum.elim R₁ R₂) (Sum.elim E₁ E₂) :=
  ⟨.inl point.label, point.com, point.position, point.reply, point.evidence, point.back⟩

/-- The parts at a label of the second side, among the labels of two sides. -/
def Presentation.Point.second {C Y N R E : Type}
    (point : Presentation.Point C Y N R E C₂ Y₂ N₂ R₂ E₂) :
    Presentation.Point C Y N R E (Sum.elim C₁ C₂) (Sum.elim Y₁ Y₂) (Sum.elim N₁ N₂)
      (Sum.elim R₁ R₂) (Sum.elim E₁ E₂) :=
  ⟨.inr point.label, point.com, point.position, point.reply, point.evidence, point.back⟩

variable (p : L → Prop) [DecidablePred p]
  (one : Presentation (L := { l // p l }) (C := fun l => C l.val) (E := fun l => E l.val)
    P₁ fun l => read l.val)
  (two : Presentation (L := { l // ¬ p l }) (C := fun l => C l.val) (E := fun l => E l.val)
    P₂ fun l => read l.val)

/-- The parts at a label, by its side. -/
def Presentation.splitPoint (l : L) :
    Presentation.Point (C l) (Y l) (N l) (R l) (E l) (Sum.elim C₁ C₂) (Sum.elim Y₁ Y₂)
      (Sum.elim N₁ N₂) (Sum.elim R₁ R₂) (Sum.elim E₁ E₂) :=
  if side : p l then (one.point ⟨l, side⟩).first else (two.point ⟨l, side⟩).second

theorem Presentation.splitPoint_first {l : L} (side : p l) :
    Presentation.splitPoint p one two l = (one.point ⟨l, side⟩).first := by
  simp only [Presentation.splitPoint, side, ↓reduceDIte]

theorem Presentation.splitPoint_second {l : L} (side : ¬ p l) :
    Presentation.splitPoint p one two l = (two.point ⟨l, side⟩).second := by
  simp only [Presentation.splitPoint, side, ↓reduceDIte]

variable [DecidableEq ι] [∀ i, SampleableType (prim.Range i)]
  [DecidableEq κ] [∀ i, SampleableType (other.Range i)]

/-- **The presentation of two sides of the labels**, into the rules of the two sides over their two
primitives. -/
def Presentation.split : Presentation (C := C) (E := E) (P₁.separate P₂) read where
  label l := (Presentation.splitPoint p one two l).label
  com l := (Presentation.splitPoint p one two l).com
  position l := (Presentation.splitPoint p one two l).position
  reply l := (Presentation.splitPoint p one two l).reply
  evidence l := (Presentation.splitPoint p one two l).evidence
  back l := (Presentation.splitPoint p one two l).back
  apart := by
    rintro ⟨l, c⟩ ⟨l', c'⟩ same
    dsimp only at same
    by_cases side : p l <;> by_cases side' : p l'
    · rw [Presentation.splitPoint_first p one two side,
        Presentation.splitPoint_first p one two side'] at same
      have inner : (⟨one.label ⟨l, side⟩, one.com ⟨l, side⟩ c⟩ : (m : M₁) × C₁ m) =
          ⟨one.label ⟨l', side'⟩, one.com ⟨l', side'⟩ c'⟩ := by
        obtain ⟨labels, values⟩ := Sigma.mk.inj_iff.mp same
        obtain labels := Sum.inl.inj labels
        exact Sigma.ext labels values
      have := @one.apart ⟨⟨l, side⟩, c⟩ ⟨⟨l', side'⟩, c'⟩ inner
      obtain ⟨labels, values⟩ := Sigma.mk.inj_iff.mp this
      obtain rfl : l = l' := congrArg Subtype.val labels
      exact congrArg _ (eq_of_heq values)
    · rw [Presentation.splitPoint_first p one two side,
        Presentation.splitPoint_second p one two side'] at same
      exact nomatch (Sigma.mk.inj_iff.mp same).1
    · rw [Presentation.splitPoint_second p one two side,
        Presentation.splitPoint_first p one two side'] at same
      exact nomatch (Sigma.mk.inj_iff.mp same).1
    · rw [Presentation.splitPoint_second p one two side,
        Presentation.splitPoint_second p one two side'] at same
      have inner : (⟨two.label ⟨l, side⟩, two.com ⟨l, side⟩ c⟩ : (m : M₂) × C₂ m) =
          ⟨two.label ⟨l', side'⟩, two.com ⟨l', side'⟩ c'⟩ := by
        obtain ⟨labels, values⟩ := Sigma.mk.inj_iff.mp same
        obtain labels := Sum.inr.inj labels
        exact Sigma.ext labels values
      have := @two.apart ⟨⟨l, side⟩, c⟩ ⟨⟨l', side'⟩, c'⟩ inner
      obtain ⟨labels, values⟩ := Sigma.mk.inj_iff.mp this
      obtain rfl : l = l' := congrArg Subtype.val labels
      exact congrArg _ (eq_of_heq values)
  replies l := by
    by_cases side : p l
    · rw [Presentation.splitPoint_first p one two side]
      exact one.replies ⟨l, side⟩
    · rw [Presentation.splitPoint_second p one two side]
      exact two.replies ⟨l, side⟩
  reads l := by
    by_cases side : p l
    · rw [Presentation.splitPoint_first p one two side]
      exact one.reads ⟨l, side⟩
    · rw [Presentation.splitPoint_second p one two side]
      exact two.reads ⟨l, side⟩

end Split

end QuodLibrary.Commitment
