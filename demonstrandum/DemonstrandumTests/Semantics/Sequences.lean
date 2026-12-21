module

import Demonstrandum.Semantics.Sequences
import Demonstrandum.Semantics.Binders.Rules
import Demonstrandum.Semantics.Spec.Signature
import Quod.Datum.Check.Code
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten

/-!
# The core's functions of sequences, applied

At an interpretation of a vocabulary that declares nothing, the update of a sequence at a
position, two sequences as one, and a sequence as rows answer by their keys, and each answer
is an instance of the function's law. At every interpretation, the item of an updated sequence
at the position is the fresh item and the item at every other position is kept. Code that calls
each function at static naturals that are the natural parameters of a definition passes the
check of code.

The controls: a position at the length, a fresh item of another type, a sequence of another
length than the static naturals say, and a call at another number of static arguments are
faults; two sequences as one in the other order are another sequence; six items as two rows of
three are not three rows of two; and the check of code refuses a call at another number of
static arguments, at an argument of another type, and with a binder of another type than the
result.
-/

namespace DemonstrandumTests.Semantics.Sequences

open Quod.Datum Demonstrandum

/-- An interpretation of the vocabulary that declares nothing. -/
def model : Interpretation ⟨[], [], [], []⟩ where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl

/-- The type of the items of every sequence here, as a family of arity zero. -/
def natItems : List (List Nat → GroundTy) := [fun _ => .nat]

/-! ## The update of a sequence -/

-- The item at position one of ten, eleven and twelve is replaced by seven, and the two others
-- are kept.
example : model.apply Core.sequenceUpdate.key ⟨[3], natItems⟩
    [.sequence #[.nat 10, .nat 11, .nat 12], .nat 1, .nat 7] =
      .ok (.sequence #[.nat 10, .nat 7, .nat 12]) := by
  kernel_rfl
example : model.apply Core.sequenceUpdate.key ⟨[3], natItems⟩
    [.sequence #[.nat 10, .nat 11, .nat 12], .nat 2, .nat 7] =
      .ok (.sequence #[.nat 10, .nat 11, .nat 7]) := by
  kernel_rfl

-- The controls: the natural three is no position below three, a Boolean is no natural, a
-- sequence of two is no sequence of three, and the update reads one type.
example : model.apply Core.sequenceUpdate.key ⟨[3], natItems⟩
    [.sequence #[.nat 10, .nat 11, .nat 12], .nat 3, .nat 7] = .error .fault := by
  kernel_rfl
example : model.apply Core.sequenceUpdate.key ⟨[3], natItems⟩
    [.sequence #[.nat 10, .nat 11, .nat 12], .nat 1, .bool true] = .error .fault := by
  kernel_rfl
example : model.apply Core.sequenceUpdate.key ⟨[3], natItems⟩
    [.sequence #[.nat 10, .nat 11], .nat 1, .nat 7] = .error .fault := by
  kernel_rfl
example : model.apply Core.sequenceUpdate.key ⟨[3], []⟩
    [.sequence #[.nat 10, .nat 11, .nat 12], .nat 1, .nat 7] = .error .fault := by
  kernel_rfl

-- The law at this interpretation is that run.
example : model.apply Core.sequenceUpdate.key ⟨[3], natItems⟩
    [encode model.carrier (.sequence 3 fun _ => .nat) (fun place => (10 + place.val : Nat)),
      .nat 1, encode model.carrier .nat (7 : Nat)] =
      .ok (.sequence #[.nat 10, .nat 7, .nat 12]) :=
  (apply_sequenceUpdate_typed model .nat 3 (fun place => (10 + place.val : Nat)) ⟨1, by decide⟩
    (7 : Nat)).trans (by kernel_rfl)

-- At every interpretation, the update changes exactly one item: read back, the item at the
-- position is the fresh item, and the item at another position is the one before.
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (type : GroundTy)
    (count : Nat) (value : El I.carrier (.sequence count fun _ => type))
    (position : Fin count) (fresh : El I.carrier type) :
    (I.apply Core.sequenceUpdate.key ⟨[count], [fun _ => type]⟩
        [encode I.carrier (.sequence count fun _ => type) value, .nat position.val,
          encode I.carrier type fresh] >>= fun updated =>
      I.apply Core.sequenceItem.key ⟨[count], [fun _ => type]⟩ [updated, .nat position.val]) =
      .ok (encode I.carrier type fresh) := by
  rw [apply_sequenceUpdate_typed, except_bind_ok]
  exact (apply_sequenceItem_typed I type count _ position).trans (by simp [itemAt])
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (type : GroundTy)
    (count : Nat) (value : El I.carrier (.sequence count fun _ => type))
    (position other : Fin count) (apart : other ≠ position) (fresh : El I.carrier type) :
    (I.apply Core.sequenceUpdate.key ⟨[count], [fun _ => type]⟩
        [encode I.carrier (.sequence count fun _ => type) value, .nat position.val,
          encode I.carrier type fresh] >>= fun updated =>
      I.apply Core.sequenceItem.key ⟨[count], [fun _ => type]⟩ [updated, .nat other.val]) =
      .ok (encode I.carrier type (itemAt value other)) := by
  rw [apply_sequenceUpdate_typed, except_bind_ok]
  exact (apply_sequenceItem_typed I type count _ other).trans
    (by simp [itemAt, Fin.val_ne_of_ne apart])

/-! ## Two sequences as one -/

-- One and two, then three, are one, two and three; three, then one and two, are three, one and
-- two: another sequence.
example : model.apply Core.sequenceAppend.key ⟨[2, 1], natItems⟩
    [.sequence #[.nat 1, .nat 2], .sequence #[.nat 3]] =
      .ok (.sequence #[.nat 1, .nat 2, .nat 3]) := by
  kernel_rfl
example : model.apply Core.sequenceAppend.key ⟨[1, 2], natItems⟩
    [.sequence #[.nat 3], .sequence #[.nat 1, .nat 2]] =
      .ok (.sequence #[.nat 3, .nat 1, .nat 2]) := by
  kernel_rfl
example : (.sequence #[.nat 1, .nat 2, .nat 3] : Val model.carrier) ≠
    .sequence #[.nat 3, .nat 1, .nat 2] := by
  simp
-- No items, then two, are the two.
example : model.apply Core.sequenceAppend.key ⟨[0, 2], natItems⟩
    [.sequence #[], .sequence #[.nat 1, .nat 2]] = .ok (.sequence #[.nat 1, .nat 2]) := by
  kernel_rfl

-- The controls: the static naturals are the lengths in the order of the sequences, and the
-- append reads two of them.
example : model.apply Core.sequenceAppend.key ⟨[1, 2], natItems⟩
    [.sequence #[.nat 1, .nat 2], .sequence #[.nat 3]] = .error .fault := by
  kernel_rfl
example : model.apply Core.sequenceAppend.key ⟨[3], natItems⟩
    [.sequence #[.nat 1, .nat 2], .sequence #[.nat 3]] = .error .fault := by
  kernel_rfl

-- The law at this interpretation is that run.
example : model.apply Core.sequenceAppend.key ⟨[2, 1], natItems⟩
    [encode model.carrier (.sequence 2 fun _ => .nat) (fun place => (place.val + 1 : Nat)),
      encode model.carrier (.sequence 1 fun _ => .nat) (fun _ => (3 : Nat))] =
      .ok (.sequence #[.nat 1, .nat 2, .nat 3]) :=
  (apply_sequenceAppend_typed model .nat 2 1 (fun place => (place.val + 1 : Nat))
    (fun _ => (3 : Nat))).trans (by kernel_rfl)

/-! ## A sequence as rows -/

/-- Six items: the naturals below six. -/
def six : Val model.carrier := .sequence #[.nat 0, .nat 1, .nat 2, .nat 3, .nat 4, .nat 5]

-- Two rows of three, and three rows of two: two other sequences.
example : model.apply Core.sequenceChunks.key ⟨[2, 3], natItems⟩ [six] =
    .ok (.sequence #[.sequence #[.nat 0, .nat 1, .nat 2], .sequence #[.nat 3, .nat 4, .nat 5]]) :=
  by kernel_rfl
example : model.apply Core.sequenceChunks.key ⟨[3, 2], natItems⟩ [six] =
    .ok (.sequence #[.sequence #[.nat 0, .nat 1], .sequence #[.nat 2, .nat 3],
      .sequence #[.nat 4, .nat 5]]) := by
  kernel_rfl
example : (.sequence #[.sequence #[.nat 0, .nat 1, .nat 2], .sequence #[.nat 3, .nat 4, .nat 5]] :
      Val model.carrier) ≠
    .sequence #[.sequence #[.nat 0, .nat 1], .sequence #[.nat 2, .nat 3],
      .sequence #[.nat 4, .nat 5]] := by
  simp

-- The controls: six items are not two rows of two, and the rows read two static naturals.
example : model.apply Core.sequenceChunks.key ⟨[2, 2], natItems⟩ [six] = .error .fault := by
  kernel_rfl
example : model.apply Core.sequenceChunks.key ⟨[6], natItems⟩ [six] = .error .fault := by
  kernel_rfl

-- The law at this interpretation is that run.
example : model.apply Core.sequenceChunks.key ⟨[2, 3], natItems⟩
    [encode model.carrier (.sequence (2 * 3) fun _ => .nat) (fun place => (place.val : Nat))] =
    .ok (.sequence #[.sequence #[.nat 0, .nat 1, .nat 2], .sequence #[.nat 3, .nat 4, .nat 5]]) :=
  (apply_sequenceChunks_typed model .nat 2 3 (fun place => (place.val : Nat))).trans
    (by kernel_rfl)

/-! ## The check of code

A definition of natural parameters calls each function at the parameters as its static
naturals and at naturals as the type of the items. -/

/-- A definition over no declaration but the core's: its parameters, its result, its body,
whose last value is its result, and its number of natural parameters. -/
def over (parameters : List Ty) (result : Ty) (statements : List Statement)
    (naturals : Nat := 2) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨naturals, parameters, result, ⟨[], []⟩⟩
  body := .mk statements 0

/-- Sequences of naturals of a length. -/
def natsOf (length : Size) : Ty := .sequence .nat length

/-- The two natural parameters, in order, and naturals as the type of the items. -/
def both : StaticArgs := ⟨[.parameter 0, .parameter 1], [.nat]⟩

example : (over [natsOf (.parameter 0), .bounded (.parameter 0), .nat] (natsOf (.parameter 0))
    [.compute (natsOf (.parameter 0))
      (.function Core.sequenceUpdate.key ⟨[.parameter 0], [.nat]⟩ [2, 1, 0])] 1).check =
        .ok () := by
  decide +kernel
example : (over [natsOf (.parameter 0), natsOf (.parameter 1)]
    (natsOf ((Size.parameter 0).add (.parameter 1)))
    [.compute (natsOf ((Size.parameter 0).add (.parameter 1)))
      (.function Core.sequenceAppend.key both [1, 0])]).check = .ok () := by
  decide +kernel
example : (over [natsOf ((Size.parameter 0).mul (.parameter 1))]
    (.sequence (natsOf (.parameter 1)) (.parameter 0))
    [.compute (.sequence (natsOf (.parameter 1)) (.parameter 0))
      (.function Core.sequenceChunks.key both [0])]).check = .ok () := by
  decide +kernel

-- The controls. A fresh item of another type than the items.
example : (over [natsOf (.parameter 0), .bounded (.parameter 0), .bool] (natsOf (.parameter 0))
    [.compute (natsOf (.parameter 0))
      (.function Core.sequenceUpdate.key ⟨[.parameter 0], [.nat]⟩ [2, 1, 0])] 1).check =
        .error (.type "arguments") := by
  decide +kernel
-- The update reads the type of the items.
example : (over [natsOf (.parameter 0), .bounded (.parameter 0), .nat] (natsOf (.parameter 0))
    [.compute (natsOf (.parameter 0))
      (.function Core.sequenceUpdate.key ⟨[.parameter 0], []⟩ [2, 1, 0])] 1).check =
        .error (.scope "static families") := by
  decide +kernel
-- The lengths in the other order are not the lengths of the sequences in their order.
example : (over [natsOf (.parameter 0), natsOf (.parameter 1)]
    (natsOf ((Size.parameter 0).add (.parameter 1)))
    [.compute (natsOf ((Size.parameter 0).add (.parameter 1)))
      (.function Core.sequenceAppend.key ⟨[.parameter 1, .parameter 0], [.nat]⟩
        [1, 0])]).check = .error (.type "arguments") := by
  decide +kernel
-- At the static naturals in the other order, the rows read a sequence of the same length and
-- give rows of the first parameter's length, as many as the second.
example : (over [natsOf ((Size.parameter 0).mul (.parameter 1))]
    (.sequence (natsOf (.parameter 1)) (.parameter 0))
    [.compute (.sequence (natsOf (.parameter 1)) (.parameter 0))
      (.function Core.sequenceChunks.key ⟨[.parameter 1, .parameter 0], [.nat]⟩ [0])]).check =
        .error (.type "result") := by
  decide +kernel

end DemonstrandumTests.Semantics.Sequences
