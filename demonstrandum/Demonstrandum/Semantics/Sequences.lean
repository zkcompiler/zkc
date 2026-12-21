module

public import Demonstrandum.Semantics.Spec.Interpretation
public import Demonstrandum.Semantics.Binders.Rules
import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.Types.Size

/-!
# The laws of the core's functions of sequences

Three core functions make a sequence from sequences of one type of item, whose type is a static
argument, a family of arity zero, as for the item of a sequence (`apply_sequenceItem_typed`).
Each is what it says at every interpretation, on sequences written from typed sequences:

* the update of a sequence at a position below its length is the sequence with the fresh item
  at the position and every other item kept (`apply_sequenceUpdate_typed`);
* two sequences as one are the items of the first, then the items of the second
  (`apply_sequenceAppend_typed`);
* a sequence of `n * k` items as rows, with `n` the first static natural and `k` the second, is
  the `n` sequences of `k` items in order: the item of a row at a place in it is the item of the
  sequence at the row times `k` and the place (`apply_sequenceChunks_typed`), the position that
  the core's `bounded.pair` gives the two.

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

/-- Two typed sequences as one, written, at lengths equal to theirs: the first length and the
sum of the two. -/
private theorem encode_append {carrier : Carriers} {type : GroundTy}
    {first second first' total : Nat} (sameFirst : first' = first)
    (sameTotal : total = first + second) (left : El carrier (.sequence first fun _ => type))
    (right : El carrier (.sequence second fun _ => type)) :
    encode carrier (.sequence total fun _ => type) (fun place =>
        if inFirst : place.val < first' then left ⟨place.val, sameFirst ▸ inFirst⟩
        else right ⟨place.val - first', by have := place.isLt; omega⟩) =
      encode carrier (.sequence (first + second) fun _ => type) (fun place =>
        if inFirst : place.val < first then left ⟨place.val, inFirst⟩
        else right ⟨place.val - first, by have := place.isLt; omega⟩) := by
  subst sameFirst sameTotal
  rfl

/-- A typed sequence as rows, written, at a number of rows and a length of a row equal to the
given. -/
private theorem encode_chunks {carrier : Carriers} {type : GroundTy}
    {rows length rows' length' : Nat} (sameRows : rows' = rows) (sameLength : length' = length)
    (value : El carrier (.sequence (rows * length) fun _ => type)) :
    encode carrier (.sequence rows' fun _ => .sequence length' fun _ => type)
        (fun row place => value ⟨row.val * length' + place.val, by
          subst sameRows sameLength
          exact pair_below row.isLt place.isLt⟩) =
      encode carrier (.sequence rows fun _ => .sequence length fun _ => type)
        (fun row place =>
          value ⟨row.val * length + place.val, pair_below row.isLt place.isLt⟩) := by
  subst sameRows sameLength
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

/-- **The core's append of two typed sequences of one type**: the sequence of the sum of their
lengths whose item at a place below the first length is the first sequence's item there, and
at a later place the second sequence's item at the place less the first length. -/
theorem apply_sequenceAppend_typed (type : GroundTy) (first second : Nat)
    (left : El I.carrier (.sequence first fun _ => type))
    (right : El I.carrier (.sequence second fun _ => type)) :
    I.apply Core.sequenceAppend.key ⟨[first, second], [fun _ => type]⟩
        [encode I.carrier (.sequence first fun _ => type) left,
          encode I.carrier (.sequence second fun _ => type) right] =
      .ok (encode I.carrier (.sequence (first + second) fun _ => type) fun place =>
        if inFirst : place.val < first then itemAt left ⟨place.val, inFirst⟩
        else itemAt right ⟨place.val - first, by have := place.isLt; omega⟩) := by
  have firstLength : (Size.parameter 0).eval [first, second] [] = first :=
    Size.eval_parameter _ _ 0
  have secondLength : (Size.parameter 1).eval [first, second] [] = second :=
    Size.eval_parameter _ _ 1
  have total : ((Size.parameter 0).add (.parameter 1)).eval [first, second] [] =
      first + second := by
    rw [sum_bound, firstLength, secondLength]
  rw [← encode_sequence_cast firstLength left, ← encode_sequence_cast secondLength right]
  exact (I.apply_encodeAll Core.sequenceAppend.key Core.sequenceAppend
    (sequenceAppend I.carrier) rfl ⟨[first, second], [fun _ => type]⟩ rfl
    (fun place => left (Fin.cast firstLength place),
      fun place => right (Fin.cast secondLength place), ())).trans
    (congrArg Except.ok (encode_append firstLength total left right))

/-- **The core's rows of a typed sequence of one type**: of a sequence of `rows * length`
items, the `rows` sequences of `length` items whose item at a row and a place in it is the
item of the sequence at the row times `length` and the place. -/
theorem apply_sequenceChunks_typed (type : GroundTy) (rows length : Nat)
    (value : El I.carrier (.sequence (rows * length) fun _ => type)) :
    I.apply Core.sequenceChunks.key ⟨[rows, length], [fun _ => type]⟩
        [encode I.carrier (.sequence (rows * length) fun _ => type) value] =
      .ok (encode I.carrier (.sequence rows fun _ => .sequence length fun _ => type)
        fun row place =>
          itemAt value ⟨row.val * length + place.val, pair_below row.isLt place.isLt⟩) := by
  have rowsLength : (Size.parameter 0).eval [rows, length] [] = rows :=
    Size.eval_parameter _ _ 0
  have rowLength : (Size.parameter 1).eval [rows, length] [] = length :=
    Size.eval_parameter _ _ 1
  have total : ((Size.parameter 0).mul (.parameter 1)).eval [rows, length] [] =
      rows * length := by
    rw [product_bound, rowsLength, rowLength]
  rw [← encode_sequence_cast total value]
  exact (I.apply_encodeAll Core.sequenceChunks.key Core.sequenceChunks
    (sequenceChunks I.carrier) rfl ⟨[rows, length], [fun _ => type]⟩ rfl
    (fun place => value (Fin.cast total place), ())).trans
    (congrArg Except.ok (encode_chunks rowsLength rowLength value))

end

end Demonstrandum
