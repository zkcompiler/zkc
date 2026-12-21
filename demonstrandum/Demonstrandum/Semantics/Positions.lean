module

public import Demonstrandum.Semantics.Spec.Interpretation
import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.Types.Size

/-!
# The laws of the core's arithmetic of positions

A position below a bound is a value of a bounded type, and the core computes on positions by
six functions whose bounds are sums, products and powers of two of their static naturals. Each
is what it says at every interpretation, at a position given as the natural that it is:

* the sum of a position below one bound and a position below another is the sum of the
  naturals (`Interpretation.apply_boundedAdd`), and a position below a bound, as a position
  below the sum of that bound and another, is the same natural
  (`Interpretation.apply_boundedLeft`);
* the position of an item in `n` rows of `k`, of the position of its row and its position in
  the row, is the row times `k` and the place (`Interpretation.apply_boundedPair`), and a
  position below `n * k` is its quotient and its remainder by `k`
  (`Interpretation.apply_boundedSplit`), where `n` is the first static natural and `k` the
  second;
* a position below a bound `n` as far from the last as it is from the first is `n - 1` less
  the position (`Interpretation.apply_boundedReverse`);
* a position below two to a natural is a sequence of as many Booleans as the natural, the bit
  of the position at each place, the lowest first (`Interpretation.apply_boundedBits`).

Where the result type has no value by its form (a sum or a product of two bounds that may be
zero), there is no position to give either, and each law holds of every position that there is.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The core's sum of two positions, applied through an interpretation: the sum of the two
naturals, a position below the sum of the bounds. -/
theorem Interpretation.apply_boundedAdd (first second : Nat) (left : Fin first)
    (right : Fin second) :
    I.apply Core.boundedAdd.key ⟨[first, second], []⟩ [.nat left.val, .nat right.val] =
      .ok (.nat (left.val + right.val)) :=
  I.apply_encodeAll Core.boundedAdd.key Core.boundedAdd (boundedAdd I.carrier) rfl
    ⟨[first, second], []⟩ rfl
    (⟨left.val, by rw [Size.eval_parameter]; exact left.isLt⟩,
      ⟨right.val, by rw [Size.eval_parameter]; exact right.isLt⟩, ())

/-- The core's position below a bound as one below the sum of that bound and another, applied
through an interpretation: the same natural. -/
theorem Interpretation.apply_boundedLeft (bound more : Nat) (position : Fin bound) :
    I.apply Core.boundedLeft.key ⟨[bound, more], []⟩ [.nat position.val] =
      .ok (.nat position.val) :=
  I.apply_encodeAll Core.boundedLeft.key Core.boundedLeft (boundedLeft I.carrier) rfl
    ⟨[bound, more], []⟩ rfl
    (⟨position.val, by rw [Size.eval_parameter]; exact position.isLt⟩, ())

/-- The core's position of an item in rows, applied through an interpretation: the position of
the row times the length of a row, and the position in the row. -/
theorem Interpretation.apply_boundedPair (rows length : Nat) (row : Fin rows)
    (place : Fin length) :
    I.apply Core.boundedPair.key ⟨[rows, length], []⟩ [.nat row.val, .nat place.val] =
      .ok (.nat (row.val * length + place.val)) := by
  refine (I.apply_encodeAll Core.boundedPair.key Core.boundedPair (boundedPair I.carrier) rfl
    ⟨[rows, length], []⟩ rfl
    (⟨row.val, by rw [Size.eval_parameter]; exact row.isLt⟩,
      ⟨place.val, by rw [Size.eval_parameter]; exact place.isLt⟩, ())).trans ?_
  show Except.ok (Val.nat (row.val * (Size.parameter 1).eval [rows, length] [] + place.val)) = _
  rw [Size.eval_parameter]
  rfl

/-- The core's split of a position below a product, applied through an interpretation: of a
position below `rows * length`, the quotient and the remainder of its natural by `length`, the
position of its row and its position in the row. -/
theorem Interpretation.apply_boundedSplit (rows length : Nat) (position : Fin (rows * length)) :
    I.apply Core.boundedSplit.key ⟨[rows, length], []⟩ [.nat position.val] =
      .ok (.tuple [.nat (position.val / length), .nat (position.val % length)]) := by
  refine (I.apply_encodeAll Core.boundedSplit.key Core.boundedSplit (boundedSplit I.carrier)
    rfl ⟨[rows, length], []⟩ rfl
    (⟨position.val, by
      rw [product_bound, Size.eval_parameter, Size.eval_parameter]
      exact position.isLt⟩, ())).trans ?_
  show Except.ok (Val.tuple [.nat (position.val / (Size.parameter 1).eval [rows, length] []),
    .nat (position.val % (Size.parameter 1).eval [rows, length] [])]) = _
  rw [Size.eval_parameter]
  rfl

/-- The core's reversal of a position below a bound, applied through an interpretation: the
bound less one, less the position. -/
theorem Interpretation.apply_boundedReverse (bound : Nat) (position : Fin bound) :
    I.apply Core.boundedReverse.key ⟨[bound], []⟩ [.nat position.val] =
      .ok (.nat (bound - 1 - position.val)) := by
  refine (I.apply_encodeAll Core.boundedReverse.key Core.boundedReverse
    (boundedReverse I.carrier) rfl ⟨[bound], []⟩ rfl
    (⟨position.val, by rw [Size.eval_parameter]; exact position.isLt⟩, ())).trans ?_
  show Except.ok (Val.nat ((Size.parameter 0).eval [bound] [] - (position.val + 1))) = _
  rw [Size.eval_parameter, Nat.sub_sub, Nat.add_comm position.val 1]
  rfl

/-- The bits of a natural at a number of places, as a sequence of Booleans in the universal
form, at two equal numbers of places. -/
private theorem encode_bits (carrier : Carriers) {places places' : Nat} (same : places = places')
    (value : Nat) :
    encode carrier (.sequence places fun _ => .bool) (fun place => value.testBit place.val) =
      encode carrier (.sequence places' fun _ => .bool)
        (fun place => value.testBit place.val) := by
  subst same
  rfl

/-- The core's bits of a position below two to a natural, applied through an interpretation:
at each place below the natural, the lowest first, the bit of the position there. -/
theorem Interpretation.apply_boundedBits (places : Nat) (position : Fin (2 ^ places)) :
    I.apply Core.boundedBits.key ⟨[places], []⟩ [.nat position.val] =
      .ok (encode I.carrier (.sequence places fun _ => .bool)
        (fun place => position.val.testBit place.val)) :=
  (I.apply_encodeAll Core.boundedBits.key Core.boundedBits (boundedBits I.carrier) rfl
    ⟨[places], []⟩ rfl
    (⟨position.val, by rw [Size.eval_two, Size.eval_parameter]; exact position.isLt⟩, ())).trans
    (congrArg Except.ok (encode_bits I.carrier (Size.eval_parameter [places] [] 0) position.val))

end

end Demonstrandum
