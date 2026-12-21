module

import Demonstrandum.Semantics.Positions
import Demonstrandum.Semantics.Spec.Signature
import Quod.Datum.Check.Code
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten

/-!
# The core's arithmetic of positions, applied

At an interpretation of a vocabulary that declares nothing, the sum of two positions, a
position below a bound as one below a larger sum, the position of an item in rows and its
split back into a row and a place, the reversal of a position and the bits of a position
answer by their keys, and each answer is an instance of the function's law. The split and then
the position in rows give a position back at every interpretation. Code that calls each function
at static naturals that are the natural parameters of a definition passes the check of code,
where the result type of the sum, of the position below a larger sum, of the position in rows
and of the split has no value by its form.

The controls: a natural that is not below the bound that the function reads is a fault, as is
a call at another number of static naturals; the position in rows at a changed row is another
position; the order of the two static naturals of the split and of the position in rows is the
order of rows and places, so the other order gives other answers; and the check of code refuses
a call at another number of static naturals, at an argument of another type, and with a binder
of another type than the result.
-/

namespace DemonstrandumTests.Semantics.Positions

open Quod.Datum Demonstrandum

/-- An interpretation of the vocabulary that declares nothing. -/
def model : Interpretation ⟨[], [], [], []⟩ where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl

/-! ## The sum of two positions, and a position below a larger sum -/

-- Position one below two and position two below three are position three below five.
example : model.apply Core.boundedAdd.key ⟨[2, 3], []⟩ [.nat 1, .nat 2] = .ok (.nat 3) := by
  kernel_rfl

-- The controls: the natural two is no position below two, and the sum reads two bounds.
example : model.apply Core.boundedAdd.key ⟨[2, 3], []⟩ [.nat 2, .nat 0] = .error .fault := by
  kernel_rfl
example : model.apply Core.boundedAdd.key ⟨[2, 3], []⟩ [.nat 0, .nat 3] = .error .fault := by
  kernel_rfl
example : model.apply Core.boundedAdd.key ⟨[5], []⟩ [.nat 1, .nat 2] = .error .fault := by
  kernel_rfl

-- Position one below two is position one below five.
example : model.apply Core.boundedLeft.key ⟨[2, 3], []⟩ [.nat 1] = .ok (.nat 1) := by
  kernel_rfl

-- The control: the natural two is below five and is no position below two, the bound that the
-- function reads.
example : model.apply Core.boundedLeft.key ⟨[2, 3], []⟩ [.nat 2] = .error .fault := by
  kernel_rfl
example : model.apply Core.boundedLeft.key ⟨[2], []⟩ [.nat 1] = .error .fault := by
  kernel_rfl

-- The laws at this interpretation are those runs.
example : model.apply Core.boundedAdd.key ⟨[2, 3], []⟩ [.nat 1, .nat 2] = .ok (.nat 3) :=
  model.apply_boundedAdd 2 3 ⟨1, by decide⟩ ⟨2, by decide⟩
example : model.apply Core.boundedLeft.key ⟨[2, 3], []⟩ [.nat 1] = .ok (.nat 1) :=
  model.apply_boundedLeft 2 3 ⟨1, by decide⟩

/-! ## Rows: the position of an item, and its row and place

Six items in two rows of three: the item at row one and place two is item five. -/

example : model.apply Core.boundedPair.key ⟨[2, 3], []⟩ [.nat 1, .nat 2] = .ok (.nat 5) := by
  kernel_rfl
example : model.apply Core.boundedSplit.key ⟨[2, 3], []⟩ [.nat 5] =
    .ok (.tuple [.nat 1, .nat 2]) := by
  kernel_rfl

-- The split of item four is row one and place one, and the position in rows of those is item
-- four again; at row zero and the same place it is item one.
example : model.apply Core.boundedSplit.key ⟨[2, 3], []⟩ [.nat 4] =
    .ok (.tuple [.nat 1, .nat 1]) := by
  kernel_rfl
example : model.apply Core.boundedPair.key ⟨[2, 3], []⟩ [.nat 1, .nat 1] = .ok (.nat 4) := by
  kernel_rfl
example : model.apply Core.boundedPair.key ⟨[2, 3], []⟩ [.nat 0, .nat 1] = .ok (.nat 1) := by
  kernel_rfl

-- The order of the static naturals: in three rows of two, item four is row two and place zero,
-- and row one and place one is item three.
example : model.apply Core.boundedSplit.key ⟨[3, 2], []⟩ [.nat 4] =
    .ok (.tuple [.nat 2, .nat 0]) := by
  kernel_rfl
example : model.apply Core.boundedPair.key ⟨[3, 2], []⟩ [.nat 1, .nat 1] = .ok (.nat 3) := by
  kernel_rfl

-- The controls: a row at the number of rows, a place at the length of a row, and an item at
-- the number of items are no positions; the functions read two static naturals.
example : model.apply Core.boundedPair.key ⟨[2, 3], []⟩ [.nat 2, .nat 0] = .error .fault := by
  kernel_rfl
example : model.apply Core.boundedPair.key ⟨[2, 3], []⟩ [.nat 0, .nat 3] = .error .fault := by
  kernel_rfl
example : model.apply Core.boundedSplit.key ⟨[2, 3], []⟩ [.nat 6] = .error .fault := by
  kernel_rfl
example : model.apply Core.boundedSplit.key ⟨[6], []⟩ [.nat 4] = .error .fault := by
  kernel_rfl
example : model.apply Core.boundedPair.key ⟨[2, 3, 1], []⟩ [.nat 1, .nat 1] = .error .fault := by
  kernel_rfl

-- The laws at this interpretation are those runs.
example : model.apply Core.boundedPair.key ⟨[2, 3], []⟩ [.nat 1, .nat 2] = .ok (.nat 5) :=
  model.apply_boundedPair 2 3 ⟨1, by decide⟩ ⟨2, by decide⟩
example : model.apply Core.boundedSplit.key ⟨[2, 3], []⟩ [.nat 5] =
    .ok (.tuple [.nat 1, .nat 2]) :=
  (model.apply_boundedSplit 2 3 ⟨5, by decide⟩).trans (by kernel_rfl)

-- At every interpretation, the position in rows of the row and the place that the split gives
-- is the position that was split.
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (rows length : Nat)
    (position : Fin (rows * length)) :
    I.apply Core.boundedSplit.key ⟨[rows, length], []⟩ [.nat position.val] =
        .ok (.tuple [.nat (position.val / length), .nat (position.val % length)]) ∧
      I.apply Core.boundedPair.key ⟨[rows, length], []⟩
        [.nat (position.val / length), .nat (position.val % length)] = .ok (.nat position.val) := by
  have positive : 0 < length := Nat.pos_of_ne_zero fun zero => by
    have below := position.isLt
    simp [zero] at below
  refine ⟨I.apply_boundedSplit rows length position, ?_⟩
  have row : position.val / length < rows := (Nat.div_lt_iff_lt_mul positive).mpr position.isLt
  rw [I.apply_boundedPair rows length ⟨_, row⟩ ⟨_, Nat.mod_lt _ positive⟩]
  simp only [Nat.div_add_mod']

-- At every interpretation, the position in rows at the next row is the position at the row and
-- one row more.
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (rows length : Nat)
    (row : Fin rows) (next : row.val + 1 < rows) (place : Fin length) :
    I.apply Core.boundedPair.key ⟨[rows, length], []⟩ [.nat (row.val + 1), .nat place.val] =
      .ok (.nat (row.val * length + place.val + length)) := by
  rw [I.apply_boundedPair rows length ⟨row.val + 1, next⟩ place]
  simp only [Nat.succ_mul]
  rw [Nat.add_right_comm]

/-! ## The reversal of a position -/

-- Below four, position one is position two from the last, and position zero is position three.
example : model.apply Core.boundedReverse.key ⟨[4], []⟩ [.nat 1] = .ok (.nat 2) := by
  kernel_rfl
example : model.apply Core.boundedReverse.key ⟨[4], []⟩ [.nat 0] = .ok (.nat 3) := by
  kernel_rfl
-- Below two, it is the other of two.
example : model.apply Core.boundedReverse.key ⟨[2], []⟩ [.nat 0] = .ok (.nat 1) := by
  kernel_rfl

-- The controls: the natural four is no position below four, and the reversal reads one bound.
example : model.apply Core.boundedReverse.key ⟨[4], []⟩ [.nat 4] = .error .fault := by
  kernel_rfl
example : model.apply Core.boundedReverse.key ⟨[4, 1], []⟩ [.nat 1] = .error .fault := by
  kernel_rfl

-- The law at this interpretation is that run.
example : model.apply Core.boundedReverse.key ⟨[4], []⟩ [.nat 1] = .ok (.nat 2) :=
  model.apply_boundedReverse 4 ⟨1, by decide⟩

/-! ## The bits of a position -/

-- Position six below eight is the bits zero, one and one, the lowest first.
example : model.apply Core.boundedBits.key ⟨[3], []⟩ [.nat 6] =
    .ok (.sequence #[.bool false, .bool true, .bool true]) := by
  kernel_rfl
-- Below two to zero, the one position is no bits.
example : model.apply Core.boundedBits.key ⟨[0], []⟩ [.nat 0] = .ok (.sequence #[]) := by
  kernel_rfl

-- The controls: the natural eight is no position below eight, and the bits read one natural.
example : model.apply Core.boundedBits.key ⟨[3], []⟩ [.nat 8] = .error .fault := by
  kernel_rfl
example : model.apply Core.boundedBits.key ⟨[], []⟩ [.nat 0] = .error .fault := by
  kernel_rfl

-- The law at this interpretation is that run: the bits that it gives are written so.
example : model.apply Core.boundedBits.key ⟨[3], []⟩ [.nat 6] =
    .ok (.sequence #[.bool false, .bool true, .bool true]) :=
  (model.apply_boundedBits 3 ⟨6, by decide⟩).trans (by kernel_rfl)

/-! ## The check of code

A definition of two natural parameters calls each function at the parameters as its static
naturals. The result types of the sum, of the position below a larger sum, of the position in
rows and of the split have no value by their form, since either bound may be zero, and the
check of code accepts the calls. -/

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

/-- The two natural parameters, in order: the static naturals of every call here. -/
def both : StaticArgs := ⟨[.parameter 0, .parameter 1], []⟩

/-- Positions below the first natural parameter, below the second, below their sum and below
their product. -/
def belowFirst : Ty := .bounded (.parameter 0)
def belowSecond : Ty := .bounded (.parameter 1)
def belowSum : Ty := .bounded ((Size.parameter 0).add (.parameter 1))
def belowProduct : Ty := .bounded ((Size.parameter 0).mul (.parameter 1))

/-- The row and the place of a position in rows. -/
def split : Ty := .tuple [belowFirst, belowSecond]

example : (over [belowFirst, belowSecond] belowSum
    [.compute belowSum (.function Core.boundedAdd.key both [1, 0])]).check = .ok () := by
  decide +kernel
example : (over [belowFirst] belowSum
    [.compute belowSum (.function Core.boundedLeft.key both [0])]).check = .ok () := by
  decide +kernel
example : (over [belowFirst, belowSecond] belowProduct
    [.compute belowProduct (.function Core.boundedPair.key both [1, 0])]).check = .ok () := by
  decide +kernel
example : (over [belowProduct] split
    [.compute split (.function Core.boundedSplit.key both [0])]).check = .ok () := by
  decide +kernel
example : (over [belowFirst] belowFirst
    [.compute belowFirst (.function Core.boundedReverse.key ⟨[.parameter 0], []⟩ [0])]
    1).check = .ok () := by
  decide +kernel
example : (over [.bounded (Size.two (.parameter 0))] (.sequence .bool (.parameter 0))
    [.compute (.sequence .bool (.parameter 0))
      (.function Core.boundedBits.key ⟨[.parameter 0], []⟩ [0])] 1).check = .ok () := by
  decide +kernel

-- The controls. The sum's two positions in the other order are below the other bounds.
example : (over [belowSecond, belowFirst] belowSum
    [.compute belowSum (.function Core.boundedAdd.key both [1, 0])]).check =
      .error (.type "arguments") := by
  decide +kernel
-- A position below a larger sum reads two static naturals.
example : (over [belowFirst] belowSum
    [.compute belowSum (.function Core.boundedLeft.key ⟨[.parameter 0], []⟩ [0])]).check =
      .error (.scope "static naturals") := by
  decide +kernel
-- The position in rows is below the product, not the sum, and reads two static naturals.
example : (over [belowFirst, belowSecond] belowSum
    [.compute belowSum (.function Core.boundedPair.key both [1, 0])]).check =
      .error (.type "result") := by
  decide +kernel
example : (over [belowFirst, belowSecond] belowProduct
    [.compute belowProduct
      (.function Core.boundedPair.key ⟨[.parameter 0], []⟩ [1, 0])]).check =
        .error (.scope "static naturals") := by
  decide +kernel
-- At the static naturals in the other order, the split reads a position below the same
-- product and gives the row below the second parameter and the place below the first.
example : (over [belowProduct] split
    [.compute split (.function Core.boundedSplit.key ⟨[.parameter 1, .parameter 0], []⟩
      [0])]).check = .error (.type "result") := by
  decide +kernel
example : (over [belowFirst] belowFirst
    [.compute belowFirst (.function Core.boundedReverse.key both [0])]).check =
      .error (.scope "static naturals") := by
  decide +kernel
-- The bits read a position below two to the natural.
example : (over [belowFirst] (.sequence .bool (.parameter 0))
    [.compute (.sequence .bool (.parameter 0))
      (.function Core.boundedBits.key ⟨[.parameter 0], []⟩ [0])] 1).check =
        .error (.type "arguments") := by
  decide +kernel

end DemonstrandumTests.Semantics.Positions
