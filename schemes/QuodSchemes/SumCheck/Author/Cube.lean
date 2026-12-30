module

public import QuodSchemes.SumCheck.Author.RoundPolynomial
import Mathlib.Tactic.Ring

/-!
# Columns over the points of zeros and ones

A column of `2 ^ n` values has one at each point of zeros and ones, and is counted by naturals, the
first coordinate the lowest digit. Its value at any point (`evaluate`) is the sum of its values with
the weights of the point (`weights`). A layer of a tree of products has at each place the product of
two values of the next layer (`above`). A claim on the layer is a sum over the points, and comes
down to one claim on each half of the next layer (`sumAt_layer`, `sumAt_layer_last`), which a coin
joins to one (`join_few`). Nothing here knows of a text.
-/

namespace QuodSchemes.SumCheck.Author.Cube

open Polynomial Finset

@[expose] public section

variable {F : Type*} [CommRing F]

/-- The weights of the points of zeros and ones at a place of `m` coordinates. -/
def weights (place : Nat → F) : Nat → Nat → F
  | 0, _ => 1
  | m + 1, j =>
    if j < 2 ^ m then weights place m j * (1 - place m)
    else weights place m (j - 2 ^ m) * place m

theorem weights_low (place : Nat → F) {m j : Nat} (below : j < 2 ^ m) :
    weights place (m + 1) j = weights place m j * (1 - place m) := by
  simp [weights, below]

theorem weights_high (place : Nat → F) (m j : Nat) :
    weights place (m + 1) (2 ^ m + j) = weights place m j * place m := by
  simp [weights]

/-- The value of a column of `2 ^ n` values at a point. -/
def evaluate (column : Nat → F) (point : Nat → F) (n : Nat) : F :=
  ∑ j ∈ range (2 ^ n), weights point n j * column j

/-- **One more coordinate**: the value over the two halves of the places. -/
theorem sum_weights_succ (place : Nat → F) (m : Nat) (column : Nat → F) :
    ∑ j ∈ range (2 ^ (m + 1)), weights place (m + 1) j * column j =
      (1 - place m) * ∑ j ∈ range (2 ^ m), weights place m j * column j +
        place m * ∑ j ∈ range (2 ^ m), weights place m j * column (2 ^ m + j) := by
  rw [pow_succ, mul_two, sum_range_add, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun j inside => ?_
    rw [weights_low place (mem_range.mp inside)]
    ring
  · refine sum_congr rfl fun j _ => ?_
    rw [weights_high]
    ring

/-- The value of a column at a point of one more coordinate: between the values of its halves. -/
theorem evaluate_succ (column : Nat → F) (point : Nat → F) (n : Nat) :
    evaluate column point (n + 1) =
      evaluate column point n + point n *
        (evaluate (fun j => column (2 ^ n + j)) point n - evaluate column point n) := by
  rw [evaluate, sum_weights_succ]
  simp only [evaluate]
  ring

/-- The weights read the first `m` coordinates alone. -/
theorem weights_congr {place other : Nat → F} :
    ∀ m, (∀ i, i < m → place i = other i) → weights place m = weights other m
  | 0, _ => rfl
  | m + 1, same => by
    funext j
    simp only [weights]
    rw [weights_congr m fun i below => same i (Nat.lt_succ_of_lt below),
      same m (Nat.lt_succ_self m)]

/-- **The weights of two places, summed over the points**: the product over the coordinates. -/
theorem sum_weights_mul (place point : Nat → F) :
    ∀ m, ∑ j ∈ range (2 ^ m), weights place m j * weights point m j =
      ∏ i ∈ range m, (place i * point i + (1 - place i) * (1 - point i))
  | 0 => by simp [weights]
  | m + 1 => by
    rw [sum_weights_succ, prod_range_succ, ← sum_weights_mul place point m, mul_sum, mul_sum,
      ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun j inside => ?_
    rw [weights_low point (mem_range.mp inside), weights_high]
    ring

/-- A column after `done` of its variables are at the coordinates of a point. -/
def foldedColumn (column : Nat → F) (point : Nat → F) : Nat → Nat → F
  | 0 => column
  | done + 1 => fun row => foldedColumn column point done (row * 2) + point done *
      (foldedColumn column point done (row * 2 + 1) - foldedColumn column point done (row * 2))

/-- A table is folded column by column. -/
theorem folded_column {K : Type*} (table : Nat → K → F) (point : Nat → F) (column : K) :
    ∀ done row, folded table point done row column =
      foldedColumn (fun j => table j column) point done row
  | 0, _ => rfl
  | done + 1, row => by
    simp only [folded, foldedColumn, folded_column table point column done]

/-- **A folded column is the value at the point**, of the part of the column that the row stands
for. -/
theorem foldedColumn_eq (column : Nat → F) (point : Nat → F) :
    ∀ done row, foldedColumn column point done row =
      ∑ j ∈ range (2 ^ done), weights point done j * column (row * 2 ^ done + j)
  | 0, row => by simp [foldedColumn, weights]
  | done + 1, row => by
    rw [sum_weights_succ point done fun j => column (row * 2 ^ (done + 1) + j)]
    simp only [foldedColumn]
    rw [foldedColumn_eq column point done (row * 2),
      foldedColumn_eq column point done (row * 2 + 1)]
    have low : ∀ j, row * 2 * 2 ^ done + j = row * 2 ^ (done + 1) + j := fun j => by ring
    have high : ∀ j, (row * 2 + 1) * 2 ^ done + j = row * 2 ^ (done + 1) + (2 ^ done + j) :=
      fun j => by ring
    simp only [low, high]
    ring

/-- After all its variables a column is its value at the point. -/
theorem foldedColumn_last (column : Nat → F) (point : Nat → F) (n : Nat) :
    foldedColumn column point n 0 = evaluate column point n := by
  rw [foldedColumn_eq, evaluate]
  simp

/-! ## A layer -/

/-- The layer above: each value is the product of the two at its place in the halves. -/
def above (next : Nat → F) (i : Nat) : Nat → F :=
  fun j => next j * next (2 ^ i + j)

/-- The rows of the sum-check of a layer have three columns: the weight of the point at a place,
and the two values of the next layer that are multiplied there. -/
structure LayerTable (table : Nat → Nat → F) (place next : Nat → F) (i : Nat) : Prop where
  weight : ∀ j, table j 0 = weights place i j
  low : ∀ j, table j 1 = next j
  high : ∀ j, table j 2 = next (2 ^ i + j)

/-- A product over three columns. -/
theorem prod_range_three (f : Nat → F) : ∏ k ∈ range 3, f k = f 0 * f 1 * f 2 := by
  simp [prod_range_succ]

/-- **The claim on a layer is the sum of its table.** -/
theorem sumAt_layer {table : Nat → Nat → F} {place next : Nat → F} {i : Nat}
    (layer : LayerTable table place next i) (point : Nat → F) :
    sumAt (range 3) table point i 0 = evaluate (above next i) place i := by
  rw [sumAt_zero, evaluate]
  refine sum_congr rfl fun j _ => ?_
  rw [prod_range_three, layer.weight, layer.low, layer.high, above, mul_assoc]

/-- **Where the sum-check of a layer ends**: the weight of the two places, times the values of the
two halves of the next layer at the point. -/
theorem sumAt_layer_last {table : Nat → Nat → F} {place next : Nat → F} {i : Nat}
    (layer : LayerTable table place next i) (point : Nat → F) :
    sumAt (range 3) table point i i =
      (∏ k ∈ range i, (place k * point k + (1 - place k) * (1 - point k))) *
        evaluate next point i * evaluate (fun j => next (2 ^ i + j)) point i := by
  rw [sumAt_last, prod_range_three, folded_column, folded_column, folded_column,
    foldedColumn_last, foldedColumn_last, foldedColumn_last, ← sum_weights_mul place point i,
    funext layer.weight, funext layer.low, funext layer.high]
  simp only [evaluate]
  congr 2
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- **The coin that joins the two halves**: where the two values said are not those of the next
layer, the claim that they give on it holds for no more than one coin. -/
theorem join_few [IsDomain F] [Fintype F] [DecidableEq F] (low high lower higher : F)
    (differ : ¬ (low = lower ∧ high = higher)) :
    (univ.filter fun u => low + u * (high - low) = lower + u * (higher - lower)).card ≤ 1 := by
  have apart : C (high - low) * X + C low ≠ C (higher - lower) * X + C lower := by
    intro same
    have atZero := congrArg (eval 0) same
    have atOne := congrArg (eval 1) same
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, mul_one] at atZero atOne
    refine differ ⟨atZero, ?_⟩
    rw [atZero] at atOne
    exact sub_left_injective (add_right_cancel atOne)
  have few := card_agree_le (natDegree_linear_le (a := high - low) (b := low))
    (natDegree_linear_le (a := higher - lower) (b := lower)) apart
  simpa only [eval_add, eval_mul, eval_C, eval_X, add_comm, mul_comm] using few

end

end QuodSchemes.SumCheck.Author.Cube
