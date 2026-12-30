module

public import QuodSchemes.SumCheck.Author.Cube
import Mathlib.Tactic.Ring

/-!
# A layer of gates over the points of zeros and ones

A layer of a circuit has `2 ^ w` values, and a gate has a kind and two places in the layer below. It
gives the sum of the values at its two places where its kind is zero, and their product where its
kind is one (`gate`). A claim on a layer is a weight for each of its values and the weighted sum. It
is the sum of a table of three columns (`GatesTable`), whose rows are counted by two places of `w`
coordinates each and one coordinate for the kind (`sumAt_gates`), and it comes down to the values of
the layer below at the two places of one point (`sumAt_gates_last`). A coin joins the two values to
one claim (`mix_few`), and coins for the coordinates of a point keep two columns apart
(`fold_rows_few`). Nothing here knows of a text.
-/

namespace QuodSchemes.SumCheck.Author.Cube

open Finset

@[expose] public section

variable {F : Type*} [CommRing F]

/-! ## Points of two parts -/

/-- The weights of a place sum to one. -/
theorem sum_weights (place : Nat → F) : ∀ m, ∑ j ∈ range (2 ^ m), weights place m j = 1
  | 0 => by simp [weights]
  | m + 1 => by
    have split := sum_weights_succ place m fun _ => (1 : F)
    simp only [mul_one] at split
    rw [split, sum_weights place m]
    ring

/-- A row of the first `w` digits and one of the last `w` stand below the row of the next digit. -/
theorem below_half {w x y : Nat} (inX : x < 2 ^ w) (inY : y < 2 ^ w) :
    ¬ 2 ^ (w + w) ≤ x + 2 ^ w * y := by
  rw [pow_add, not_le]
  calc x + 2 ^ w * y < 2 ^ w + 2 ^ w * y := Nat.add_lt_add_right inX _
    _ = 2 ^ w * (y + 1) := by ring
    _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_left _ inY

/-- **The weight of a point of two parts** is the product of the weights of the parts. -/
theorem weights_parts (place : Nat → F) (w : Nat) {x : Nat} (inX : x < 2 ^ w) :
    ∀ m y, y < 2 ^ m → weights place (w + m) (x + 2 ^ w * y) =
      weights place w x * weights (fun i => place (w + i)) m y
  | 0, y, inY => by
    obtain rfl : y = 0 := by simpa using inY
    simp [weights]
  | m + 1, y, inY => by
    by_cases low : y < 2 ^ m
    · have below : x + 2 ^ w * y < 2 ^ (w + m) := by
        rw [pow_add]
        calc x + 2 ^ w * y < 2 ^ w + 2 ^ w * y := Nat.add_lt_add_right inX _
          _ = 2 ^ w * (y + 1) := by ring
          _ ≤ 2 ^ w * 2 ^ m := Nat.mul_le_mul_left _ low
      show weights place (w + m + 1) (x + 2 ^ w * y) = _
      rw [weights_low place below, weights_parts place w inX m y low, weights_low _ low]
      ring
    · obtain ⟨z, rfl⟩ : ∃ z, y = 2 ^ m + z := ⟨y - 2 ^ m, by omega⟩
      have inZ : z < 2 ^ m := by
        rw [pow_succ] at inY
        omega
      show weights place (w + m + 1) (x + 2 ^ w * (2 ^ m + z)) = _
      rw [show x + 2 ^ w * (2 ^ m + z) = 2 ^ (w + m) + (x + 2 ^ w * z) by rw [pow_add]; ring,
        weights_high, weights_parts place w inX m z inZ, weights_high]
      ring

/-- The numbers below `2 ^ (w + m)` are those of `w` digits under those of `m` digits. -/
theorem sum_range_parts (f : Nat → F) (w : Nat) : ∀ m, ∑ j ∈ range (2 ^ (w + m)), f j =
    ∑ y ∈ range (2 ^ m), ∑ x ∈ range (2 ^ w), f (x + 2 ^ w * y)
  | 0 => by simp
  | m + 1 => by
    rw [← Nat.add_assoc, pow_succ, mul_two, sum_range_add, sum_range_parts f w m,
      sum_range_parts (fun j => f (2 ^ (w + m) + j)) w m, pow_succ 2 m, mul_two, sum_range_add]
    congr 1
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => congrArg f ?_
    rw [pow_add]
    ring

/-- **The value at a point of two parts**: the weights of `w + m` coordinates are those of the
first `w` times those of the last `m`. -/
theorem sum_weights_parts (point : Nat → F) (w : Nat) (column : Nat → F) : ∀ m,
    ∑ j ∈ range (2 ^ (w + m)), weights point (w + m) j * column j =
      ∑ y ∈ range (2 ^ m), weights (fun i => point (w + i)) m y *
        ∑ x ∈ range (2 ^ w), weights point w x * column (x + 2 ^ w * y)
  | 0 => by simp [weights]
  | m + 1 => by
    rw [← Nat.add_assoc, sum_weights_succ point (w + m) column, sum_weights_parts point w column m,
      sum_weights_parts point w (fun j => column (2 ^ (w + m) + j)) m,
      sum_weights_succ (fun i => point (w + i)) m]
    congr 2
    refine sum_congr rfl fun y _ => congrArg _ (sum_congr rfl fun x _ => ?_)
    congr 2
    rw [pow_add]
    ring

section

variable (first second : Nat → F) (w : Nat)

/-- A column that reads the first part of a point alone. -/
theorem parts_left (f : Nat → F) :
    ∑ y ∈ range (2 ^ w), weights second w y * ∑ x ∈ range (2 ^ w), weights first w x * f x =
      evaluate f first w := by
  rw [← sum_mul, sum_weights, one_mul, evaluate]

/-- A column that reads the second part of a point alone. -/
theorem parts_right (g : Nat → F) :
    ∑ y ∈ range (2 ^ w), weights second w y * ∑ x ∈ range (2 ^ w), weights first w x * g y =
      evaluate g second w := by
  simp only [← sum_mul, sum_weights, one_mul, evaluate]

/-- A column that is a product of one of each. -/
theorem parts_mul (f g : Nat → F) :
    ∑ y ∈ range (2 ^ w), weights second w y *
        ∑ x ∈ range (2 ^ w), weights first w x * (f x * g y) =
      evaluate f first w * evaluate g second w := by
  rw [evaluate, evaluate, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- A column that is a sum of one of each. -/
theorem parts_add (f g : Nat → F) :
    ∑ y ∈ range (2 ^ w), weights second w y *
        ∑ x ∈ range (2 ^ w), weights first w x * (f x + g y) =
      evaluate f first w + evaluate g second w := by
  rw [← parts_left first second w f, ← parts_right first second w g, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun x _ => by ring)

variable {first second w}

/-- Two columns that agree at the points of two parts have one value there. -/
theorem parts_congr {f g : Nat → Nat → F}
    (same : ∀ x y, x < 2 ^ w → y < 2 ^ w → f x y = g x y) :
    ∑ y ∈ range (2 ^ w), weights second w y * ∑ x ∈ range (2 ^ w), weights first w x * f x y =
      ∑ y ∈ range (2 ^ w), weights second w y * ∑ x ∈ range (2 ^ w), weights first w x * g x y :=
  sum_congr rfl fun y inY => congrArg _ (sum_congr rfl fun x inX => by
    rw [same x y (mem_range.mp inX) (mem_range.mp inY)])

end

/-- A sum over the gates comes out of the sum over the rows. -/
theorem sum_rows_gates (n m : Nat) (f : Nat → Nat → Nat → F) :
    ∑ y ∈ range n, ∑ x ∈ range n, ∑ g ∈ range m, f g x y =
      ∑ g ∈ range m, ∑ y ∈ range n, ∑ x ∈ range n, f g x y :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

/-- A column that is a sum over gates of products of one of each. -/
theorem parts_gates (first second : Nat → F) (w m : Nat) (scale : Nat → F) (f g : Nat → Nat → F) :
    ∑ y ∈ range (2 ^ w), weights second w y *
        ∑ x ∈ range (2 ^ w), weights first w x * ∑ k ∈ range m, scale k * (f k x * g k y) =
      ∑ k ∈ range m, scale k * (evaluate (f k) first w * evaluate (g k) second w) := by
  simp only [mul_sum]
  rw [sum_rows_gates]
  refine sum_congr rfl fun k _ => ?_
  rw [← parts_mul first second w (f k) (g k)]
  simp only [mul_sum]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

/-! ## A layer of gates -/

/-- **What a gate gives** of the values below: the sum of the values at its two places where its
kind is zero, their product where it is one. -/
def gate (below : Nat → F) (w : Nat) (kind : F) (left right : Nat → F) : F :=
  (1 - kind) * (evaluate below left w + evaluate below right w) +
    kind * (evaluate below left w * evaluate below right w)

/-- **The rows of the sum-check of a layer of gates.** A row is counted by `x`, then `y`, then the
kind. The first column is the sum over the gates of the weight of the gate in the claim, times
whether the gate is of the row's kind, times the weights of its two places at `x` and `y`. The two
others are one and the sum of the two values below in the half of the kind zero, and the two values
in the half of the kind one. -/
structure GatesTable (table : Nat → Nat → F) (shares kind : Nat → F) (left right : Nat → Nat → F)
    (below : Nat → F) (w : Nat) : Prop where
  adds : ∀ x y, x < 2 ^ w → y < 2 ^ w → table (x + 2 ^ w * y) 0 =
    ∑ g ∈ range (2 ^ w), shares g * (1 - kind g) * (weights (left g) w x * weights (right g) w y)
  one : ∀ x y, x < 2 ^ w → y < 2 ^ w → table (x + 2 ^ w * y) 1 = 1
  sum : ∀ x y, x < 2 ^ w → y < 2 ^ w → table (x + 2 ^ w * y) 2 = below x + below y
  multiplies : ∀ x y, x < 2 ^ w → y < 2 ^ w → table (2 ^ (w + w) + (x + 2 ^ w * y)) 0 =
    ∑ g ∈ range (2 ^ w), shares g * kind g * (weights (left g) w x * weights (right g) w y)
  first : ∀ x y, x < 2 ^ w → y < 2 ^ w → table (2 ^ (w + w) + (x + 2 ^ w * y)) 1 = below x
  second : ∀ x y, x < 2 ^ w → y < 2 ^ w → table (2 ^ (w + w) + (x + 2 ^ w * y)) 2 = below y

theorem sum_pair_add (a c v : Nat → F) (n : Nat) :
    ∑ y ∈ range n, ∑ x ∈ range n, a x * c y * (v x + v y) =
      (∑ x ∈ range n, a x * v x) * ∑ y ∈ range n, c y +
        (∑ x ∈ range n, a x) * ∑ y ∈ range n, c y * v y := by
  rw [sum_mul_sum, sum_mul_sum, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

theorem sum_pair_mul (a c v : Nat → F) (n : Nat) :
    ∑ y ∈ range n, ∑ x ∈ range n, a x * c y * (v x * v y) =
      (∑ x ∈ range n, a x * v x) * ∑ y ∈ range n, c y * v y := by
  rw [sum_mul_sum, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

section

variable {table : Nat → Nat → F} {shares kind : Nat → F} {left right : Nat → Nat → F}
  {below : Nat → F} {w : Nat}

/-- **The weighted sum of a layer is the sum of its table.** -/
theorem sumAt_gates (rows : GatesTable table shares kind left right below w) (point : Nat → F) :
    sumAt (range 3) table point (w + w + 1) 0 =
      ∑ g ∈ range (2 ^ w), shares g * gate below w (kind g) (left g) (right g) := by
  rw [sumAt_zero, pow_succ, mul_two, sum_range_add, sum_range_parts _ w w, sum_range_parts _ w w]
  have zero : ∑ y ∈ range (2 ^ w), ∑ x ∈ range (2 ^ w),
      ∏ column ∈ range 3, table (x + 2 ^ w * y) column =
        ∑ g ∈ range (2 ^ w), shares g * ((1 - kind g) *
          (evaluate below (left g) w + evaluate below (right g) w)) := by
    calc ∑ y ∈ range (2 ^ w), ∑ x ∈ range (2 ^ w), ∏ column ∈ range 3, table (x + 2 ^ w * y) column
        = ∑ y ∈ range (2 ^ w), ∑ x ∈ range (2 ^ w), ∑ g ∈ range (2 ^ w), shares g * (1 - kind g) *
            (weights (left g) w x * weights (right g) w y * (below x + below y)) := by
          refine sum_congr rfl fun y inY => sum_congr rfl fun x inX => ?_
          rw [prod_range_three, rows.adds x y (mem_range.mp inX) (mem_range.mp inY),
            rows.one x y (mem_range.mp inX) (mem_range.mp inY),
            rows.sum x y (mem_range.mp inX) (mem_range.mp inY), mul_one, sum_mul]
          exact sum_congr rfl fun g _ => by ring
      _ = ∑ g ∈ range (2 ^ w), ∑ y ∈ range (2 ^ w), ∑ x ∈ range (2 ^ w), shares g * (1 - kind g) *
            (weights (left g) w x * weights (right g) w y * (below x + below y)) :=
          sum_rows_gates _ _ _
      _ = _ := by
          refine sum_congr rfl fun g _ => ?_
          simp only [← mul_sum]
          rw [sum_pair_add, sum_weights, sum_weights]
          simp only [evaluate]
          ring
  have one : ∑ y ∈ range (2 ^ w), ∑ x ∈ range (2 ^ w),
      ∏ column ∈ range 3, table (2 ^ (w + w) + (x + 2 ^ w * y)) column =
        ∑ g ∈ range (2 ^ w), shares g * (kind g *
          (evaluate below (left g) w * evaluate below (right g) w)) := by
    calc ∑ y ∈ range (2 ^ w), ∑ x ∈ range (2 ^ w),
          ∏ column ∈ range 3, table (2 ^ (w + w) + (x + 2 ^ w * y)) column
        = ∑ y ∈ range (2 ^ w), ∑ x ∈ range (2 ^ w), ∑ g ∈ range (2 ^ w), shares g * kind g *
            (weights (left g) w x * weights (right g) w y * (below x * below y)) := by
          refine sum_congr rfl fun y inY => sum_congr rfl fun x inX => ?_
          rw [prod_range_three, rows.multiplies x y (mem_range.mp inX) (mem_range.mp inY),
            rows.first x y (mem_range.mp inX) (mem_range.mp inY),
            rows.second x y (mem_range.mp inX) (mem_range.mp inY), sum_mul, sum_mul]
          exact sum_congr rfl fun g _ => by ring
      _ = ∑ g ∈ range (2 ^ w), ∑ y ∈ range (2 ^ w), ∑ x ∈ range (2 ^ w), shares g * kind g *
            (weights (left g) w x * weights (right g) w y * (below x * below y)) :=
          sum_rows_gates _ _ _
      _ = _ := by
          refine sum_congr rfl fun g _ => ?_
          simp only [← mul_sum]
          rw [sum_pair_mul]
          simp only [evaluate]
          ring
  rw [zero, one, ← sum_add_distrib]
  exact sum_congr rfl fun g _ => by rw [gate]; ring

/-- The value of a column of `2 ^ (w + w + 1)` values at a point of three parts. -/
theorem foldedColumn_parts (column : Nat → F) (point : Nat → F) (w : Nat) :
    foldedColumn column point (w + w + 1) 0 =
      (1 - point (w + w)) * (∑ y ∈ range (2 ^ w), weights (fun i => point (w + i)) w y *
          ∑ x ∈ range (2 ^ w), weights point w x * column (x + 2 ^ w * y)) +
        point (w + w) * ∑ y ∈ range (2 ^ w), weights (fun i => point (w + i)) w y *
          ∑ x ∈ range (2 ^ w), weights point w x * column (2 ^ (w + w) + (x + 2 ^ w * y)) := by
  rw [foldedColumn_last, evaluate, sum_weights_succ, sum_weights_parts point w column w,
    sum_weights_parts point w (fun j => column (2 ^ (w + w) + j)) w]

/-- **Where the sum-check of a layer of gates ends**, at a point whose first `w` coordinates are
`x`, the next `w` are `y` and the last is for the kind: the weighted sum over the gates of whether
the gate is of the kind there, times the weights of its two places at `x` and `y`; then one or the
value below at `x`; then the sum of the two values below at `x` and `y`, or the value at `y`. -/
theorem sumAt_gates_last (rows : GatesTable table shares kind left right below w)
    (point : Nat → F) :
    sumAt (range 3) table point (w + w + 1) (w + w + 1) =
      (∑ g ∈ range (2 ^ w), shares g *
          ((1 - point (w + w)) * (1 - kind g) + point (w + w) * kind g) *
          ((∏ i ∈ range w, (point i * left g i + (1 - point i) * (1 - left g i))) *
            ∏ i ∈ range w, (point (w + i) * right g i + (1 - point (w + i)) * (1 - right g i)))) *
        (1 - point (w + w) + point (w + w) * evaluate below point w) *
        ((1 - point (w + w)) *
            (evaluate below point w + evaluate below (fun i => point (w + i)) w) +
          point (w + w) * evaluate below (fun i => point (w + i)) w) := by
  have places : ∀ g, evaluate (weights (left g) w) point w *
      evaluate (weights (right g) w) (fun i => point (w + i)) w =
        (∏ i ∈ range w, (point i * left g i + (1 - point i) * (1 - left g i))) *
          ∏ i ∈ range w, (point (w + i) * right g i + (1 - point (w + i)) * (1 - right g i)) :=
    fun g => by rw [evaluate, evaluate, sum_weights_mul, sum_weights_mul]
  rw [sumAt_last, prod_range_three, folded_column, folded_column, folded_column,
    foldedColumn_parts, foldedColumn_parts, foldedColumn_parts,
    (parts_congr rows.adds).trans (parts_gates point _ w _ (fun g => shares g * (1 - kind g))
      (fun g => weights (left g) w) fun g => weights (right g) w),
    (parts_congr rows.multiplies).trans (parts_gates point _ w _ (fun g => shares g * kind g)
      (fun g => weights (left g) w) fun g => weights (right g) w),
    (parts_congr rows.one).trans (parts_left point _ w fun _ => 1),
    (parts_congr rows.first).trans (parts_left point _ w below),
    (parts_congr rows.sum).trans (parts_add point _ w below below),
    (parts_congr rows.second).trans (parts_right point _ w below)]
  have unit : evaluate (fun _ => (1 : F)) point w = 1 := by
    simp only [evaluate, mul_one, sum_weights]
  rw [unit, mul_sum, mul_sum, ← sum_add_distrib]
  congr 2
  · exact sum_congr rfl fun g _ => by rw [← places g]; ring
  · ring

end

/-! ## The coins -/

/-- **The coin that makes two values below one claim**: where the two values said are not those of
the layer below, the claim that they give holds for no more than one coin. -/
theorem mix_few [IsDomain F] [Fintype F] [DecidableEq F] (first second trueFirst trueSecond : F)
    (differ : ¬ (first = trueFirst ∧ second = trueSecond)) :
    (univ.filter fun coin => first + coin * second = trueFirst + coin * trueSecond).card ≤ 1 := by
  have few := join_few first (first + second) trueFirst (trueFirst + trueSecond)
    fun ⟨one, two⟩ => differ ⟨one, by rw [one] at two; exact add_left_cancel two⟩
  simpa only [add_sub_cancel_left] using few

/-- The claim that the coin gives: the weights of the first place, and those of the second times the
coin. -/
theorem sum_mixed (first second below : Nat → F) (coin : F) (w : Nat) :
    ∑ j ∈ range (2 ^ w), (weights first w j + coin * weights second w j) * below j =
      evaluate below first w + coin * evaluate below second w := by
  simp only [evaluate, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The value of a difference of two columns. -/
theorem evaluate_sub (first second point : Nat → F) (n : Nat) :
    evaluate (fun j => first j - second j) point n =
      evaluate first point n - evaluate second point n := by
  simp only [evaluate, mul_sub, sum_sub_distrib]

/-- A column after `done` variables reads the first `done` coordinates alone. -/
theorem foldedColumn_congr (column : Nat → F) {point other : Nat → F} :
    ∀ done, (∀ place, place < done → point place = other place) →
      foldedColumn column point done = foldedColumn column other done
  | 0, _ => rfl
  | done + 1, same => by
    funext row
    simp only [foldedColumn]
    rw [foldedColumn_congr column done fun place below => same place (Nat.lt_succ_of_lt below),
      same done (Nat.lt_succ_self done)]

/-- **A coin of a point, at one row**: a column that is not zero at one of two rows that a variable
joins is zero at the row that they give for no more than one coin. -/
theorem fold_few [IsDomain F] [Fintype F] [DecidableEq F] (column point : Nat → F)
    (done row : Nat) (apart : ¬ (foldedColumn column point done (row * 2) = 0 ∧
      foldedColumn column point done (row * 2 + 1) = 0)) :
    (univ.filter fun coin =>
      foldedColumn column (Function.update point done coin) (done + 1) row = 0).card ≤ 1 := by
  have same : ∀ coin, foldedColumn column (Function.update point done coin) done =
      foldedColumn column point done := fun coin =>
    foldedColumn_congr column done fun place below =>
      Function.update_of_ne (Nat.ne_of_lt below) coin point
  have few := join_few (foldedColumn column point done (row * 2))
    (foldedColumn column point done (row * 2 + 1)) 0 0 apart
  simpa only [foldedColumn, same, Function.update_self, sub_self, mul_zero, add_zero,
    zero_add] using few

/-- **A coin of a point**: a column that after `done` variables is not zero at a row of the
`2 ^ (left + 1)` that are left is zero at all the rows that are left after one more for no more than
one coin. -/
theorem fold_rows_few [IsDomain F] [Fintype F] [DecidableEq F] (column point : Nat → F)
    (done left : Nat)
    (apart : ∃ row, row < 2 ^ (left + 1) ∧ foldedColumn column point done row ≠ 0) :
    (univ.filter fun coin => ∀ row, row < 2 ^ left →
      foldedColumn column (Function.update point done coin) (done + 1) row = 0).card ≤ 1 := by
  obtain ⟨row, below, nonzero⟩ := apart
  have half : row / 2 < 2 ^ left := by
    rw [pow_succ] at below
    omega
  have split := Nat.div_add_mod' row 2
  refine (card_le_card fun coin inside => ?_).trans (fold_few column point done (row / 2) ?_)
  · rw [mem_filter] at inside ⊢
    exact ⟨inside.1, inside.2 (row / 2) half⟩
  · rintro ⟨even, odd⟩
    rcases Nat.mod_two_eq_zero_or_one row with zero | one
    · rw [zero, add_zero] at split
      exact nonzero (split ▸ even)
    · rw [one] at split
      exact nonzero (split ▸ odd)

end

end QuodSchemes.SumCheck.Author.Cube
