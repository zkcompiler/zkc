module

public import QuodSchemes.SumCheck.Author.Cube.Gates
public import QuodSchemes.SumCheck.Author.Layers

/-!
# The functions of a layer of gates over a field

What the functions of the text are in mathematics: what a gate computes of the values below
(`computed_eq`), the table that the prover of the text makes for the sum-check of a layer
(`wires_table`), its sum (`total_wires`) and its product at the last point, which the verifier
computes from two values (`product_wires`). A claim on a layer is a weight for each of its values
and their weighted sum (`Holds`). Where the claim is false that two values are said for, no more
than one coin takes them to a true claim on the values below (`one_coin`). Where it is true, the two
true values pass at every coin (`honest_values`). No interpretation and no description stands here.
-/

namespace QuodSchemes.SumCheck.Author.Circuits

open Demonstrandum.Unsized QuodSchemes.SumCheckRules
open QuodLibrary.Arithmetic (nth)
open Finset (range)

@[expose] public section

variable {F : Type} [Field F]

/-- A gate as the functions of the text take it: its kind and the places of its two inputs. -/
abbrev Gate (F : Type) : Type := F × (Nat → F) × (Nat → F) × Unit

/-! ## The functions of the text -/

theorem weighed_eq (m : Nat) (shares values : Nat → F) :
    weighed m shares values = ∑ j ∈ range m, shares j * values j := by
  simp [weighed, stateAt_add]

/-- **What a gate computes.** -/
theorem computed_eq (w : Nat) (gates : Nat → Gate F) (values : Nat → F) (g : Nat) :
    computed w gates values g =
      Cube.gate values w (gates g).1 (gates g).2.1 (gates g).2.2.1 := by
  simp only [computed, Cube.gate, evaluate_eq, Nat.cast_one]
  ring

/-- The rows one after the other: a row keeps its place. -/
theorem flat_eq (m : Nat) (rows : Nat → Nat → F) {x : Nat} (inX : x < m) (k : Nat) :
    ∀ {y : Nat}, y < k → flat m k rows (x + m * y) = rows y x := by
  induction k with
  | zero => intro y inY; omega
  | succ k step =>
    intro y inY
    by_cases before : y < k
    · have low : x + m * y < m * k :=
        calc x + m * y < m + m * y := Nat.add_lt_add_right inX _
          _ = m * (y + 1) := by ring
          _ ≤ m * k := Nat.mul_le_mul_left _ before
      have earlier := step before
      simp only [flat, stateAt] at earlier ⊢
      simpa only [low, ↓reduceIte] using earlier
    · obtain rfl : y = k := by omega
      simp only [flat, stateAt]
      simp only [Nat.not_lt.mpr (Nat.le_add_left _ _), ↓reduceIte, Nat.add_sub_cancel]

/-- All numbers of a list but the last, each at its place. -/
theorem initial_eq (m : Nat) (xs : Nat → F) {k : Nat} (inside : k < m) : initial m xs k = xs k := by
  have key : ∀ count, count ≤ m → stateAt (fun i (s : (Nat → F) × (Nat → F) × Unit) =>
      (kept i (m - i - 1 + 1) s.1, (fun k => if k < 1 then s.1 (m - i - 1) else s.2.1 (k - 1)),
        ())) (xs, repeated 0 ((0 : Nat) : F), ()) count =
          (xs, (fun k => if k < count then xs (m - count + k) else 0), ()) := by
    refine stateAt_within _ m (Prod.ext rfl (Prod.ext (funext fun k => by simp [repeated]) rfl))
      fun done within => ?_
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
    show (if k < done + 1 then xs (m - (done + 1) + k) else 0) =
      if k < 1 then xs (m - done - 1) else if k - 1 < done then xs (m - done + (k - 1)) else 0
    split_ifs <;> first | rfl | exact congrArg xs (by omega) | omega
  rw [initial, key m le_rfl]
  simp [inside]

/-- The point of the left input in the last point of a layer's sum-check. -/
theorem inputs_at_left (w : Nat) (point : Nat → F) {i : Nat} (below : i < w) :
    inputs_at w point 0 i = point i :=
  (initial_eq (2 * w) point (show 0 * w + i < 2 * w by omega)).trans
    (congrArg point (by omega))

/-- The point of the right input. -/
theorem inputs_at_right (w : Nat) (point : Nat → F) {i : Nat} (below : i < w) :
    inputs_at w point 1 i = point (w + i) :=
  (initial_eq (2 * w) point (show 1 * w + i < 2 * w by omega)).trans
    (congrArg point (by omega))

theorem weights_left (w : Nat) (point : Nat → F) :
    weights w (inputs_at w point 0) = Cube.weights point w :=
  (weights_eq _ w).trans (Cube.weights_congr w fun _ below => inputs_at_left w point below)

theorem weights_right (w : Nat) (point : Nat → F) :
    weights w (inputs_at w point 1) = Cube.weights (fun i => point (w + i)) w :=
  (weights_eq _ w).trans (Cube.weights_congr w fun _ below => inputs_at_right w point below)

/-- The value of a layer at the point of the left input. -/
theorem evaluate_left (w : Nat) (values point : Nat → F) :
    evaluate w values (inputs_at w point 0) = Cube.evaluate values point w := by
  rw [evaluate_eq, Cube.evaluate, ← weights_eq, weights_left, Cube.evaluate]

/-- The value of a layer at the point of the right input. -/
theorem evaluate_right (w : Nat) (values point : Nat → F) :
    evaluate w values (inputs_at w point 1) =
      Cube.evaluate values (fun i => point (w + i)) w := by
  rw [evaluate_eq, Cube.evaluate, ← weights_eq, weights_right, Cube.evaluate]

/-! ## The place of a gate -/

/-- The weights of the place of a gate, at a row of each kind. -/
theorem weights_place (w : Nat) (gate : Gate F) {x y : Nat} (inX : x < 2 ^ w)
    (inY : y < 2 ^ w) :
    Cube.weights (place w gate) (w + w + 1) (x + 2 ^ w * y) =
        (1 - gate.1) * (Cube.weights gate.2.1 w x * Cube.weights gate.2.2.1 w y) ∧
      Cube.weights (place w gate) (w + w + 1) (2 ^ (w + w) + (x + 2 ^ w * y)) =
        gate.1 * (Cube.weights gate.2.1 w x * Cube.weights gate.2.2.1 w y) := by
  have left : Cube.weights (place w gate) w = Cube.weights gate.2.1 w :=
    Cube.weights_congr w fun i below => by
      simp only [place, show i < 2 * w by omega, below, ↓reduceIte]
  have right : Cube.weights (fun i => place w gate (w + i)) w = Cube.weights gate.2.2.1 w :=
    Cube.weights_congr w fun i below => by
      simp only [place, show w + i < 2 * w by omega, show ¬ w + i < w by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
  have kind : place w gate (w + w) = gate.1 := by
    simp only [place, show ¬ w + w < 2 * w by omega, ↓reduceIte]
  have row := Cube.weights_parts (place w gate) w inX w y inY
  rw [left, right] at row
  refine ⟨?_, ?_⟩
  · rw [Cube.weights_low _ (Nat.lt_of_not_le (Cube.below_half inX inY)), row, kind]
    ring
  · rw [Cube.weights_high, row, kind]
    ring

/-- The value of the weights of the place of a gate at a point of two inputs and a kind. -/
theorem weight_place (w : Nat) (gate : Gate F) (point : Nat → F) :
    weight (2 * w + 1) (place w gate) point =
      ((1 - point (w + w)) * (1 - gate.1) + point (w + w) * gate.1) *
        ((∏ i ∈ range w, (point i * gate.2.1 i + (1 - point i) * (1 - gate.2.1 i))) *
          ∏ i ∈ range w,
            (point (w + i) * gate.2.2.1 i + (1 - point (w + i)) * (1 - gate.2.2.1 i))) := by
  have left : ∀ i ∈ range w,
      place w gate i * point i + (1 - place w gate i) * (1 - point i) =
        point i * gate.2.1 i + (1 - point i) * (1 - gate.2.1 i) := fun i inside => by
    have below := Finset.mem_range.mp inside
    simp only [place, show i < 2 * w by omega, below, ↓reduceIte]
    ring
  have right : ∀ i ∈ range w, place w gate (w + i) * point (w + i) +
      (1 - place w gate (w + i)) * (1 - point (w + i)) =
        point (w + i) * gate.2.2.1 i + (1 - point (w + i)) * (1 - gate.2.2.1 i) :=
    fun i inside => by
      have below := Finset.mem_range.mp inside
      simp only [place, show w + i < 2 * w by omega, show ¬ w + i < w by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      ring
  rw [weight_eq, two_mul, Finset.prod_range_succ, Finset.prod_range_add,
    Finset.prod_congr rfl left, Finset.prod_congr rfl right]
  simp only [place, show ¬ w + w < 2 * w by omega, ↓reduceIte]
  ring

/-- For each place of two inputs and a kind, the shares of the gates that have it. -/
theorem wired_eq (w : Nat) (gates : Nat → Gate F) (shares : Nat → F) (j : Nat) :
    wired w gates shares j =
      ∑ g ∈ range (2 ^ w), shares g * Cube.weights (place w (gates g)) (w + w + 1) j := by
  unfold wired
  refine congrFun (stateAt_eq (fun count k => ∑ g ∈ range count, shares g *
    Cube.weights (place w (gates g)) (w + w + 1) k) ?_ (fun done => ?_) (2 ^ w)) j
  · funext k
    simp [repeated]
  · funext k
    simp only [plus, scaled, weights_eq, Finset.sum_range_succ,
      show 2 * w + 1 = w + w + 1 by omega]
    ring

/-! ## One layer, over any values of the layer below -/

section

variable (w : Nat) (gates : Nat → Gate F) (shares values : Nat → F)

/-- **The table that the prover of the text makes is the table of the layer.** -/
theorem wires_table : Cube.GatesTable (wires w gates shares values) shares
    (fun g => (gates g).1) (fun g => (gates g).2.1) (fun g => (gates g).2.2.1) values w where
  adds x y inX inY := by
    show wired w gates shares (x + 2 ^ w * y) = _
    rw [wired_eq]
    exact Finset.sum_congr rfl fun g _ => by
      rw [(weights_place w (gates g) inX inY).1]
      ring
  one x y inX inY := by
    have low : x + 2 ^ w * y < 2 ^ (2 * w) := by
      rw [two_mul]
      exact Nat.lt_of_not_le (Cube.below_half inX inY)
    simp [wires, listed, low, repeated]
  sum x y inX inY := by
    have low : x + 2 ^ w * y < 2 ^ (2 * w) := by
      rw [two_mul]
      exact Nat.lt_of_not_le (Cube.below_half inX inY)
    have row := flat_eq (2 ^ w) (fun k => plus (2 ^ w) values (repeated (2 ^ w) (values k))) inX
      (2 ^ w) inY
    simpa [wires, listed, low, plus, repeated] using row
  multiplies x y inX inY := by
    show wired w gates shares (2 ^ (w + w) + (x + 2 ^ w * y)) = _
    rw [wired_eq]
    exact Finset.sum_congr rfl fun g _ => by
      rw [(weights_place w (gates g) inX inY).2]
      ring
  first x y inX inY := by
    have high : ¬ 2 ^ (w + w) + (x + 2 ^ w * y) < 2 ^ (2 * w) := by
      rw [two_mul]
      omega
    have back : 2 ^ (w + w) + (x + 2 ^ w * y) - 2 ^ (2 * w) = x + 2 ^ w * y := by
      rw [two_mul]
      omega
    have row := flat_eq (2 ^ w) (fun _ => values) inX (2 ^ w) inY
    simpa [wires, listed, high, back] using row
  second x y inX inY := by
    have high : ¬ 2 ^ (w + w) + (x + 2 ^ w * y) < 2 ^ (2 * w) := by
      rw [two_mul]
      omega
    have back : 2 ^ (w + w) + (x + 2 ^ w * y) - 2 ^ (2 * w) = x + 2 ^ w * y := by
      rw [two_mul]
      omega
    have row := flat_eq (2 ^ w) (fun k => repeated (2 ^ w) (values k)) inX (2 ^ w) inY
    simpa [wires, listed, high, back, repeated] using row

/-- **A claim on a layer is the sum of the table**: the weighted sum of what the gates compute of
the layer below. -/
theorem total_wires : total 3 (2 ^ (2 * w + 1)) (wires w gates shares values) =
    weighed (2 ^ w) shares (computed w gates values) := by
  rw [two_mul, weighed_eq]
  refine (total_eq 3 _ _).trans ((sumAt_zero _ _ (fun _ => 0) _).symm.trans
    ((Cube.sumAt_gates (wires_table w gates shares values) _).trans ?_))
  exact Finset.sum_congr rfl fun g _ => by rw [computed_eq]

/-- **Its product at the last point of the sum-check** is what the verifier of the text computes
there, from the values of the layer below at the two points in it. -/
theorem product_wires (point said : Nat → F) (first : said 0 = Cube.evaluate values point w)
    (second : said 1 = Cube.evaluate values (fun i => point (w + i)) w) :
    product 3 (2 * w + 1) (wires w gates shares values) point =
      closed w gates shares point said := by
  rw [product_eq, two_mul, ← sumAt_last,
    Cube.sumAt_gates_last (wires_table w gates shares values)]
  simp only [closed, stateAt_add, weight_place]
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, two_mul, first, second]
  congr 2
  exact Finset.sum_congr rfl fun g _ => by ring

/-- **The claim that the coin gives** is the weighted sum of the layer below where the two values
said are its values at the two points. -/
theorem weighed_next (point : Nat → F) (coin : F) :
    weighed (2 ^ w) (plus (2 ^ w) (weights w (inputs_at w point 0))
        (scaled (2 ^ w) (weights w (inputs_at w point 1)) coin)) values =
      Cube.evaluate values point w +
        coin * Cube.evaluate values (fun i => point (w + i)) w := by
  rw [weighed_eq, ← Cube.sum_mixed]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [plus, scaled, weights_left, weights_right]
  ring

end

/-! ## The claims of a layer, as the printed rules have them -/

variable (values : Nat → F) (w : Nat)

/-- The sum of a claim reads its shares below their number alone. -/
theorem weighed_nth (m : Nat) (shares others : Nat → F) :
    weighed m (nth fun j : Fin m => shares j) others = weighed m shares others := by
  rw [weighed_eq, weighed_eq]
  exact Finset.sum_congr rfl fun j inside => by simp [nth, Finset.mem_range.mp inside]

/-- The gates of a claim, as the functions of the text take them. -/
abbrev gatesOf (gates : Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) : Nat → Gate F :=
  nth fun j => ((gates j).1, nth (gates j).2.1, nth (gates j).2.2.1, ())

/-- **What a claim on a layer says**: its sum is the weighted sum of the values of the layer. -/
def Holds (claim : (Fin (2 ^ w) → F) × F × Unit) : Prop :=
  claim.2.1 = weighed (2 ^ w) (nth claim.1) values

/-- What a claim says where the sum-check of a layer of gates ends, over the values below. -/
def Ended (claim : (Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × (Fin (2 ^ w) → F) ×
    ((Fin (2 * w + 1) → F) × F × Unit) × Unit) : Prop :=
  claim.2.2.1.2.1 = product 3 (2 * w + 1) (wires w (gatesOf w claim.1) (nth claim.2.1) values)
    (nth claim.2.2.1.1)

/-- The claim that a coin gives holds where its sum is that of the two true values. -/
theorem holds_next (point : Nat → F) (coin sum : F) :
    Holds values w (fun j => plus (2 ^ w) (weights w (inputs_at w point 0))
        (scaled (2 ^ w) (weights w (inputs_at w point 1)) coin) j, sum, ()) ↔
      sum = Cube.evaluate values point w +
        coin * Cube.evaluate values (fun i => point (w + i)) w := by
  rw [Holds, weighed_nth, weighed_next]

/-- **No more than one coin takes two values to a true claim** on the layer below, where the claim
is false that they are said for. -/
theorem one_coin [DecidableEq F] [Finite F]
    (claim : (Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × (Fin (2 ^ w) → F) ×
      ((Fin (2 * w + 1) → F) × F × Unit) × Unit)
    (message : Fin 2 → F) (invalid : ¬ Ended values w claim) :
    {coin : F | Below.check w (gatesOf w claim.1, nth claim.2.1,
          (nth claim.2.2.1.1, claim.2.2.1.2.1, ()), ()) (nth message) = true ∧
        Holds values w (fun j => plus (2 ^ w) (weights w (inputs_at w (nth claim.2.2.1.1) 0))
          (scaled (2 ^ w) (weights w (inputs_at w (nth claim.2.2.1.1) 1)) coin) j,
          nth message 0 + coin * nth message 1, ())}.ncard ≤ 1 := by
  let _ : Fintype F := .ofFinite F
  by_cases passes : Below.check w (gatesOf w claim.1, nth claim.2.1,
      (nth claim.2.2.1.1, claim.2.2.1.2.1, ()), ()) (nth message) = true
  · have few := Cube.mix_few (nth message 0) (nth message 1)
      (Cube.evaluate values (nth claim.2.2.1.1) w)
      (Cube.evaluate values (fun i => nth claim.2.2.1.1 (w + i)) w) fun ⟨same, other⟩ =>
        invalid ((of_decide_eq_true passes).symm.trans
          (product_wires w _ _ values _ (nth message) same other).symm)
    rw [← Set.ncard_coe_finset] at few
    simpa [passes, holds_next] using few
  · simp [passes]

/-- **The two true values pass the check and give a true claim at every coin**, where the claim is
true that they are said for. -/
theorem honest_values [DecidableEq F]
    (claim : (Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × (Fin (2 ^ w) → F) ×
      ((Fin (2 * w + 1) → F) × F × Unit) × Unit)
    (valid : Ended values w claim) (said : Nat → F)
    (first : said 0 = Cube.evaluate values (nth claim.2.2.1.1) w)
    (second : said 1 = Cube.evaluate values (fun i => nth claim.2.2.1.1 (w + i)) w) :
    Below.check w (gatesOf w claim.1, nth claim.2.1, (nth claim.2.2.1.1, claim.2.2.1.2.1, ()), ())
        said = true ∧
      ∀ coin, Holds values w (fun j => plus (2 ^ w) (weights w (inputs_at w (nth claim.2.2.1.1) 0))
        (scaled (2 ^ w) (weights w (inputs_at w (nth claim.2.2.1.1) 1)) coin) j,
        said 0 + coin * said 1, ()) :=
  ⟨decide_eq_true ((product_wires w _ _ values _ _ first second).symm.trans valid.symm),
    fun coin => (holds_next values w _ coin _).mpr (by rw [first, second])⟩

end

end QuodSchemes.SumCheck.Author.Circuits
