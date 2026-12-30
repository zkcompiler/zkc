module

public import QuodSchemes.SumCheck.Author.Cube
public import QuodSchemes.SumCheck.Author.Rounds

/-!
# The functions of a tree of products over a field

A layer of the tree has at each place a product of inputs (`layer`), and is the products of the two
halves of the next layer (`above_layer`). A claim on a layer is true where its value is that of the
layer at its place (`OnLayer`). Sum-check brings it down to the values of the two halves of the next
layer at a point (`Ended`), and the coin that joins two false values to a true claim is one at most
(`one_coin`). The prover of the text computes these layers (`layers_eq`) and holds the values of the
two halves where sum-check ends (`left_values`). No interpretation and no description stands here.
-/

namespace QuodSchemes.SumCheck.Author

open Demonstrandum.Unsized QuodSchemes.SumCheckRules
open QuodLibrary.Arithmetic (nth)
open Finset (range)

@[expose] public section

variable {F : Type} [Field F]

/-! ## The functions of the text -/

theorem weights_eq (place : Nat → F) (m : Nat) : weights m place = Cube.weights place m :=
  stateAt_eq _ (by funext j; simp [Cube.weights])
    (fun done => by funext j; simp [Cube.weights, scaled]) m

theorem weight_eq (m : Nat) (place point : Nat → F) : weight m place point =
    ∏ i ∈ range m, (place i * point i + (1 - place i) * (1 - point i)) := by
  simp [weight, stateAt_mul]

theorem evaluate_eq (n : Nat) (column point : Nat → F) :
    evaluate n column point = Cube.evaluate column point n := by
  simp [evaluate, stateAt_add, weights_eq, Cube.evaluate]

theorem multiplied_eq (m : Nat) (xs : Nat → F) : multiplied m xs = ∏ j ∈ range m, xs j := by
  simp [multiplied, stateAt_mul]

/-- **The relation of the text is the one in a reader's words.** -/
theorem multiplies_iff [DecidableEq F] (n : Nat) (claim : (Fin (2 ^ n) → F) × F × Unit)
    (known : Unit) :
    Multiplies n (nth claim.1, claim.2.1, ()) known = true ↔ Tree.Related n claim known := by
  rw [Multiplies, decide_eq_true_iff, multiplied_eq, Finset.prod_range, Tree.Related]
  exact Eq.congr_left (Finset.prod_congr rfl fun input _ => by simp [nth])

/-! ## The layers -/

section

variable (inputs : Nat → F) {n : Nat}

/-- **The values of a layer** of the tree over these inputs: each is the product of the inputs whose
places end with its own. -/
def layer (n i : Nat) : Nat → F :=
  fun j => ∏ r ∈ range (2 ^ (n - i)), inputs (r * 2 ^ i + j)

/-- **Each layer is the products of the two halves of the next.** -/
theorem above_layer {i : Nat} (below : i < n) :
    Cube.above (layer inputs n (i + 1)) i = layer inputs n i := by
  funext j
  rw [layer, ← Nat.sub_one_add_one (Nat.sub_ne_zero_of_lt below), pow_succ,
    show ∀ (f : Nat → F) m, ∏ r ∈ range (m * 2), f r = ∏ r ∈ range m, (f (r * 2) * f (r * 2 + 1))
      from fun f m => sum_range_pairs (M := Additive F) f m, Finset.prod_mul_distrib]
  simp only [Cube.above, layer, Nat.sub_sub, pow_succ]
  congr 1 <;> refine Finset.prod_congr rfl fun r _ => congrArg inputs (by ring)

/-- The last layer is the inputs. -/
theorem layer_last (n : Nat) : layer inputs n n = inputs := by
  funext j
  simp [layer]

/-- **A claim on a layer is true** where its value is that of the layer's values at its place. -/
def OnLayer (n i : Nat) (claim : (Fin i → F) × F × Unit) : Prop :=
  claim.2.1 = Cube.evaluate (layer inputs n i) (nth claim.1) i

/-- The layers of the text, the last one first. -/
theorem stacked_eq : ∀ {m : Nat}, m ≤ n → stacked n inputs m = layer inputs n (n - m)
  | 0, _ => (layer_last inputs n).symm
  | m + 1, below => by
    have before := stacked_eq (Nat.le_of_succ_le below)
    have next : n - m = n - m - 1 + 1 := (Nat.sub_one_add_one (Nat.sub_ne_zero_of_lt below)).symm
    rw [Nat.sub_add_eq, ← above_layer inputs (Nat.sub_one_lt_of_le (Nat.sub_pos_of_lt below)
      (Nat.sub_le n m)), ← next, ← before]
    funext j
    simp [stacked, stateAt, SumCheckRules.above, Cube.above]

/-- **The layers that the prover of the text computes** are the products of the inputs. -/
theorem layers_eq {i : Nat} (below : i < n) : layers n inputs i = layer inputs n (i + 1) := by
  have kept : ∀ stack : Nat → Nat → F, ∀ done,
      stateAt (fun i s => same i (n - i - 1 + 1) s) stack done = stack := fun stack =>
    stateAt_eq _ rfl fun _ => rfl
  rw [layers, kept, stacked_eq inputs (by omega), show n - (n - i - 1) = i + 1 by omega]

end

/-- **A true claim on the first layer is the relation of the text**: the output is the product of
the inputs. -/
theorem onLayer_zero [DecidableEq F] (n : Nat) (claim : (Fin (2 ^ n) → F) × F × Unit)
    (place : Fin 0 → F) : OnLayer (nth claim.1) n 0 (place, claim.2.1, ()) ↔
      Multiplies n (nth claim.1, claim.2.1, ()) () = true := by
  simp [OnLayer, Multiplies, multiplied_eq, Cube.evaluate, Cube.weights, layer, eq_comm]

/-! ## One layer, over any values of the next -/

variable (next : Nat → F) (i : Nat)

/-- The table whose sum is a value of the layer above, as the prover of the text makes it. -/
def layerTable (place : Nat → F) : Nat → Nat → F :=
  columns (2 ^ i) (weights i place) fun half j => next (half * 2 ^ i + j)

theorem layerTable_rows (place : Nat → F) :
    Cube.LayerTable (layerTable next i place) place next i :=
  ⟨congrFun (weights_eq place i), fun j => congrArg next (by simp),
    fun j => congrArg next (by simp)⟩

/-- **A claim on the layer above is the sum of the table.** -/
theorem total_layerTable (place : Nat → F) : total 3 (2 ^ i) (layerTable next i place) =
    Cube.evaluate (Cube.above next i) place i :=
  (total_eq 3 _ _).trans ((sumAt_zero _ _ place _).symm.trans
    (Cube.sumAt_layer (layerTable_rows next i place) place))

/-- Its product at a point: the weight of the point times the values of the two halves there. -/
theorem product_layerTable (place point : Nat → F) : product 3 i (layerTable next i place) point =
    weight i place point * Cube.evaluate next point i *
      Cube.evaluate (fun j => next (2 ^ i + j)) point i := by
  rw [product_eq, ← sumAt_last, Cube.sumAt_layer_last (layerTable_rows next i _), weight_eq]

/-- What the prover is left with after the sum-check of a layer: the values of the two halves of the
next layer at the point. -/
theorem left_values (place point : Nat → F) :
    folded (layerTable next i place) point i 0 1 = Cube.evaluate next point i ∧
      folded (layerTable next i place) point i 0 2 =
        Cube.evaluate (fun j => next (2 ^ i + j)) point i := by
  have rows := layerTable_rows next i place
  constructor <;> rw [Cube.folded_column, Cube.foldedColumn_last]
  · rw [funext rows.low]
  · rw [funext rows.high]

/-- The next layer at a point with one coordinate more, which a coin gives. -/
theorem evaluate_next (point : Fin i → F) (coin : F) :
    Cube.evaluate next (nth fun j : Fin (i + 1) => if j < i then nth point j else coin) (i + 1) =
      Cube.evaluate next (nth point) i +
        coin * (Cube.evaluate (fun j => next (2 ^ i + j)) (nth point) i -
          Cube.evaluate next (nth point) i) := by
  have before : ∀ column, Cube.evaluate column
      (nth fun j : Fin (i + 1) => if j < i then nth point j else coin) i =
        Cube.evaluate column (nth point) i := fun column => by
    rw [Cube.evaluate, Cube.weights_congr i fun k below => ?_, Cube.evaluate]
    simp [nth, below, Nat.lt_succ_of_lt below]
  rw [Cube.evaluate_succ, before, before]
  simp [nth]

/-- What a claim says where the sum-check of a layer ends. -/
def Ended (claim : (Fin i → F) × ((Fin i → F) × F × Unit) × Unit) : Prop :=
  claim.2.1.2.1 = product 3 i (layerTable next i (nth claim.1)) (nth claim.2.1.1)

variable [DecidableEq F]

/-- **No more than one coin joins two values to a true claim** on the next layer, where the claim is
false that they are said for. -/
theorem one_coin [Finite F] (claim : (Fin i → F) × ((Fin i → F) × F × Unit) × Unit)
    (low high : F) (invalid : ¬ Ended next i claim) :
    {coin : F | layered i (nth claim.1) (nth claim.2.1.1) low high claim.2.1.2.1 = true ∧
      low + coin * (high - low) = Cube.evaluate next
        (nth fun j : Fin (i + 1) => if j < i then nth claim.2.1.1 j else coin) (i + 1)}.ncard ≤
      1 := by
  let _ : Fintype F := .ofFinite F
  by_cases passes : layered i (nth claim.1) (nth claim.2.1.1) low high claim.2.1.2.1 = true
  · have few := Cube.join_few low high (Cube.evaluate next (nth claim.2.1.1) i)
      (Cube.evaluate (fun j => next (2 ^ i + j)) (nth claim.2.1.1) i) fun ⟨same, other⟩ =>
        invalid ((of_decide_eq_true (same ▸ other ▸ passes)).symm.trans
          (product_layerTable next i _ _).symm)
    rw [← Set.ncard_coe_finset] at few
    simpa [passes, evaluate_next] using few
  · simp [passes]

/-- **True values join to a true claim at every coin**, where the claim is true that they are said
for. -/
theorem honest_join (claim : (Fin i → F) × ((Fin i → F) × F × Unit) × Unit)
    (valid : Ended next i claim) (coin : F) :
    layered i (nth claim.1) (nth claim.2.1.1) (Cube.evaluate next (nth claim.2.1.1) i)
        (Cube.evaluate (fun j => next (2 ^ i + j)) (nth claim.2.1.1) i) claim.2.1.2.1 = true ∧
      Cube.evaluate next (nth claim.2.1.1) i +
          coin * (Cube.evaluate (fun j => next (2 ^ i + j)) (nth claim.2.1.1) i -
            Cube.evaluate next (nth claim.2.1.1) i) =
        Cube.evaluate next
          (nth fun j : Fin (i + 1) => if j < i then nth claim.2.1.1 j else coin) (i + 1) :=
  ⟨decide_eq_true ((product_layerTable next i _ _).symm.trans (Eq.symm valid)),
    (evaluate_next next i _ coin).symm⟩

end

end QuodSchemes.SumCheck.Author
