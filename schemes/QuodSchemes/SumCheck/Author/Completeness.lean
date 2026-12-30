module

public import QuodSchemes.SumCheck.Author.Layers
public import QuodSchemes.SumCheck.SpokenRules

/-!
# The provers of sum-check and of a tree of products pass

The steps of each protocol pass at a claim that is so, by the functions of the text over a field: of
sum-check by the table with the variables before at the point (`honest_round`), of the tree by the
layers that its prover computes (`layers_eq`). No interpretation and no description stands here.
-/

namespace QuodSchemes.SumCheck.Author

open QuodSchemes.SumCheckRules
open QuodLibrary.Arithmetic (nth)

public section

variable {F : Type} [Field F] [DecidableEq F]

/-- **Sum-check passes at a true claim.** The value that is left is that of the table at the point
of the coins, where the prover holds what is left of the table there. -/
theorem sumCheck_passes (d n : Nat) (table : Nat → Nat → F) :
    SumCheck.Passes d n (total d (2 ^ n) table) table fun last rows =>
      last.2.1 = product d n table (nth last.1) ∧ rows = folded table (nth last.1) n :=
  ⟨fun i claim rows => Kept d n table i claim ∧ rows = folded table (nth claim.1) i,
    ⟨(total_eq d _ table).trans (sumAt_zero _ _ _ _).symm, rfl⟩,
    fun i below claim _ ⟨valid, same⟩ =>
      have honest := honest_round d n table below (2 ^ (n - i - 1)) claim valid
      same ▸ ⟨(honest 0).1, fun coin => (honest coin).2⟩,
    fun last _ ⟨valid, same⟩ =>
      ⟨(valid.trans (sumAt_last _ _ _ n)).trans (product_eq d n table (nth last.1)).symm, same⟩⟩

/-- **`Sum` passes at a claim that the text relates.** -/
theorem sum_passes (d n : Nat) (claim : (Fin (2 ^ n) → Fin d → F) × F × Unit)
    (related : Adds d n (nth fun j => nth (claim.1 j), claim.2.1, ()) () = true) :
    Sum.Passes d n claim () := by
  rw [Sum.Passes, ← of_decide_eq_true related]
  exact (sumCheck_passes d n _).mono fun _ _ held => decide_eq_true held.1.symm

/-- **A layer passes at a true claim on it**, and what is left is a true claim on the next. -/
theorem layer_passes (next : Nat → F) (i : Nat) (claim : (Fin i → F) × F × Unit)
    (valid : claim.2.1 = Cube.evaluate (Cube.above next i) (nth claim.1) i) :
    Layer.Passes i claim next fun last _ =>
      last.2.1 = Cube.evaluate next (nth last.1) (i + 1) := by
  rw [Layer.Passes, valid, ← total_layerTable]
  refine (sumCheck_passes 3 i (layerTable next i (nth claim.1))).mono ?_
  rintro last _ ⟨valid, rfl⟩
  have ⟨low, high⟩ := left_values next i (nth claim.1) (nth last.1)
  rw [Join.Passes, low, high]
  exact ⟨(honest_join next i (claim.1, last, ()) valid 0).1,
    fun coin => (honest_join next i (claim.1, last, ()) valid coin).2⟩

/-- **`Product` passes at a claim that the text relates**, by the claims on the layers. -/
theorem product_passes (n : Nat) (claim : (Fin (2 ^ n) → F) × F × Unit)
    (related : Multiplies n (nth claim.1, claim.2.1, ()) () = true) : Product.Passes n claim () :=
  ⟨OnLayer (nth claim.1) n, (onLayer_zero n claim _).mpr related,
    fun i below state known => by
      rw [layers_eq _ below]
      exact layer_passes _ i state (known.trans (by rw [above_layer _ below])),
    fun last known => decide_eq_true
      ((evaluate_eq n _ _).trans ((by rw [layer_last] : _ = _).trans known.symm))⟩

end

end QuodSchemes.SumCheck.Author
