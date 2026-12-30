module

public import QuodSchemes.SumCheck.Author.Circuits.Outputs
public import QuodSchemes.SumCheck.SpokenRules

/-!
# The provers of sum-check, of a tree of products and of a circuit pass

The steps of each protocol pass at a claim that is so, by the functions of the text over a field: of
sum-check by the table with the variables before at the point (`honest_round`), of the tree by the
layers that its prover computes (`layers_eq`), of a circuit by the values below each layer
(`Circuits.below_eq`). No interpretation and no description stands here.
-/

namespace QuodSchemes.SumCheck.Author

open QuodSchemes.SumCheckRules
open Demonstrandum.Unsized (listed)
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

open Circuits in
/-- **A layer of gates passes at a true claim on it**, and what is left is a true claim on the
values below. -/
theorem gates_passes (values : Nat → F) (w : Nat) (claim : GatesClaim F w)
    (valid : claim.2.1.2.1 =
      weighed (2 ^ w) (nth claim.2.1.1) (computed w (gatesOf w claim.1) values)) :
    Gates.Passes w claim values fun output _ => Holds values w output := by
  rw [Gates.Passes, valid, ← total_wires]
  refine (sumCheck_passes 3 (2 * w + 1)
    (wires w (gatesOf w claim.1) (nth claim.2.1.1) values)).mono ?_
  rintro last _ ⟨ended, -⟩
  exact honest_values values w (claim.1, claim.2.1.1, last, ()) ended _
    (by simp [listed, evaluate_left]) (by simp [listed, evaluate_right])

open Circuits in
/-- **`OutputAt` passes at a claim that the text relates**: the carried list of layers is the
claim's, and the carried claim holds of the values that the layers which are left compute. -/
theorem outputAt_passes (w n : Nat) (claim : CircuitAtClaim F w n)
    (related : ComputesAt w n
      (layersOf w n claim.1, nth claim.2.1, nth claim.2.2.1, claim.2.2.2.1, ()) () = true) :
    OutputAt.Passes w n claim () :=
  ⟨fun i state layers => layers = claim.1 ∧ Circuits.Kept w n claim i state layers,
    ⟨rfl, (kept_zero w n claim).mpr related⟩,
    fun i below state layers ⟨same, kept⟩ => by
      subst same
      rw [below_eq w n _ _ below]
      exact (gates_passes _ w _ ((kept_step w n claim below state _).mpr kept)).mono
        fun output _ held => ⟨carried_same w n i _ claim.1,
          (kept_next w n claim i _ output claim.1).mpr held⟩,
    fun last layers ⟨_, kept⟩ => (kept_last w n claim last layers _ _).mpr kept⟩

open Circuits in
/-- **`Output` passes at a claim that the text relates**: whatever point is drawn, the protocol of
the layers is called at a claim that is so. -/
theorem output_passes (w n : Nat) (claim : CircuitClaim F w n)
    (related : Computes w n (layersOf w n claim.1, nth claim.2.1, nth claim.2.2.1, ()) () = true) :
    Output.Passes w n claim () :=
  ⟨fun _ _ => True, trivial, fun _ _ _ _ _ => trivial, fun last _ => outputAt_passes w n _
    ((keptAt_last w n claim last).mp (keptAt_of_computes w n claim related last))⟩

end

end QuodSchemes.SumCheck.Author
