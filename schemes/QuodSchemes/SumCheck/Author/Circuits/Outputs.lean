module

public import QuodSchemes.SumCheck.Author.Circuits.Layers

/-!
# The outputs of a circuit at a point of coins

While the verifier draws the coordinates of a point, the outputs of a claim and those that the
circuit computes are the same at every row that is left, each with the variables before at the coins
(`KeptAt`). At the start this is the relation of the text (`keptAt_zero`), and at the end it is the
claim on the value of the outputs at the point (`keptAt_last`). A coin keeps a difference for all
but one of its values (`keptAt_few`). No interpretation and no description stands here.
-/

namespace QuodSchemes.SumCheck.Author.Circuits

open Demonstrandum.Unsized QuodSchemes.SumCheckRules
open QuodLibrary.Arithmetic (nth)
open Finset (range)

@[expose] public section

/-- Whether two lists are the same. -/
theorem agree_iff {F : Type} [DecidableEq F] (m : Nat) (xs ys : Nat → F) :
    agree m xs ys = true ↔ ∀ j, j < m → xs j = ys j := by
  rw [agree, stateAt_eq (fun count => decide (∀ j, j < count → xs j = ys j)) (by simp)
    (fun done => decide_eq_decide.mpr (by
      simp only [Prod.mk.injEq, decide_eq_true_eq, and_true]
      exact ⟨fun all => ⟨fun j below => all j (Nat.lt_succ_of_lt below),
          all done (Nat.lt_succ_self done)⟩,
        fun ⟨before, last⟩ j below =>
          (Nat.lt_succ_iff_lt_or_eq.mp below).elim (before j) fun same => same ▸ last⟩)) m,
    decide_eq_true_iff]

variable {F : Type} [Field F]

/-- A column after one more variable, at a point with one coin more. -/
theorem foldedColumn_next (column : Nat → F) {i : Nat} (spot : Fin i → F) (coin : F) :
    Cube.foldedColumn column
        (nth fun j : Fin (i + 1) => if (j : Nat) < i then nth spot j else coin) (i + 1) =
      Cube.foldedColumn column (Function.update (nth spot) i coin) (i + 1) :=
  Cube.foldedColumn_congr column (i + 1) fun place below => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp below with earlier | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt earlier)]
      simp [nth, earlier, Nat.lt_succ_of_lt earlier]
    · simp [nth]

/-- A claim of `Circuit`: the layers, the inputs and the outputs. -/
abbrev CircuitClaim (F : Type) (w n : Nat) : Type :=
  Layers F w n × (Fin (2 ^ w) → F) × (Fin (2 ^ w) → F) × Unit

variable (w n : Nat)

/-- **The relation of `Circuit` in the text is the one in a reader's words.** -/
theorem computes_iff [DecidableEq F] (claim : CircuitClaim F w n) (known : Unit) :
    Computes w n (layersOf w n claim.1, nth claim.2.1, nth claim.2.2.1, ()) () = true ↔
      Circuit.Related w n claim known := by
  rw [Computes, agree_iff, Circuit.Related, outputs]
  constructor
  · intro same
    funext j
    exact ((through_fold w n claim.1 claim.2.1 n le_rfl j).symm.trans (same j j.isLt)).trans
      (by simp [nth])
  · intro same j below
    exact ((through_fold w n claim.1 claim.2.1 n le_rfl ⟨j, below⟩).trans
      (congrFun same ⟨j, below⟩)).trans (by simp [nth, below])

/-- How far an output of the claim is from the one that the circuit computes. -/
def apart (claim : CircuitClaim F w n) (place : Nat) : F :=
  nth claim.2.2.1 place - through w n (layersOf w n claim.1) (nth claim.2.1) place

/-- **What is kept after `i` coins**: the outputs of the claim and those that the circuit computes,
each with its first `i` variables at the coins, are the same at every row that is left. -/
def KeptAt (claim : CircuitClaim F w n) (i : Nat) (spot : Fin i → F) : Prop :=
  ∀ row, row < 2 ^ (w - i) → Cube.foldedColumn (apart w n claim) (nth spot) i row = 0

/-- **At the start it is the relation of the text.** -/
theorem keptAt_zero [DecidableEq F] (claim : CircuitClaim F w n) (spot : Fin 0 → F) :
    KeptAt w n claim 0 spot ↔
      Computes w n (layersOf w n claim.1, nth claim.2.1, nth claim.2.2.1, ()) () = true := by
  rw [Computes, agree_iff]
  constructor
  · intro kept j below
    have zero : nth claim.2.2.1 j - through w n (layersOf w n claim.1) (nth claim.2.1) j = 0 :=
      kept j below
    exact (sub_eq_zero.mp zero).symm
  · intro same row below
    show nth claim.2.2.1 row - through w n (layersOf w n claim.1) (nth claim.2.1) row = 0
    exact sub_eq_zero.mpr (same row below).symm

/-- **At the end it is the claim on the value at the point**, at which the protocol of the layers is
called. -/
theorem keptAt_last [DecidableEq F] (claim : CircuitClaim F w n) (last : Fin w → F) :
    KeptAt w n claim w last ↔
      ComputesAt w n (layersOf w n claim.1, nth claim.2.1, nth last,
        evaluate w (nth claim.2.2.1) (nth last), ()) () = true := by
  have only : KeptAt w n claim w last ↔ Cube.evaluate (apart w n claim) (nth last) w = 0 := by
    rw [KeptAt, Nat.sub_self, ← Cube.foldedColumn_last]
    exact ⟨fun kept => kept 0 (by simp), fun kept row below => by
      rw [Nat.lt_one_iff.mp below]
      exact kept⟩
  rw [only, ComputesAt, decide_eq_true_iff, evaluate_eq, evaluate_eq,
    show apart w n claim = fun j => nth claim.2.2.1 j -
      through w n (layersOf w n claim.1) (nth claim.2.1) j from rfl, Cube.evaluate_sub, sub_eq_zero]
  exact eq_comm

/-- **A coin keeps a difference for all but one of its values.** -/
theorem keptAt_few [Finite F] (claim : CircuitClaim F w n) {i : Nat} (inside : i < w)
    (spot : Fin i → F) (differ : ¬ KeptAt w n claim i spot) :
    {coin : F | KeptAt w n claim (i + 1)
      (fun j : Fin (i + 1) => if (j : Nat) < i then nth spot j else coin)}.ncard ≤ 1 := by
  classical
  let _ : Fintype F := .ofFinite F
  have ⟨row, below, differs⟩ : ∃ row, row < 2 ^ (w - i - 1 + 1) ∧
      Cube.foldedColumn (apart w n claim) (nth spot) i row ≠ 0 := by
    by_contra none
    exact differ fun row below => by
      by_contra differs
      exact none ⟨row, by rwa [show w - i - 1 + 1 = w - i by omega], differs⟩
  have few := Cube.fold_rows_few (apart w n claim) (nth spot) i (w - i - 1) ⟨row, below, differs⟩
  rw [← Set.ncard_coe_finset] at few
  refine (Set.ncard_le_ncard (fun coin kept => ?_) (Finset.finite_toSet _)).trans few
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun row below => ?_⟩)
  rw [← foldedColumn_next]
  exact kept row (by rw [show w - (i + 1) = w - i - 1 by omega]; exact below)

/-- **Where the outputs are those of the circuit, nothing is left of their difference** at any
point. -/
theorem keptAt_of_computes [DecidableEq F] (claim : CircuitClaim F w n)
    (related : Computes w n (layersOf w n claim.1, nth claim.2.1, nth claim.2.2.1, ()) () = true)
    (last : Fin w → F) : KeptAt w n claim w last := by
  have zero := (keptAt_zero w n claim fun j => j.elim0).mpr related
  rw [KeptAt, Nat.sub_self]
  intro row below
  rw [Nat.lt_one_iff.mp below, Cube.foldedColumn_eq]
  refine Finset.sum_eq_zero fun j inside => ?_
  rw [Nat.zero_mul, Nat.zero_add, show apart w n claim j = 0 from
    zero j (Finset.mem_range.mp inside), mul_zero]

end

end QuodSchemes.SumCheck.Author.Circuits
