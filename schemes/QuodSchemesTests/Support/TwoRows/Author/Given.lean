module

public import QuodSchemesTests.Support.TwoRows.Author.Relations
public import QuodSchemesTests.Support.TwoRows.SpokenRecords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# What an author gives for the scheme of two rows

All that is not printed of `two_rows.quod` is here: that the relation of the text is the one in a
reader's words, that the sum of a row goes through the sum of two rows at a point, and that of two
sums with another total than the right ones at most one point takes both for right.
-/

namespace QuodSchemesTests.Support.TwoRows.Author

open Demonstrandum.Unsized QuodLibrary QuodLibrary.Arithmetic QuodLibrary.PrimeGroup
open QuodSchemesTests.Support.TwoRowsRules

public section

/-! ## The sum of a row -/

section

variable {G : Type} [AddCommGroup G]

theorem added_eq (n : Nat) (row : G × (Nat → G) × Unit) :
    added n row = row.1 + ∑ place ∈ Finset.range n, row.2.1 place := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n before =>
    rw [Finset.sum_range_succ, ← add_assoc, ← before]
    rfl

/-- The function of the text is the sum of the row. -/
theorem added_total {n : Nat} (row : G × (Fin n → G) × Unit) :
    added n (row.1, nth row.2.1, ()) = total row := by
  rw [added_eq, Finset.sum_range, total]
  exact congrArg _ (Finset.sum_congr rfl fun place _ => dite_eq_left place.isLt)

/-- The relation of the text is the one in a reader's words. -/
theorem totals_iff [DecidableEq G] (n : Nat)
    (claim : G × (G × (Fin n → G) × Unit) × (G × (Fin n → G) × Unit) × Unit) (known : Unit) :
    Totals n (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()),
        (claim.2.2.1.1, nth claim.2.2.1.2.1, ()), ()) () = true ↔ Rows.Related n claim known := by
  rw [Totals, decide_eq_true_iff, added_total, added_total, Rows.Related]

/-- The sum of a row goes through the sum of two rows at a point. -/
theorem added_folded {F : Type} [Ring F] [Module F G] (n : Nat) (xs ys : G × (Nat → G) × Unit)
    (point : F) : added n (folded n xs ys point) = added n xs + point • added n ys := by
  simp only [added_eq, folded, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
  abel

end

/-! ## The two goals -/

/-- **One point at the most**: two elements with another total than the sums of two rows are at one
point alone such that the one and the multiple of the other have the sum of the two rows there. -/
theorem one_point {F G : Type} [Field F] [AddCommGroup G] [Module F G] {left right first second : G}
    (other : left + right ≠ first + second) {one another : F}
    (here : left + one • right = first + one • second)
    (there : left + another • right = first + another • second) : one = another := by
  by_contra differ
  have same : right = second := by
    have times : (one - another) • (right - second) = 0 := by
      linear_combination (norm := module) here - there
    exact sub_eq_zero.mp ((smul_eq_zero.mp times).resolve_left (sub_ne_zero.mpr differ))
  subst same
  exact other (congrArg (· + right) (add_right_cancel here))

/-- An element of the group that is not zero, the residue of a power of two. -/
private def nonzero : PrimeGroup.Element Rows.modulus Primes.mersenne :=
  ⟨34359770408, by decide, (power_eq _ _ _).symm.trans (by decide +kernel)⟩

/-- `Rows`, with a chance of one over the order at the coin. -/
noncomputable def Rows.soundness (n : Nat) :
    Rows.Soundness Rows.modulus Primes.mersenne n (Rows.Related n) 1 where
  same := totals_iff n
  unrelated := ⟨(nonzero, (0, fun _ => 0, ()), (0, fun _ => 0, ()), ()), fun _ related =>
    absurd (related.symm.trans (by simp [total])) (by decide : nonzero ≠ 0)⟩
  proof {_ _ I _ _ _ _ _ _} answers :=
    Sums.sound answers n (valid := fun claim other => Totals (G := GroupElement I) n
        (other.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
          ()) () = true) fun claim =>
      Folded.sound_few answers n fun other message invalid =>
        (Set.ncard_le_one (Set.toFinite _)).mpr fun one ⟨passes, held⟩ two ⟨_, holds⟩ => by
          have said := of_decide_eq_true passes
          have here := of_decide_eq_true held
          have there := of_decide_eq_true holds
          rw [added_folded] at here there
          refine add_left_cancel (one_point (fun same => invalid ?_) here.symm there.symm)
          exact decide_eq_true (same.symm.trans said)

/-- `Rows`: where the relation holds each check is true, whatever both sides draw. -/
theorem Rows.completeness (n : Nat) :
    Rows.Completeness Rows.modulus Primes.mersenne n (Rows.Related n) where
  same := totals_iff n
  related := ⟨(0, (0, fun _ => 0, ()), (0, fun _ => 0, ()), ()), (), by simp [Rows.Related, total]⟩
  proof {_ _ I _ _ _ _ _} answers _ related :=
    Sums.Passes.spoken answers fun own => ⟨related, fun coin =>
      decide_eq_true (added_folded (F := Scalar I) n _ _ (own + coin))⟩

end

end QuodSchemesTests.Support.TwoRows.Author
