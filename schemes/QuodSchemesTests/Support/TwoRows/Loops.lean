module

import QuodSchemesTests.Support.TwoRows.Author.Given
import QuodSchemesTests.Support.TwoRows.Rules
import QuodSchemesTests.Support.TwoRows.SpokenRules

/-!
# The printed rules of a loop in a loop

`Repeated` of `two_rows.quod` samples a scalar, and then it calls `Scalars` in a loop and `Moved` in
a loop of its body. It is a protocol of no scheme, and its two rules are used here for the claim
that the sum of a row is zero. An author gives the invariant of each loop, that the sum of the row
in hand is zero, and for `Moved` the coins at which a row with another sum gets this one.
-/

namespace QuodSchemesTests.Support.TwoRows.Loops

open Quod Quod.Datum OracleSpec OracleComp Demonstrandum Demonstrandum.Source
open Demonstrandum.Unsized QuodLibrary QuodLibrary.PrimeGroup
open QuodSchemesTests.Support.TwoRows.Author QuodSchemesTests.Support.TwoRowsRules
open scoped ENNReal

/-- The sum of a row that a multiple of another one goes into, where the row has its places. -/
theorem total_folded {F G : Type} [Ring F] [AddCommGroup G] [Module F G] (n : Nat)
    (xs ys : G × (Nat → G) × Unit) (point : F) :
    total (n := n) ((folded n xs ys point).1, fun j => (folded n xs ys point).2.1 j, ()) =
      added n xs + point • added n ys := by
  rw [← added_folded, added_eq, Finset.sum_range, total]

/-! ## The roles that speak -/

section

variable {F G : Type} [Ring F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G]

/-- **The speaking roles pass**, whatever the prover samples and the verifier draws: a row whose sum
is zero goes to such rows. -/
theorem passes (n rounds times : Nat) (row : G × (Fin n → G) × Unit) (point : F)
    (zero : total row = 0) :
    Repeated.Passes n rounds times (row, point, ()) () fun both _ =>
      total both.1 = 0 ∧ total both.2.1 = 0 :=
  fun own => ⟨fun _ state _ => total state = 0, zero, fun _ _ state _ known =>
    ⟨trivial, fun _ state _ => total state = 0, known, fun _ _ state _ (known : total state = 0)
        coin => (total_folded n _ _ coin).trans (by
          rw [added_folded, added_total, known, smul_zero, smul_zero, add_zero, add_zero]),
      fun _ _ known => known⟩,
    fun _ _ known => ⟨known, known⟩⟩

/-- **The scalar that goes through is another one**: it is no invariant where a scalar of the field
is not zero. -/
theorem not_kept [Nontrivial F] (n : Nat) :
    ¬ ∀ own : F, Moved.Passes (G := G) n ((0, fun _ => 0, ()), 0, ()) own fun output _ =>
      output.2.1 = 0 :=
  fun kept => one_ne_zero (α := F) (by simpa using kept 1 1)

end

/-! ## Evidence -/

section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Scalar I)]
  [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)] [OfModule I]
  [Finite (Scalar I)] (answers : QueryImpl (Asks I) Id)
  [∀ type, SampleableType (CoinOf I type)]

/-- One scalar among all. -/
noncomputable abbrev one : ENNReal :=
  ((1 : Nat) : ENNReal) / (Nat.card (Scalar I) : ENNReal)

/-- A row with another sum than zero gets that one at one coin at the most, whatever is said. -/
noncomputable def moved (n : Nat) :
    Moved.Evidence answers n (fun claim => total claim.1 = 0) (fun output => total output.1 = 0)
      (one (I := I)) :=
  Moved.sound_few answers n fun claim message other =>
    (Set.ncard_le_one (Set.toFinite _)).mpr fun one here another there => by
      have first := (total_folded n _ _ one).symm.trans here
      have second := (total_folded n _ _ another).symm.trans there
      rw [added_total, added_total] at first second
      have times : (one - another) • total claim.1 = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel (first.trans second.symm)
      exact sub_eq_zero.mp ((smul_eq_zero.mp times).resolve_right other)

/-- **`Repeated` at the sum of a row**: where it is not zero both rows of the output have another
sum than zero, but for the coins that `moved` counts in a round. -/
noncomputable def repeated (n rounds times : Nat) :
    Repeated.Evidence answers n rounds times (fun claim => total claim.1 = 0)
      (fun output => total output.1 = 0) (one (I := I)) :=
  Repeated.sound answers n rounds times
    (keptLoop1 := fun _ state _ => total state = 0)
    (validScalars := fun _ state _ _ => total state = 0)
    (keptLoop2 := fun _ _ state _ => total state = 0)
    (validMoved := fun _ _ _ _ claim => total claim.1 = 0)
    (fun _ _ _ _ => Scalars.sound_few answers fun _ _ other =>
      (Set.ncard_le_one (Set.toFinite _)).mpr fun _ known => absurd known other)
    (fun _ _ _ _ _ _ => moved answers n)
    (fun _ _ _ _ _ _ known => known) (fun _ _ _ _ known => known)
    (fun _ _ _ _ known => known) fun _ _ known => known

end

end QuodSchemesTests.Support.TwoRows.Loops
