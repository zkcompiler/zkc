module

import QuodSchemes.OpenedEntry.Instance
import QuodSchemes.OpenedEntry.Soundness
import DemonstrandumTests.Support.KernelRfl

/-! The controls of the opened entry. The statement of its goal of soundness at its assembly is
the scheme's (`QuodSchemes.OpenedEntry.Soundness.sound_holds`), and the admission and the
coverage there are its installation's; here the kernel decides them again, and the scheme's
verifier at its deployment is the verifier in hand, as its instance has it.

A deployment admits the scheme only where it commits to the scheme's kind, once: over the line
alone, with no use, and with the tree twice, the scheme is not admitted (`refused`).

The bound of the record is not slack: a player that commits the vector of zeros has the false
claim accepted at the ideal interaction exactly where the natural drawn is zero, which is one in
the size at all two positions, the error of the record at a block. A true claim is accepted with
the vector of zeros at every natural drawn, so the record holds only through the relation, which
the vector of zeros is in with a true claim and a vector with an entry other than zero is not.

The position asked is computed from both coins: at the vector of ten, twenty, thirty and forty
and the positions one and two, the false claim is accepted exactly at the natural forty, the
entry at their sum, three, which neither position gives alone; the core's sum and split of
positions at the library are their laws there.

The goal's error cannot leave out the loss of the tree's hash: at the budget zero, the error of the
deployed route is above the guess alone, so a goal whose error is the guess is not stated by the
scheme's routes. It is not the least that they state: at the budget zero the error of the route is
below the goal's (`slack`), and at no line and `edge` queries of the tree's hash the error of the
route is below one and the goal's is above one (`slack_edge`).

The goal's error is at most 2 ^ -60 at 2 ^ 64 lines and 2 ^ 64 queries of the tree's hash, and the
same formula at a digest of one byte or at a natural drawn below 256 is above one at budgets within
these.
-/

namespace QuodSchemesTests.OpenedEntry.Soundness

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp
open QuodLibrary.Transport (committedDeployment lineDeployment)
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry (L)

attribute [local instance] Stage.coins

-- The statement at the scheme's assembly, and the kernel's decision of admission and coverage.
example : statement request ⟨0, by decide⟩ := Soundness.sound_holds
example : scheme.admitted vocabulary overLine = true ∧
    model.covers overLine scheme ⟨0, by decide⟩ = true := by
  decide +kernel
-- The scheme's verifier at its deployment is the verifier in hand.
example : scheme.verifier vocabulary overLine = some verifierCode := programs.generated

/-- **The scheme is admitted only where the deployment commits to its kind, once**: not over the
line alone, not with no use, and not with the tree twice. -/
theorem refused :
    (lineDeployment purpose 0 slot 3 :: [[], uses ++ uses].map fun uses =>
      committedDeployment vocabulary (committingUses runs uses) purpose 0 slot 3).map
        (scheme.admitted vocabulary) = [false, false, false] := by
  decide +kernel

/-! ## The player that commits zeros -/

/-- The vector of zeros as a payload of the kind. -/
noncomputable def zeros : PayloadOf L entriesLabel := zeroVector (I := L)

/-- The answer at each position of the vector of zeros is zero. -/
theorem zeros_answer (place : Fin length) :
    answerNat (L.read entriesLabel zeros (positionAt place)) = 0 := rfl

/-- **The record's error is attained**: at all two positions, the vector of zeros has the false
claim accepted at the ideal interaction with one in the size over the natural drawn. -/
example (first second : Fin length) :
    Pr{let drawn ← $ᵗ (CoinOf L targetCoin)}[
      ((idealNames L 0).acceptance.ideal (fun _ => Unit) L.read).accepts
        ([], false) (openedView first second drawn, [⟨entriesLabel, ((), zeros)⟩]) ()] =
      1 / (size : ENNReal) := by
  have event : ∀ drawn : CoinOf L targetCoin,
      ((idealNames L 0).acceptance.ideal (fun _ => Unit) L.read).accepts
          ([], false) (openedView first second drawn, [⟨entriesLabel, ((), zeros)⟩]) () ↔
        drawn = (⟨0, by decide⟩ : Fin size) := fun drawn => by
    refine (ideal_accepts_iff L.read 0 ([], false) ((), zeros) first second drawn).trans ?_
    rw [zeros_answer]
    refine (passes_iff 0 drawn false).trans ⟨fun passed => ?_, fun drawnZero => ?_⟩
    · rcases passed with guessed | ⟨claimed, _⟩
      · exact Fin.ext guessed.symm
      · cases claimed
    · exact .inl (congrArg Fin.val drawnZero).symm
  refine (prEvent_congr_of_support _ _ _ fun drawn _ => event drawn).trans ?_
  exact (SampleableType.prEvent_uniformSample_eq_singleton_natCard
    (α := CoinOf L targetCoin) _).trans (by
      show ((Nat.card (Fin size) : Nat) : ENNReal)⁻¹ = 1 / (size : ENNReal)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, one_div])

/-! ## Controls -/

-- A true claim is accepted with the vector of zeros at every natural drawn: the record holds
-- there only through the relation.
example (first second : Fin length) (drawn : Fin size) :
    ((idealNames L 0).acceptance.ideal (fun _ => Unit) L.read).accepts
      ([], true) (openedView first second drawn, [⟨entriesLabel, ((), zeros)⟩]) () :=
  (ideal_accepts_iff L.read 0 ([], true) ((), zeros) first second drawn).mpr
    ((passes_iff _ _ _).mpr (.inr ⟨rfl, zeros_answer _⟩))

-- The claims with a witness: a true claim, at any tag, and no false claim. The vector of zeros is
-- a witness of a true claim, and a vector with one entry other than zero is not.
example (tag : List UInt8) : Soundness.valid (tag, true) ∧ ¬ Soundness.valid (tag, false) :=
  ⟨valid_true tag, fun ⟨witness, related⟩ =>
    absurd ((relates_iff false witness).mp related).1 (by decide)⟩
example : ¬ relates L Zero.linked [] [encode L.carrier .bool true, encode L.carrier witnessType
    (fun place => if place.val = 2 then (1 : Nat) else (0 : Nat))] :=
  fun related => absurd (((relates_iff true _).mp related).2 ⟨2, by decide⟩) (by simp [entryOf])

/-! ## The position computed from two coins -/

-- The core's sum and split at the library: one and two below four are three below eight, which
-- splits at four into no whole length and three; three and two are five, one length and one.
example : L.apply Core.boundedAdd.key ⟨[length, length], []⟩ [.nat 1, .nat 2] = .ok (.nat 3) :=
  L.apply_boundedAdd length length ⟨1, by decide⟩ ⟨2, by decide⟩
example : L.apply Core.boundedSplit.key ⟨[2, length], []⟩ [.nat 3] =
    .ok (.tuple [.nat 0, .nat 3]) :=
  (L.apply_boundedSplit 2 length ⟨3, by decide⟩).trans rfl
example : L.apply Core.boundedAdd.key ⟨[length, length], []⟩ [.nat 3, .nat 2] = .ok (.nat 5) :=
  L.apply_boundedAdd length length ⟨3, by decide⟩ ⟨2, by decide⟩
example : L.apply Core.boundedSplit.key ⟨[2, length], []⟩ [.nat 5] =
    .ok (.tuple [.nat 1, .nat 1]) :=
  (L.apply_boundedSplit 2 length ⟨5, by decide⟩).trans rfl

/-- The vector of ten, twenty, thirty and forty as a payload of the kind. -/
noncomputable def tens : PayloadOf L entriesLabel :=
  (fun place => 10 * (place.val + 1) : Fin length → Nat)

/-- The answer at each position is ten times the position and one. -/
theorem tens_answer (place : Fin length) :
    answerNat (L.read entriesLabel tens (positionAt place)) = 10 * (place.val + 1) := rfl

/-- **At the positions one and two, the false claim is accepted exactly at forty**, the entry at
their sum: neither position alone, whose entries are twenty and thirty, is asked. -/
theorem accepted_at_sum (drawn : Fin size) :
    ((idealNames L 0).acceptance.ideal (fun _ => Unit) L.read).accepts
        ([], false) (openedView ⟨1, by decide⟩ ⟨2, by decide⟩ drawn,
          [⟨entriesLabel, ((), tens)⟩]) () ↔ drawn.val = 40 := by
  refine (ideal_accepts_iff L.read 0 ([], false) ((), tens)
    ⟨1, by decide⟩ ⟨2, by decide⟩ drawn).trans ?_
  rw [tens_answer]
  refine (passes_iff _ drawn false).trans ⟨fun passed => ?_, fun forty => .inl forty.symm⟩
  rcases passed with guessed | ⟨claimed, _⟩
  · exact guessed.symm
  · cases claimed

example : ((idealNames L 0).acceptance.ideal (fun _ => Unit) L.read).accepts
    ([], false) (openedView ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨40, by decide⟩,
      [⟨entriesLabel, ((), tens)⟩]) () :=
  (accepted_at_sum _).mpr rfl
example : ¬ ((idealNames L 0).acceptance.ideal (fun _ => Unit) L.read).accepts
    ([], false) (openedView ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨20, by decide⟩,
      [⟨entriesLabel, ((), tens)⟩]) () :=
  fun accepted => absurd ((accepted_at_sum _).mp accepted) (by decide)
example : ¬ ((idealNames L 0).acceptance.ideal (fun _ => Unit) L.read).accepts
    ([], false) (openedView ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨30, by decide⟩,
      [⟨entriesLabel, ((), tens)⟩]) () :=
  fun accepted => absurd ((accepted_at_sum _).mp accepted) (by decide)

/-! ## The error -/

/-- The first term of the bound of the text's goal: the guess of the natural drawn. -/
def guess : Error :=
  match goal.error with
  | .add guess _ => guess
  | error => error

set_option exponentiation.threshold 400 in
-- The error of the guess alone at the budget zero: the four lines more than the player's, at one
-- in the size times the ratio of a block of three slots.
example : errorAt [] (fun _ => 0) [] guess =
    some (4 * (slotRatio slot ^ 3 * (1 / (size : ENNReal)))) := by
  rw [Soundness.blockRatio, Soundness.sizeValue]
  simp [-Nat.reducePow, guess, goal, Entry.goals, errorAt, ratioTerms, NatExpr.eval?]

open scoped Classical in
/-- **The goal's error cannot leave out the loss of the tree's hash**: at the budget zero, the error
of the deployed route is above the guess alone, so a goal whose error is the guess is not stated
by the scheme's routes. -/
example :
    ¬ (deployedFrom Stage.policy Soundness.names Soundness.wire Soundness.line
        Soundness.drawing Soundness.world ∅ Soundness.classes Soundness.valid Tree.tariff 1 3
        Soundness.entry Soundness.transfer Soundness.idealEvidence
        (Route.ofBounded Soundness.commitment_bounded)).error (fun _ => 0) [] ≤
      4 * (slotRatio slot ^ 3 * (1 / (size : ENNReal))) := by
  rw [Soundness.deployed_error, Soundness.blockRatio, Soundness.sizeValue, Soundness.digests]
  refine not_le.mpr ?_
  refine ENNReal.lt_add_right ?_ ?_
  · finiteness
  · simp

set_option exponentiation.threshold 400 in
open scoped Classical in
/-- **The goal's error is not the least that the routes state**: at the budget zero the error of the
deployed route is below the goal's. The goal counts six queries of the tree's hash more than are
asked, and the route three. -/
theorem slack :
    ∃ value, errorAt [] (fun _ => 0) [] goal.error = some value ∧
      (deployedFrom Stage.policy Soundness.names Soundness.wire Soundness.line
        Soundness.drawing Soundness.world ∅ Soundness.classes Soundness.valid Tree.tariff 1 3
        Soundness.entry Soundness.transfer Soundness.idealEvidence
        (Route.ofBounded Soundness.commitment_bounded)).error (fun _ => 0) [] < value := by
  refine ⟨_, Soundness.errorAt_goal _, ?_⟩
  rw [Soundness.deployed_error, Soundness.errorValue, Soundness.errorOf, Soundness.errorWith,
    Soundness.blockRatio, Soundness.sizeValue, Soundness.digests]
  refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

/-- A count of queries of the tree's hash between the root of a third of the number of digests less
six and that root less three. -/
def edge : Nat := 196462116142286827589391637123844718206

set_option exponentiation.threshold 400 in
open scoped Classical in
/-- **The goal's error is above one where the route's is below it**: at no line and `edge` queries
of the tree's hash. -/
theorem slack_edge (budget : Budget) (noLine : budget lineCharge = 0)
    (queries : budget hashCharge = edge) :
    (deployedFrom Stage.policy Soundness.names Soundness.wire Soundness.line
        Soundness.drawing Soundness.world ∅ Soundness.classes Soundness.valid Tree.tariff 1 3
        Soundness.entry Soundness.transfer Soundness.idealEvidence
        (Route.ofBounded Soundness.commitment_bounded)).error budget [] < 1 ∧
      ∃ value, errorAt [] budget [] goal.error = some value ∧ 1 < value := by
  refine ⟨?_, _, Soundness.errorAt_goal budget, ?_⟩
  · rw [Soundness.deployed_error, noLine, queries, Soundness.blockRatio, Soundness.sizeValue,
      Soundness.digests, edge]
    refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
  · rw [Soundness.errorValue, Soundness.errorOf, Soundness.errorWith, noLine, queries,
      Soundness.blockRatio, Soundness.sizeValue, Soundness.digests, edge]
    refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

-- The goal bounds something at real budgets: at 2 ^ 64 lines and 2 ^ 64 queries of the tree's
-- hash its error is at most 2 ^ -60.
example : ∃ value, errorAt []
    (fun charge => if charge = lineCharge ∨ charge = hashCharge then 2 ^ 64 else 0) []
      goal.error = some value ∧ value ≤ ((2 : ENNReal) ^ 60)⁻¹ :=
  Soundness.error_real _ (by decide +kernel) (by decide +kernel)
-- The same formula bounds nothing at a digest of one byte, at three queries of the tree's hash;
-- nor at a natural drawn below 256, at 2 ^ 64 lines. So the bound at real counts is of the bytes of
-- the digest and of the size. The bytes of a slot enter by the bias of a block alone.
example : 1 < Soundness.errorWith 32 1 (2 ^ 128) 0 3 ∧
    1 < Soundness.errorWith 32 32 256 (2 ^ 64) 0 := by
  constructor
  · rw [Soundness.errorWith]
    calc (1 : ENNReal)
        < ((3 : ℕ) + 6) * (3 * ((3 : ℕ) + 6) + (((0 : ℕ) : ENNReal) * 2 + 2)) *
            (((256 ^ 1 : ℕ) : ENNReal))⁻¹ := by
          refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
          norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
      _ ≤ _ := le_add_self
  · rw [Soundness.errorWith]
    have biased : (1 : ENNReal) ≤ slotRatio 32 ^ 3 := one_le_pow₀ (one_le_slotRatio 32)
    calc (1 : ENNReal)
        < (((2 ^ 64 : ℕ) : ENNReal) + 4) * (1 * (1 / ((256 : ℕ) : ENNReal))) := by
          refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
          norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
      _ ≤ (((2 ^ 64 : ℕ) : ENNReal) + 4) *
            (slotRatio 32 ^ 3 * (1 / ((256 : ℕ) : ENNReal))) := by
          gcongr
      _ ≤ _ := le_self_add

set_option exponentiation.threshold 400 in
-- Where the bound ends in lines: at the scheme's numbers, 2 ^ 129 lines and no query of the tree's
-- hash, it is above one.
example : 1 < Soundness.errorOf (2 ^ 129) 0 := by
  rw [Soundness.errorOf, Soundness.errorWith, Soundness.blockRatio, Soundness.digests,
    Soundness.sizeValue]
  refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

end QuodSchemesTests.OpenedEntry.Soundness
