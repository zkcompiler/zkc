module

import QuodSchemes.OpenedEntry.Soundness
import DemonstrandumTests.Support.KernelRfl

/-! The controls of the opened entry. The statement of its goal of soundness at its assembly is
the scheme's (`QuodSchemes.OpenedEntry.Soundness.sound_holds`), and the admission and the
coverage there are its installation's; here the kernel decides them again, and the scheme's
verifier at the registry of the assembly is the verifier in hand.

Every registry whose readers read the scheme's deployment with the reader of commitments gives the
generated verifier and prover (`QuodSchemes.OpenedEntry.programs`). A registry admits the scheme
only through that reader: at the reader of the line alone, at a reader of commitments that serves no
unit, and at one that serves the tree under another name of its hash, the scheme is not admitted
(`refused`).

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
open QuodLibrary.Transport (lineReader commitmentReader)
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry (L)

attribute [local instance] Stage.coins

-- The statement at the scheme's assembly, and the kernel's decision of admission and coverage.
example : statement request ⟨0, by decide⟩ := Soundness.sound_holds
example : scheme.admitted vocabulary assembly.deployments = true ∧
    model.covers assembly.deployments scheme ⟨0, by decide⟩ = true := by
  decide +kernel
-- The scheme's verifier at the registry of the assembly is the verifier in hand.
example : scheme.verifier vocabulary assembly.deployments = some verifierCode :=
  (programs found).generated
-- So it is at a registry that is of no assembly of the scheme, with the reader of commitments alone
-- and one value of every primitive type, and with it the prover and the types of the games.
example : scheme.GeneratedProver vocabulary
    (.ofReaders [commitmentReader slot 3 served] fun _ => some 1) verifierCode proverCode
    ⟨.bool, .bytes, vector.eval [] [] []⟩ :=
  programs (by kernel_rfl)

/-- **The scheme is admitted only through the reader that its deployment names**: not at the reader
of the line alone, not where no unit is served, and not where the tree is served under another name
of its hash. -/
theorem refused :
    ([[lineReader slot 3], [commitmentReader slot 3 []],
      [commitmentReader slot 3 (served.map ({ · with hash := key% "other" }))]].map fun readers =>
        scheme.admitted vocabulary (.ofReaders readers)) = [false, false, false] := by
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
  ⟨valid_true tag, not_valid_false tag⟩
example : ¬ relates L Zero.linked [] [encode L.carrier .bool true, encode L.carrier witnessType
    (fun place => if place.val = 2 then (1 : Nat) else (0 : Nat))] :=
  not_relates_of_entry true _ ⟨2, by decide⟩ (by simp [entryOf])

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
-- nor at a natural drawn below 256, at 2 ^ 64 lines.
example : 1 < Soundness.errorWith 32 1 (2 ^ 128) 0 3 ∧
    1 < Soundness.errorWith 32 32 256 (2 ^ 64) 0 :=
  Soundness.errorWith_small

end QuodSchemesTests.OpenedEntry.Soundness
