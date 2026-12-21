module

import QuodSchemes.OpenedEntry.Soundness
import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.World.Coins
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! The controls of the opened entry. The statement of its goal of soundness at its assembly is
the scheme's (`QuodSchemes.OpenedEntry.Soundness.sound_holds`), and the admission and the
coverage there are its installation's; here the kernel decides them again, and the scheme's
verifier at the registry of the assembly is the verifier in hand.

The bound of the record is not slack: a player that commits the vector of zeros has the false
claim accepted at the ideal interaction exactly where the natural drawn is zero, which is one in
the size at all two positions, the error of the record at a block. A true claim is accepted with
the vector of zeros at every natural drawn, so the record holds only through the relation, which
the vector of zeros is in with a true claim and a vector with an entry other than zero is not.

The position asked is computed from both coins: at the vector of ten, twenty, thirty and forty
and the positions one and two, the false claim is accepted exactly at the natural forty, the
entry at their sum, three, which neither position gives alone; the core's sum and split of
positions at the library are their laws there.

The goal's error cannot leave out the tree provider's loss: at the budget zero, the error of the
deployed route is above the guess alone, so a goal whose error is the guess is not stated by the
tree's goal.
-/

namespace QuodSchemesTests.OpenedEntry.Soundness

open Demonstrandum Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Evidence
open QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Soundness (L)

/- What projection gives is read through its equations and decided by the kernel, as in the
scheme's modules; the elaborator does not compute it. -/
attribute [local irreducible] QuodSchemes.OpenedEntry.Generated.hearer
  QuodSchemes.OpenedEntry.Generated.decisionCode QuodSchemes.OpenedEntry.Generated.verifierCode

/-- The coins are drawn by the uniform sampler of every coin type. -/
@[instance_reducible]
noncomputable def coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  table.sampling.uniform type

attribute [local instance] coins

-- The statement at the scheme's assembly, and the kernel's decision of admission and coverage.
example : statement request ⟨0, by decide⟩ := Soundness.sound_holds
example : scheme.admitted vocabulary assembly.deployments = true ∧
    model.covers assembly.deployments scheme ⟨0, by decide⟩ = true := by
  decide +kernel
-- The scheme's verifier at the registry of the assembly is the verifier in hand.
example : scheme.verifier vocabulary assembly.deployments =
    some QuodSchemes.OpenedEntry.Generated.verifierCode :=
  QuodSchemes.OpenedEntry.Generated.generated found

/-! ## The player that commits zeros -/

/-- The leaf of zero: the bytes of the natural zero at the profile. -/
noncomputable def zeroLeaf : ByteArray := ⟨(writeValue L.formats 0 .nat (0 : Nat)).toArray⟩

/-- The vector of zeros as the tree provider holds it: the leaf of zero at each leaf. -/
noncomputable def zeros : Fin (2 ^ (treeLayout L 0).depth entriesLabel) → ByteArray :=
  fun _ => zeroLeaf

/-- The tree provider answers zero at each position of the vector of zeros. -/
theorem zeros_answer (place : Fin length) :
    answerNat ((treeProvider L 0 1).read entriesLabel zeros (positionAt place)) = 0 := by
  have read : readValue L.formats 0 .nat (writeValue L.formats 0 .nat (0 : Nat)) =
      some ((0 : Nat), []) :=
    Soundness.nat_readsBack (0 : Nat)
  simp only [treeLayout, zeros, zeroLeaf, chunkReader, answerNat]
  erw [read]
  rfl

/-- **The record's error is attained**: at all two positions, the vector of zeros has the false
claim accepted at the ideal interaction with one in the size over the natural drawn. -/
example (first second : Fin length) :
    Pr{let drawn ← $ᵗ (CoinOf L targetCoin)}[
      ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
        ([], false) (openedView first second drawn, [⟨entriesLabel, ((), zeros)⟩]) ()] =
      1 / 256 := by
  have event : ∀ drawn : CoinOf L targetCoin,
      ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
          ([], false) (openedView first second drawn, [⟨entriesLabel, ((), zeros)⟩]) () ↔
        drawn = (⟨0, by decide⟩ : Fin size) := fun drawn => by
    refine (ideal_accepts_iff (treeProvider L 0 1).read 0 ([], false) ((), zeros)
      first second drawn).trans ?_
    rw [zeros_answer]
    refine (passes_iff 0 drawn false).trans ⟨fun passed => ?_, fun drawnZero => ?_⟩
    · rcases passed with guessed | ⟨claimed, _⟩
      · exact Fin.ext guessed.symm
      · cases claimed
    · exact .inl (congrArg Fin.val drawnZero).symm
  refine (prEvent_congr_of_support _ _ _ fun drawn _ => event drawn).trans ?_
  exact (SampleableType.prEvent_uniformSample_eq_singleton_natCard
    (α := CoinOf L targetCoin) _).trans (by
      show ((Nat.card (Fin size) : Nat) : ENNReal)⁻¹ = 1 / 256
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, one_div]
      rfl)

/-! ## Controls -/

-- A true claim is accepted with the vector of zeros at every natural drawn: the record holds
-- there only through the relation.
example (first second : Fin length) (drawn : Fin size) :
    ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
      ([], true) (openedView first second drawn, [⟨entriesLabel, ((), zeros)⟩]) () :=
  (ideal_accepts_iff (treeProvider L 0 1).read 0 ([], true) ((), zeros) first second
    drawn).mpr ((passes_iff _ _ _).mpr (.inr ⟨rfl, zeros_answer _⟩))

-- The relation: a true claim with the vector of zeros, and not with a vector with one entry
-- other than zero; a false claim with no witness.
example : inRelation L relationR [] .bool witnessType true (fun _ => (0 : Nat)) :=
  relates_zeros
example : ¬ inRelation L relationR [] .bool witnessType true
    (fun place => if place.val = 2 then (1 : Nat) else (0 : Nat)) :=
  not_relates_of_entry true _ ⟨2, by decide⟩ (by simp [entryOf])
example (witness : El L.carrier witnessType) :
    ¬ inRelation L relationR [] .bool witnessType false witness :=
  not_relates_false witness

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

/-- The vector of ten, twenty, thirty and forty as the tree provider holds it. -/
noncomputable def tens : Fin (2 ^ (treeLayout L 0).depth entriesLabel) → ByteArray :=
  fun leaf => ⟨(writeValue L.formats 0 .nat (10 * (leaf.val + 1))).toArray⟩

/-- The tree provider answers ten times the position and one at each position of it. -/
theorem tens_answer (place : Fin length) :
    answerNat ((treeProvider L 0 1).read entriesLabel tens (positionAt place)) =
      10 * (place.val + 1) := by
  have read : readValue L.formats 0 .nat (writeValue L.formats 0 .nat (10 * (place.val + 1))) =
      some (10 * (place.val + 1), []) :=
    Soundness.nat_readsBack (10 * (place.val + 1))
  simp only [treeLayout, tens, chunkReader, answerNat]
  rw [vectorIndex_of_nat (positionAt place) (index := place.val) rfl place.isLt]
  erw [read]
  rfl

/-- **At the positions one and two, the false claim is accepted exactly at forty**, the entry at
their sum: neither position alone, whose entries are twenty and thirty, is asked. -/
theorem accepted_at_sum (drawn : Fin size) :
    ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
        ([], false) (openedView ⟨1, by decide⟩ ⟨2, by decide⟩ drawn,
          [⟨entriesLabel, ((), tens)⟩]) () ↔ drawn.val = 40 := by
  refine (ideal_accepts_iff (treeProvider L 0 1).read 0 ([], false) ((), tens)
    ⟨1, by decide⟩ ⟨2, by decide⟩ drawn).trans ?_
  rw [tens_answer]
  refine (passes_iff _ drawn false).trans ⟨fun passed => ?_, fun forty => .inl forty.symm⟩
  rcases passed with guessed | ⟨claimed, _⟩
  · exact guessed.symm
  · cases claimed

example : ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
    ([], false) (openedView ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨40, by decide⟩,
      [⟨entriesLabel, ((), tens)⟩]) () :=
  (accepted_at_sum _).mpr rfl
example : ¬ ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
    ([], false) (openedView ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨20, by decide⟩,
      [⟨entriesLabel, ((), tens)⟩]) () :=
  fun accepted => absurd ((accepted_at_sum _).mp accepted) (by decide)
example : ¬ ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
    ([], false) (openedView ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨30, by decide⟩,
      [⟨entriesLabel, ((), tens)⟩]) () :=
  fun accepted => absurd ((accepted_at_sum _).mp accepted) (by decide)

-- The error of the guess alone at the budget zero: the four lines more than the player's, at one
-- in the size times the ratio of a block of three slots of one byte.
example : errorAt [] (fun _ => 0) [] guessError = some (4 * (4913 / 4096 * (1 / 256))) := by
  simp [guessError, errorAt, ratioTerms, NatExpr.eval?, size]

/-- **The goal's error cannot leave out the tree provider's loss**: at the budget zero, the error
of the deployed route is above the guess alone, so a goal whose error is the guess is not stated
by the tree's goal. -/
example : ¬ Soundness.idealEvidence.error
        (extractingIdealCounts 2 (table.counts treeHashed fun _ => 0)) [] +
      treeLoss (Digest 1) 2 1 2
        (CommitmentPackage.extractionCounts 2 (table.counts treeHashed fun _ => 0)) ≤
    4 * (4913 / 4096 * (1 / 256)) := by
  rw [Soundness.deployed_error]
  simp only [Soundness.errorValue, Nat.cast_zero, zero_add, zero_mul,
    show ((size : Nat) : ENNReal) = 256 from rfl]
  refine not_le.mpr (ENNReal.lt_add_right ?_ ?_)
  · exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
      (ENNReal.div_ne_top (by simp) (by simp)) (by simp))
  · simp

end QuodSchemesTests.OpenedEntry.Soundness
