module

import QuodSchemes.OpenedEntry.Soundness
import Demonstrandum.Bridge.Assembly
import Demonstrandum.Bridge.Goal
import Demonstrandum.Bridge.Coins
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! The controls of the opened entry. The statement of its goal of soundness at its assembly is
the scheme's (`QuodSchemes.OpenedEntry.Soundness.sound_holds`), and the admission and the
coverage there are its installation's; here the kernel decides them again, and the scheme's
verifier at the registry of the assembly is the verifier in hand.

The bound of the record is not slack: a player that commits the vector of zeros has the false
claim accepted at the ideal interaction exactly where the natural drawn is zero, which is one in
the size at every position, the error of the record at a block. A true claim is accepted at
every natural drawn, so the record holds only through the relation. The goal's error cannot
leave out the tree provider's loss: at the budget zero, the error of the deployed route is above
the guess alone, so a goal whose error is the guess is not stated by the tree's goal.
-/

namespace QuodSchemesTests.OpenedEntry.Soundness

open Demonstrandum Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Evidence
open QuodSchemes.OpenedEntry.Soundness (L opened_law)

/- What projection gives is read through its equations and decided by the kernel, as in the
scheme's modules; the elaborator does not compute it. -/
attribute [local irreducible] QuodSchemes.OpenedEntry.Generated.hearerCode
  QuodSchemes.OpenedEntry.Generated.decisionCode QuodSchemes.OpenedEntry.Generated.verifierCode

/-- The coins are drawn by the uniform sampler of every coin type. -/
@[instance_reducible]
noncomputable def coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  table.sampling.uniform type

attribute [local instance] coins

-- The statement at the scheme's assembly, and the kernel's decision of admission and coverage.
example : statement request ⟨0, Nat.zero_lt_one⟩ := Soundness.sound_holds
example : scheme.admitted vocabulary assembly.deployments = true ∧
    model.covers assembly.deployments scheme ⟨0, Nat.zero_lt_one⟩ = true := by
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

/-- **The record's error is attained**: at every position, the vector of zeros has the false
claim accepted at the ideal interaction with one in the size over the natural drawn. -/
example (place : Fin length) :
    Pr{let drawn ← $ᵗ (CoinOf L targetCoin)}[
      ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
        ([], false) (openedView place drawn, [⟨entriesLabel, ((), zeros)⟩]) ()] = 1 / 256 := by
  have event : ∀ drawn : CoinOf L targetCoin,
      ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
          ([], false) (openedView place drawn, [⟨entriesLabel, ((), zeros)⟩]) () ↔
        drawn = (⟨0, by decide⟩ : Fin size) := fun drawn => by
    refine (ideal_accepts_iff (treeProvider L 0 1).read opened_law 0 ([], false) ((), zeros)
      place drawn).trans ?_
    rw [zeros_answer]
    constructor
    · rintro (claimed | guessed)
      · cases claimed
      · exact Fin.ext guessed.symm
    · rintro rfl
      exact .inr rfl
  refine (prEvent_congr_of_support _ _ _ fun drawn _ => event drawn).trans ?_
  exact (SampleableType.prEvent_uniformSample_eq_singleton_natCard
    (α := CoinOf L targetCoin) _).trans (by
      show ((Nat.card (Fin size) : Nat) : ENNReal)⁻¹ = 1 / 256
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, one_div]
      rfl)

/-! ## Controls -/

-- A true claim is accepted at every natural drawn: the record holds there only through the
-- relation.
example (place : Fin length) (drawn : Fin size) :
    ((idealNames L 0).acceptance.ideal (fun _ => Unit) (treeProvider L 0 1).read).accepts
      ([], true) (openedView place drawn, [⟨entriesLabel, ((), zeros)⟩]) () :=
  (ideal_accepts_iff (treeProvider L 0 1).read opened_law 0 ([], true) ((), zeros) place
    drawn).mpr (.inl rfl)

-- The error of the guess alone at the budget zero: the four lines more than the player's, at one
-- in the size.
example : errorAt [] (fun _ => 0) [] guessError = some (4 * (1 / 256)) := by
  simp [guessError, errorAt, ratioTerms, NatExpr.eval?, size]

/-- **The goal's error cannot leave out the tree provider's loss**: at the budget zero, the error
of the deployed route is above the guess alone, so a goal whose error is the guess is not stated
by the tree's goal. -/
example : ¬ Soundness.idealEvidence.error
        (extractingIdealCounts 2 (table.counts treeHashed fun _ => 0)) [] +
      treeLoss (Digest 1) 2 1 1
        (CommitmentPackage.extractionCounts 2 (table.counts treeHashed fun _ => 0)) ≤
    4 * (1 / 256) := by
  rw [Soundness.deployed_error]
  simp only [Soundness.errorValue, Nat.cast_zero, zero_add, zero_mul,
    show ((size : Nat) : ENNReal) = 256 from rfl]
  refine not_le.mpr (ENNReal.lt_add_right ?_ ?_)
  · exact ENNReal.mul_ne_top (by simp) (by simp)
  · simp

end QuodSchemesTests.OpenedEntry.Soundness
