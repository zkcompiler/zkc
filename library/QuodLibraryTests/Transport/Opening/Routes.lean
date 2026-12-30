module

public import QuodLibraryTests.Transport.Opening.InHandReads
public import QuodLibraryTests.Transport.Opening.Stated
public import DemonstrandumTests.Support.KernelRfl

/-! Routes and controls of the verifier in hand. At the tree and at the payload in the clear, the
game of soundness of the verifier in hand has a route to the game over the line (`treeEntry`,
`clearEntry`), and so a route with no target (`treeDeployed`, `clearDeployed`) whose error is `cost`
at the tree and zero in the clear (`tree_error`, `clear_error`). The relation `absent` relates no
witness, so the validity `invalid` holds exactly where a witness is related (`nowhere`) and `ok`
does not (`changed_validity`); the game of soundness at `absent` has a route to the game over wire
messages at the validity `invalid` (`treeInvalid`, `clearInvalid`). From the caches that hold every
key, the verifier in hand accepts the proof bytes (`tree_accepted`, `clear_accepted`) and refuses
the proof bytes with the second answer changed (`changedTree`, `changedClear`, `tree_refused`,
`clear_refused`); and in the clear a read that drops the proof bounds no acceptance
(`dropping_proofs`). -/

@[expose] public section

/-! ## A route with no target from the game of soundness of the verifier in hand, at each use -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibraryTests.Transport.Opening
open scoped Classical

section TreeRoute

open QuodLibraryTests.Commitment.Premises.Tree

/-- The route at the tree from the game of soundness of the verifier in hand to the game over the
line `start`, by the comparison `inHand_reads`. -/
noncomputable def treeEntry :
    Route (services.model.sound (verifierAt Run.uses reader) relation [] claim .bytes witness)
      [start] :=
  services.entry drawing serviceApart serviceInstalled (verifierAt Run.uses reader) relation []
    claim .bytes witness provider taggedWire written ok read related inHand_reads

/-- The route at the tree with no target: `treeEntry` with the route `closed` in the place of the
game over the line. -/
noncomputable def treeDeployed :
    Route (services.model.sound (verifierAt Run.uses reader) relation [] claim .bytes witness) [] :=
  treeEntry.substitute closed

/-- **The error of the route at the tree is `cost`**: at every budget, the error of `treeDeployed`
at no advantage is `cost` at the budget. -/
theorem tree_error (b : Budget) : treeDeployed.error b [] = cost b := by
  change closed.error (services.counts b) [] + 0 = _
  rw [add_zero, closed_tree]

end TreeRoute

section ClearRoute

open QuodLibraryTests.Commitment.Premises.Clear

/-- The route in the clear from the game of soundness of the verifier in hand to the game over the
line `start`, by the comparison `inHand_reads`. -/
noncomputable def clearEntry :
    Route (services.model.sound (verifierAt Run.clear reader) relation [] claim .bytes witness)
      [start] :=
  services.entry drawing serviceApart serviceInstalled (verifierAt Run.clear reader) relation []
    claim .bytes witness provider taggedWire written ok read related inHand_reads

/-- The route in the clear with no target: `clearEntry` with the route `closed` in the place of the
game over the line. -/
noncomputable def clearDeployed :
    Route (services.model.sound (verifierAt Run.clear reader) relation [] claim .bytes witness)
      [] :=
  clearEntry.substitute closed

/-- **The error of the route in the clear is zero**: at every budget, the error of `clearDeployed`
at no advantage is zero. -/
theorem clear_error (b : Budget) : clearDeployed.error b [] = 0 := by
  change closed.error (services.counts b) [] + 0 = _
  rw [add_zero, closed_clear]

end ClearRoute

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## A relation without witnesses exercises the invalid-claim branch -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibraryTests.VectorStage (jointAt vectorAt)
open QuodLibraryTests.Transport.Opening
open scoped Classical

/-- The relation that relates no witness: of the empty tuple and a vector of three, false. -/
def absent : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, vectorAt 3], .bool, ⟨[], []⟩⟩
        body := .mk [.compute .bool (.boolean false)] 0 }
    0 [] [] [] []

/-- The validity that holds of no tagged claim. -/
abbrev invalid (_ : Tagged) : Prop := False

/-- At every submission, `invalid` holds of the tagged claim read from it exactly where a witness is
related to its claim by `absent`: at neither. -/
theorem nowhere (submitted : Submitted) :
    invalid (read submitted).1 ↔ ∃ w : El J.carrier witness, relates J absent []
      [encode J.carrier claim submitted.2.1, encode J.carrier witness w] := by
  refine ⟨False.elim, ?_⟩
  rintro ⟨w, h⟩
  have f : meaning J absent [] [encode J.carrier claim submitted.2.1, encode J.carrier witness w] =
      pure (.bool false) := by kernel_rfl
  unfold relates at h
  rw [f] at h
  cases h

/-- The validity `ok` is not the one of `absent`: it is not the case that at every submission `ok`
holds of the tagged claim read from it exactly where a witness is related to its claim by
`absent`. -/
theorem changed_validity :
    ¬ (∀ submitted : Submitted, ok (read submitted).1 ↔ ∃ w : El J.carrier witness,
        relates J absent [] [encode J.carrier claim submitted.2.1, encode J.carrier witness w]) :=
  fun h => (nowhere (give [])).mpr ((h _).mp trivial)

/-- The route in the clear from the game of soundness of the verifier in hand at the relation
`absent` to the game over wire messages of the provider of the payload in the clear at the validity
`invalid`, by the comparison `Clear.inHand_reads`. -/
noncomputable def clearInvalid :
    Route (Clear.services.model.sound (verifierAt Run.clear Clear.reader) absent [] claim .bytes
        witness)
      [Clear.provider.overWire drawing Clear.world ∅ Clear.classes invalid Clear.taggedWire
        written] :=
  Clear.services.entry drawing Clear.serviceApart Clear.serviceInstalled
    (verifierAt Run.clear Clear.reader) absent [] claim .bytes witness Clear.provider
    Clear.taggedWire written invalid read nowhere Clear.inHand_reads

/-- The route at the tree from the game of soundness of the verifier in hand at the relation
`absent` to the game over wire messages of the tree's provider at the validity `invalid`, by the
comparison `Tree.inHand_reads`. -/
noncomputable def treeInvalid :
    Route (Tree.services.model.sound (verifierAt Run.uses Tree.reader) absent [] claim .bytes
        witness)
      [Tree.provider.overWire drawing Tree.world ∅ Tree.classes invalid Tree.taggedWire written] :=
  Tree.services.entry drawing Tree.serviceApart Tree.serviceInstalled
    (verifierAt Run.uses Tree.reader) absent [] claim .bytes witness Tree.provider
    Tree.taggedWire written invalid read nowhere Tree.inHand_reads

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## Acceptance at the proof bytes and at changed bytes, and a read that drops the proof -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment
open QuodLibraryTests.Transport.Opening
open scoped Classical

/-- The bytes of a proof in the clear with the chunks `[5, 9, 4]`, `[5]` and `[9]`: the proof bytes
with the second answer 9 in place of 5. -/
def changedClear : List UInt8 := [3,5,9,4,1,5,1,9]
/-- The bytes of a proof at the tree with the chunks `[135]`, `[9, 6, 23]` and `[4, 6, 23]`: the
proof bytes with the second answer 4 in place of 9. -/
def changedTree : List UInt8 := [1,135,3,9,6,23,3,4,6,23]

/-- Whether the verifier in hand at uses and a reader of their setups accepts the submission of
`proof`, at the services of the table at `hs`, from the state of `fixedLine` and the cache
`cache`. -/
noncomputable def acceptance (hs : List (HashService J)) (uses : List Use) (reader : Resolved)
    (proof : List UInt8) (cache : (table hs).prim.QueryCache) : ProbComp Bool :=
  (accepts <$> (table hs).model.runs (verifierAt uses reader) []
    (encodeAll J.carrier _ (give proof))).run' ((table hs).state fixedLine cache)

/-- **The verifier in hand at the tree accepts the proof bytes** with certainty, from the caches
`fixedLine` and `hashes`. -/
theorem tree_accepted :
    acceptance [treeHash] Run.uses Tree.reader Tree.proofBytes hashes = pure true := by kernel_rfl

/-- **The verifier in hand at the tree refuses a changed answer** with certainty, from the same
caches. -/
theorem tree_refused :
    acceptance [treeHash] Run.uses Tree.reader changedTree hashes = pure false := by kernel_rfl

/-- **The verifier in hand in the clear accepts the proof bytes** with certainty, from the cache
`fixedLine`. -/
theorem clear_accepted :
    acceptance [] Run.clear Clear.reader Clear.proofBytes ∅ = pure true := by kernel_rfl

/-- **The verifier in hand in the clear refuses a changed answer** with certainty, from the same
cache. -/
theorem clear_refused :
    acceptance [] Run.clear Clear.reader changedClear ∅ = pure false := by kernel_rfl

/-- **A read that drops the proof bounds no acceptance**: it is not the case that, at every
submission and every state of both caches, the acceptance of the verifier in hand in the clear is at
most the acceptance on the line `written` of wire messages at the submission's tagged claim and no
proof. -/
theorem dropping_proofs :
    ¬ (∀ (given : Submitted) (lc : LC) (cache : Clear.services.prim.QueryCache),
      Pr{let accepted ← (accepts <$> Clear.services.model.runs (verifierAt Run.clear Clear.reader)
        [] (encodeAll J.carrier _ given)).run' (Clear.services.state lc cache)}[accepted = true] ≤
      Pr{let accepted ← (wireAccepts Clear.provider Clear.taggedWire written drawing
        Clear.world ((read given).1, none) lc cache)}[accepted = true]) := by
  intro all
  have bad := all (give Clear.proofBytes) fixedLine ∅
  rw [show (accepts <$> Clear.services.model.runs (verifierAt Run.clear Clear.reader) []
    (encodeAll J.carrier _ (give Clear.proofBytes))).run' (Clear.services.state fixedLine ∅) =
      pure true from clear_accepted] at bad
  simp [wireAccepts] at bad

end QuodLibraryTests.Commitment.Premises.Finite

end
