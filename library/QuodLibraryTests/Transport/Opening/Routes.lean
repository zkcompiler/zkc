module

public import QuodLibraryTests.Transport.Opening.Agreement
public import QuodLibraryTests.Transport.Opening.Stated
public import DemonstrandumTests.Support.KernelRfl

/-! Routes and controls of the verifier's run. At the tree and at the payload in the clear, the
search game of the verifier's wrapper run by `eval` has a route to the game over the line
(`treeEntry`, `clearEntry`), and so a route with no target (`treeDeployed`, `clearDeployed`) whose
error is `cost` at the tree and zero in the clear (`tree_error`, `clear_error`). The relation
`absent` relates no witness, so the validity `invalid` holds exactly where a witness is related
(`nowhere`) and `ok` does not (`changed_validity`); the game of soundness at `absent` has a route to
the game over wire messages at the validity `invalid` (`clearInvalid`, `treeInvalid`). The
specialized verifier never accepts the proof bytes with the second answer changed (`changedClear`,
`changedTree`, `clear_changed`, `tree_changed`); the verifier's run accepts the proof bytes with
probability one and the changed bytes with probability zero (`tree_positive`, `tree_negative`,
`clear_positive`, `clear_negative`); and in the clear a read that drops the proof bounds no
acceptance (`dropping_proofs`). -/

@[expose] public section

/-! ## A route with no target from the game of the verifier's run, at each use -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

/-- The search game of the verifier's wrapper at the uses `uses`, run by `eval` at `stageClaim` at
the services of the table at `hs`, with the relation `relation`, no naturals, the claim's type,
proofs of bytes and the witness's type. -/
noncomputable def wrapperGame (hs : List (HashService J)) (uses : List Use) : Game :=
  verifierGame (table hs).model
    (fun xs => Execution.run (table hs).model.services (Run.verifier uses stageClaim [] xs))
    relation [] claim .bytes witness

section TreeRoute

open QuodLibraryTests.Commitment.Premises.Tree

/-- The route at the tree from the search game of the verifier's run to the game over the line
`start`, by the agreement `tree_wire`. -/
noncomputable def treeEntry : Route (wrapperGame [treeHash] Run.uses) [start] :=
  services.executionRoute drawing serviceApart serviceInstalled
    (fun xs => Execution.run services.model.services (Run.verifier Run.uses stageClaim [] xs))
    relation [] claim .bytes witness provider taggedWire written ok read related
    (fun given lc cache => (tree_wire given lc cache).le)

/-- The route at the tree with no target: `treeEntry` with the route `closed` in the place of the
game over the line. -/
noncomputable def treeDeployed : Route (wrapperGame [treeHash] Run.uses) [] :=
  treeEntry.substitute closed

/-- **The error of the route at the tree is `cost`**: at every budget, the error of `treeDeployed`
at no advantage is `cost` at the budget. -/
theorem tree_error (b : Budget) : treeDeployed.error b [] = cost b := by
  change closed.error (services.counts b) [] + 0 = _
  rw [add_zero, closed_tree]

end TreeRoute

section ClearRoute

open QuodLibraryTests.Commitment.Premises.Clear

/-- The route in the clear from the search game of the verifier's run to the game over the line
`start`, by the agreement `clear_wire`. -/
noncomputable def clearEntry : Route (wrapperGame [] Run.clear) [start] :=
  services.executionRoute drawing serviceApart serviceInstalled
    (fun xs => Execution.run services.model.services (Run.verifier Run.clear stageClaim [] xs))
    relation [] claim .bytes witness provider taggedWire written ok read related
    (fun given lc cache => (clear_wire given lc cache).le)

/-- The route in the clear with no target: `clearEntry` with the route `closed` in the place of the
game over the line. -/
noncomputable def clearDeployed : Route (wrapperGame [] Run.clear) [] :=
  clearEntry.substitute closed

/-- **The error of the route in the clear is zero**: at every budget, the error of `clearDeployed`
at no advantage is zero. -/
theorem clear_error (b : Budget) : clearDeployed.error b [] = 0 := by
  change closed.error (services.counts b) [] + 0 = _
  rw [add_zero, closed_clear]

end ClearRoute

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## A relation without witnesses exercises the invalid-claim branch -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical
open QuodLibraryTests.VectorStage (vectorAt)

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
  fun h => (nowhere (Exact.give [])).mpr ((h _).mp trivial)

section Plain

open QuodLibraryTests.Commitment.Premises.Clear

/-- The route in the clear from the game of soundness of `verify clear` at the relation `absent` to
the game over wire messages of the provider of the payload in the clear at the validity `invalid`,
by the bound `clear_reads`. -/
noncomputable def clearInvalid :
    Route (services.model.sound (verify clear) absent [] claim .bytes witness)
      [provider.overWire drawing world ∅ classes invalid taggedWire written] :=
  services.entry drawing serviceApart serviceInstalled (verify clear) absent []
    claim .bytes witness provider taggedWire written invalid read nowhere clear_reads

end Plain

section TreeRoute

open QuodLibraryTests.Commitment.Premises.Tree

/-- The route at the tree from the game of soundness of `verify tree` at the relation `absent` to
the game over wire messages of the tree's provider at the validity `invalid`, by the bound
`tree_reads`. -/
noncomputable def treeInvalid :
    Route (services.model.sound (verify tree) absent [] claim .bytes witness)
      [provider.overWire drawing world ∅ classes invalid taggedWire written] :=
  services.entry drawing serviceApart serviceInstalled (verify tree) absent []
    claim .bytes witness provider taggedWire written invalid read nowhere tree_reads

end TreeRoute

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## Changing the repeated answer changes acceptance -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical
open Exact

/-- The bytes of a proof in the clear with the chunks `[5, 9, 4]`, `[5]` and `[9]`: the proof bytes
with the second answer 9 in place of 5. -/
def changedClear : List UInt8 := [3,5,9,4,1,5,1,9]
/-- The bytes of a proof at the tree with the chunks `[135, 1]`, `[4, 1, 35]` and `[9, 1, 35]`: the
proof bytes with the second answer 9 in place of 4. -/
def changedTree : List UInt8 := [2,135,1,3,4,1,35,3,9,1,35]

/-- **The specialized verifier refuses a changed answer in the clear**: at the table of the payload
in the clear, from the state of `fixedLine` and the empty cache, the run of `verify clear` at the
submission of `changedClear` never accepts. -/
theorem clear_changed :
    (accepts <$> Clear.services.model.runs (verify clear) []
      (encodeAll J.carrier _ (give changedClear))).run'
        (Clear.services.state fixedLine ∅) = pure false := by
  have run := QuodLibrary.Transport.lineInstance_accepts (table []).model install
    (fun s => Clear.services.state s ∅) Run.root 0 (receive clear) (finish clear) []
    Core.unit (view clear) Core.unit (asks clear) claim rfl (give changedClear)
    (cellAt (read (give changedClear)).1)
    (answers [] Clear.serviceInstalled (give changedClear) ∅) (only clear_receive _) fixedLine
  unfold Model.runs
  erw [as_lineForm [] clear]
  refine run.trans ?_
  kernel_rfl

/-- **The specialized verifier refuses a changed answer at the tree**: at the table of the tree,
from the state of `fixedLine` and `hashes`, the run of `verify tree` at the submission of
`changedTree` never accepts. -/
theorem tree_changed :
    (accepts <$> Tree.services.model.runs (verify tree) []
      (encodeAll J.carrier _ (give changedTree))).run'
        (Tree.services.state fixedLine hashes) = pure false := by
  have run := QuodLibrary.Transport.lineInstance_accepts (table [treeHash]).model install
    (fun s => Tree.services.state s hashes) Run.root 0 (receive tree) (finish tree) []
    Core.unit (view tree) Core.unit (asks tree) claim rfl (give changedTree)
    (cellAt (read (give changedTree)).1)
    (answers [treeHash] Tree.serviceInstalled (give changedTree) hashes) (only tree_receive _)
    fixedLine
  unfold Model.runs
  erw [as_lineForm [treeHash] tree]
  refine run.trans ?_
  kernel_rfl

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## Acceptance at the proof bytes and at changed bytes, and a read that drops the proof -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical
open Exact

/-- The probability that the verifier's wrapper at the uses `uses`, run by `eval` at `stageClaim` at
the services of the table at `hs`, accepts the submission of `proof`, from the state of `fixedLine`
and the cache `cache`. -/
noncomputable def wrapperProbability (hs : List (HashService J)) (uses : List Use)
    (proof : List UInt8) (cache : (table hs).prim.QueryCache) :=
  Pr{let accepted ← (accepts <$> Execution.run (table hs).model.services
    (Run.verifier uses stageClaim [] (encodeAll J.carrier _ (give proof)))).run'
      ((table hs).state fixedLine cache)}[accepted = true]

/-- At the tree, the verifier's run accepts the proof bytes with probability one. -/
theorem tree_positive :
    wrapperProbability [treeHash] Run.uses Tree.proofBytes hashes = 1 := by
  unfold wrapperProbability
  refine (tree_agreement (give Tree.proofBytes) fixedLine hashes).trans ?_
  rw [Exact.tree_run]
  simp

/-- At the tree, the verifier's run accepts `changedTree` with probability zero. -/
theorem tree_negative :
    wrapperProbability [treeHash] Run.uses changedTree hashes = 0 := by
  unfold wrapperProbability
  refine (tree_agreement (give changedTree) fixedLine hashes).trans ?_
  rw [tree_changed]
  simp

/-- In the clear, the verifier's run accepts the proof bytes with probability one. -/
theorem clear_positive :
    wrapperProbability [] Run.clear Clear.proofBytes ∅ = 1 := by
  unfold wrapperProbability
  refine (clear_agreement (give Clear.proofBytes) fixedLine ∅).trans ?_
  rw [Exact.clear_run]
  simp

/-- In the clear, the verifier's run accepts `changedClear` with probability zero. -/
theorem clear_negative :
    wrapperProbability [] Run.clear changedClear ∅ = 0 := by
  unfold wrapperProbability
  refine (clear_agreement (give changedClear) fixedLine ∅).trans ?_
  rw [clear_changed]
  simp

/-- **A read that drops the proof bounds no acceptance**: it is not the case that, at every
submission and every state of both caches, the acceptance of `verify clear` in the clear is at most
the acceptance on the line `written` of wire messages at the submission's tagged claim and no
proof. -/
theorem dropping_proofs :
    ¬ (∀ (given : Submitted) (lc : LC) (cache : Clear.services.prim.QueryCache),
      Pr{let accepted ← (accepts <$> Clear.services.model.runs (verify clear) []
        (encodeAll J.carrier _ given)).run'
          (Clear.services.state lc cache)}[accepted = true] ≤
      Pr{let accepted ← (wireAccepts Clear.provider Clear.taggedWire written drawing
        Clear.world ((read given).1, none) lc cache)}[accepted = true]) := by
  intro all
  have bad := all (give Clear.proofBytes) fixedLine ∅
  rw [Exact.clear_run] at bad
  simp [wireAccepts] at bad

end QuodLibraryTests.Commitment.Premises.Finite.Stage

end
