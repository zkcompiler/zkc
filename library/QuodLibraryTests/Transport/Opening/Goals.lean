module

public import QuodLibraryTests.Transport.Opening.Specialized
public import QuodLibraryTests.Transport.Opening.Stated
public import QuodLibraryTests.Transport.Opening.InHandReads
public import Demonstrandum.Bridge.Opening.Goal

/-! The goals of the two one-stage schemes, stated at their deployments, at the scheme at the tree
and at the scheme at the payload in the clear.

The entry route of the scheme's verifier and the closed route of its game over wire messages, within
the goal's error, give the goal statement (`tree_statement`, `clear_statement`). At the deployment
of the payload in the clear the scheme at the tree has another verifier (`swapped`).

The entry route (`treeRoute`, `clearRoute`), the provider's transfer, the author's evidence and the
certificate of the provider's game, within the goal's error, give it by `goal_of_deployed`
(`tree_deployment`, `clear_deployment`); the same at the entry routes `entryTree` and `entryClear`
is checked for elaboration.

The verifier in hand has the entry route to the game over wire messages that the provider's
transfer starts from (`inHandTree`, `inHandClear`): its premise is the comparison of the verifier in
hand with the line of wire messages (`Tree.inHand_reads`, `Clear.inHand_reads`). These routes end
where `treeRoute` and `clearRoute` end, so what follows them follows these. -/

@[expose] public section

namespace QuodLibraryTests.Transport.Opening.Specialized

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Commitment.Premises
open QuodLibraryTests.Commitment.Premises.Finite
open scoped Classical

/-! ## Stated from a closed route -/

/-- **The goal of the scheme at the tree is stated**: at `overTree` and the tree's model, the goal
statement of `usingTree` at `treeGoal`, by `goal_of_closed` at `entryTree`, `Tree.closed` and
`stated_tree`. -/
theorem tree_statement : GoalStatement overTree Tree.services.model usingTree treeGoal :=
  goal_of_closed Tree.services.model usingTree treeGoal rfl rfl rfl programsTree
    entryTree Tree.closed stated_tree

/-- **The goal of the scheme at the payload in the clear is stated**: at `overClear` and the model
of the payload in the clear, the goal statement of `usingClear` at `clearGoal`, by `goal_of_closed`
at `entryClear`, `Clear.closed` and `stated_clear`. -/
theorem clear_statement : GoalStatement overClear Clear.services.model usingClear clearGoal :=
  goal_of_closed Clear.services.model usingClear clearGoal rfl rfl rfl programsClear
    entryClear Clear.closed stated_clear

/-- At the deployment of the payload in the clear the verifier of the scheme at the tree is another
program: `verify` at `clear`. -/
theorem swapped : usingTree.verifier (jointAt 3) overClear = some (verify clear) ∧
    verify clear ≠ verify tree := ⟨by kernel_rfl, by decide +kernel⟩

/-! ## Stated through a deployment -/

section TreeExample

open QuodLibraryTests.Commitment.Premises.Tree

/-- The entry route of the tree's verifier at the services of the tree, to the provider's game
over wire messages. -/
noncomputable def treeRoute :
    Route (services.model.sound (verify tree) relation [] claim .bytes witness) [start] :=
  services.entry drawing serviceApart serviceInstalled (verify tree) relation []
    claim .bytes witness provider taggedWire written ok read related tree_reads

/-- **The goal of the scheme at the tree is stated through its deployment**: at `overTree` and the
tree's model, the goal statement of `usingTree` at `treeGoal`, by `goal_of_deployed` at
`treeRoute`, the provider's transfer, the author's evidence and the certificate of the provider's
game. -/
theorem tree_deployment : GoalStatement overTree services.model usingTree treeGoal :=
  goal_of_deployed provider services.model usingTree treeGoal
    rfl rfl rfl programsTree tagged taggedWire written drawing world ∅ classes ok tariff
    2 6 treeRoute transfer idealEvidence certificate.route stated_tree

#guard_msgs (drop info) in
#check goal_of_deployed provider services.model usingTree treeGoal
  rfl rfl rfl programsTree tagged taggedWire written drawing world ∅ classes ok tariff
  2 6 entryTree transfer idealEvidence certificate.route stated_tree

end TreeExample

section ClearExample

open QuodLibraryTests.Commitment.Premises.Clear

/-- The entry route of the verifier of the payload in the clear at its services, to the provider's
game over wire messages. -/
noncomputable def clearRoute :
    Route (services.model.sound (verify clear) relation [] claim .bytes witness) [start] :=
  services.entry drawing serviceApart serviceInstalled (verify clear) relation []
    claim .bytes witness provider taggedWire written ok read related clear_reads

/-- **The goal of the scheme at the payload in the clear is stated through its deployment**: at
`overClear` and its model, the goal statement of `usingClear` at `clearGoal`, by `goal_of_deployed`
at `clearRoute`, the provider's transfer, the author's evidence and the certificate of the
provider's game. -/
theorem clear_deployment : GoalStatement overClear services.model usingClear clearGoal :=
  goal_of_deployed provider services.model usingClear clearGoal
    rfl rfl rfl programsClear tagged taggedWire written drawing world ∅ classes ok tariff
    2 2 clearRoute transfer idealEvidence certificate.route stated_clear

#guard_msgs (drop info) in
#check goal_of_deployed provider services.model usingClear clearGoal
  rfl rfl rfl programsClear tagged taggedWire written drawing world ∅ classes ok tariff
  2 2 entryClear transfer idealEvidence certificate.route stated_clear

end ClearExample

/-! ## The verifier in hand -/

section TreeExample

open QuodLibraryTests.Commitment.Premises.Tree

/-- The entry route of the verifier in hand at the services of the tree, to the provider's game
over wire messages. -/
noncomputable def inHandTree :
    Route (services.model.sound (verifierAt Run.uses reader) relation [] claim .bytes witness)
      [start] :=
  services.entry drawing serviceApart serviceInstalled (verifierAt Run.uses reader) relation []
    claim .bytes witness provider taggedWire written ok read related inHand_reads

end TreeExample

section ClearExample

open QuodLibraryTests.Commitment.Premises.Clear

/-- The entry route of the verifier in hand at the services of the payload in the clear, to the
provider's game over wire messages. -/
noncomputable def inHandClear :
    Route (services.model.sound (verifierAt Run.clear reader) relation [] claim .bytes witness)
      [start] :=
  services.entry drawing serviceApart serviceInstalled (verifierAt Run.clear reader) relation []
    claim .bytes witness provider taggedWire written ok read related inHand_reads

end ClearExample

end QuodLibraryTests.Transport.Opening.Specialized

end
