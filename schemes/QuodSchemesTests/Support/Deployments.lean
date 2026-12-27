module

public import QuodSchemesTests.Support.Goals
public import Demonstrandum.Bridge.Opening.Goal

/-! The goals of the two one-stage schemes, stated through their deployments. At the scheme at the
tree and at the scheme at the payload in the clear, the entry route of the scheme's verifier
(`treeRoute`, `clearRoute`), the provider's transfer, the author's evidence and the certificate of
the provider's game, within the goal's error, give the goal statement by `goal_of_deployed`
(`tree_deployment`, `clear_deployment`); the same at the entry routes `entryTree` and `entryClear`
is checked for elaboration. -/

@[expose] public section

namespace QuodSchemesTests.Specialized

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibraryTests.Commitment.Premises
open QuodLibraryTests.Commitment.Premises.Finite
open scoped Classical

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

end QuodSchemesTests.Specialized

end
