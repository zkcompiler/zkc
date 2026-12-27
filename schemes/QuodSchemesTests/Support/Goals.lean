module

public import QuodSchemesTests.Support.Specialized
public import QuodLibraryTests.Transport.Opening.Stated

/-! The goals of the two one-stage schemes, stated at their deployments. At the scheme at the tree
and at the scheme at the payload in the clear, the entry route of the scheme's verifier and the
closed route of its game over wire messages, within the goal's error, give the goal statement
(`tree_statement`, `clear_statement`). At the deployment of the payload in the clear the scheme at
the tree has another verifier (`swapped`). -/

@[expose] public section

namespace QuodSchemesTests.Specialized

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Commitment.Premises
open QuodLibraryTests.Commitment.Premises.Finite
open scoped Classical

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

end QuodSchemesTests.Specialized

end
