module

public import QuodSchemesTests.Support.Registry
public import QuodLibraryTests.Transport.Opening.Stated

/-! The goals of the two one-stage schemes, stated at the registry. At the scheme at the tree and at
the scheme at the payload in the clear, the entry route of the scheme's verifier and the closed
route of its game over wire messages, within the goal's error, give the goal statement
(`tree_statement`, `clear_statement`). The scheme at the tree is not admitted at the registry whose
one reader is that of the payload in the clear (`swapped`). -/

@[expose] public section

namespace QuodSchemesTests.Registry

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Commitment.Premises
open QuodLibraryTests.Commitment.Premises.Finite
open scoped Classical

/-- **The goal of the scheme at the tree is stated**: at the registry and the tree's model, the goal
statement of `usingTree` at `treeGoal`, by `goal_of_closed` at `entryTree`, `Tree.closed` and
`stated_tree`. -/
theorem tree_statement : GoalStatement registry Tree.services.model usingTree treeGoal :=
  goal_of_closed Tree.services.model usingTree treeGoal rfl rfl rfl programsTree
    entryTree Tree.closed stated_tree

/-- **The goal of the scheme at the payload in the clear is stated**: at the registry and the model
of the payload in the clear, the goal statement of `usingClear` at `clearGoal`, by `goal_of_closed`
at `entryClear`, `Clear.closed` and `stated_clear`. -/
theorem clear_statement : GoalStatement registry Clear.services.model usingClear clearGoal :=
  goal_of_closed Clear.services.model usingClear clearGoal rfl rfl rfl programsClear
    entryClear Clear.closed stated_clear

/-- The scheme at the tree is not admitted at the registry of the one reader specialized at
`withClear` and `clear`. -/
theorem swapped : (Finite.scheme Finite.withTree Finite.treeError).admitted (jointAt 3)
    (.ofReaders [specialized Finite.withClear Finite.clear]) = false := by decide +kernel

end QuodSchemesTests.Registry

end
