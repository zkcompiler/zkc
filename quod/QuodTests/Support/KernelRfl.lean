module

public import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.AppBuilder

/-!
A tactic for the tests of code and of meanings that are computed. The elaborator's own
comparison of two terms does not unfold a definition by well-founded recursion, does arithmetic
on numerals only in a term with no variable, and is slow on a process with many nodes. The
kernel has neither of the last two limits, and it computes a definition by well-founded
recursion where one natural goes down at each call.
-/

open Lean Elab Tactic Meta

/-- Closes an equation by reflexivity and leaves the comparison of its two sides to the
kernel: the declaration is refused where they do not compute to one term. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (_, left, _) := type.eq? | throwError "kernel_rfl: the goal is no equation"
  goal.assign (← mkEqRefl left)
