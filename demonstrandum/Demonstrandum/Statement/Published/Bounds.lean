module

public import Demonstrandum.Statement.GoalStatement

/-!
# The bound that the statement of a goal gives

The statement of a goal reads a scheme: the template of the goal's property, the pieces of its game,
the solvers of its reductions and the value of its error. Where the goal has no reduction, and the
pieces of the game and the value at a budget are given, it says that a player within the budget has
at most that advantage (`GoalStatement.bounds`). A published statement
(`Demonstrandum.Statement.Published`) asks this of a game about programs, with no scheme.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-- A goal with no reduction bounds every player within a budget by the value of its error there. -/
theorem GoalStatement.bounds {v : Vocabulary} {deployments : Deployments} {model : Model v}
    {scheme : CheckedScheme} {position : Fin scheme.goals.length}
    (holds : GoalStatement deployments model scheme position) {template : Template v}
    (named : property scheme.goals[position].property = some template)
    (plain : scheme.goals[position].reductions = []) {pieces : template.Pieces}
    (prepared : template.prepare deployments scheme scheme.goals[position].construction =
      some pieces) {budget : Budget} {bound : ENNReal}
    (valued : errorAt scheme.naturals budget [] scheme.goals[position].error = some bound)
    (player : (template.game pieces model budget).Player)
    (within : (template.game pieces model budget).within budget player) :
    (template.game pieces model budget).advantage player ≤ bound := by
  obtain ⟨other, same, all⟩ := holds
  obtain rfl : template = other := Option.some.inj (named.symm.trans same)
  obtain ⟨game, played, -, bounded⟩ := all budget
  rw [Template.play, prepared, Option.map_some] at played
  obtain rfl := Option.some.inj played
  obtain ⟨solved, built, -, value, here, below⟩ := bounded player within
  rw [plain] at built
  obtain rfl : [] = solved := by simpa using built
  exact below.trans (le_of_eq (Option.some.inj (here.symm.trans valued)))

end

end Demonstrandum
