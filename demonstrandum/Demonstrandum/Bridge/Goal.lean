module

public import Demonstrandum.Statement.GoalStatement
public import Demonstrandum.Theory.Route
import Demonstrandum.Game.Laws

/-!
# From a route to the statement of a goal

The last step of every proof of a goal. The game of the goal's property has a route whose
targets are left: the problems of the goal's reductions. The players that the reductions'
code builds are the route's built players, the counts that each reduction states have
values that are not below the counts of the route's construction, and the goal's error has
a value that is not below the route's bound at the advantages of those players. Then the
goal's statement holds. What a proof of a goal owes is therefore the route, the three facts
that tie it to the goal's data, and nothing about any player.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary}

/-- Built players within the counts of their constructions are within counts that are not
below them. -/
theorem within_counts {naturals : List Nat} {budget : Budget}
    {reductions : List (Reduction Resolved)} {built : List Solver} {allowed : List Budget}
    (stated : List.Forall₂ (fun (reduction : Reduction Resolved) (given : Budget) =>
      ∃ counts, countsAt naturals budget reduction.counts = some counts ∧
        ∀ counted, given counted ≤ counts counted) reductions allowed)
    (held : List.Forall₂ (fun (entry : Solver) (given : Budget) =>
      entry.problem.within given entry.player) built allowed) :
    List.Forall₂ (fun (reduction : Reduction Resolved) (entry : Solver) =>
      ∃ counts, countsAt naturals budget reduction.counts = some counts ∧
        entry.problem.within counts entry.player) reductions built := by
  induction stated generalizing built with
  | nil => cases held; exact .nil
  | cons first _ rest =>
    cases held with
    | cons one others =>
      exact .cons (first.elim fun counts valued =>
        ⟨counts, valued.1, Game.within_mono _ valued.2 one⟩) (rest others)

/-- The statement of a goal from a route of the game of its property. -/
theorem goalStatement_of_route (model : Model vocabulary) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length)
    {game : PropertyGame} (found : property model scheme.goals[position].property = some game)
    {played : Game} (plays : game scheme scheme.goals[position] = some played)
    {targets : List Game} (route : Route played targets)
    (solved : ∀ player, solvers model scheme.goals[position].reductions played player =
      some (route.constructions.solved player))
    (counted : ∀ budget, List.Forall₂ (fun (reduction : Reduction Resolved) (built : Budget) =>
      ∃ counts, countsAt scheme.naturals budget reduction.counts = some counts ∧
        ∀ counted, built counted ≤ counts counted)
      scheme.goals[position].reductions (route.constructions.counts budget))
    (valued : ∀ budget player, played.within budget player →
      ∃ bound, errorAt scheme.naturals budget (route.constructions.advantages player)
          scheme.goals[position].error = some bound ∧
        route.error budget (route.constructions.advantages player) ≤ bound) :
    GoalStatement model scheme position :=
  ⟨game, found, played, plays, fun budget player held =>
    ⟨_, solved player,
      within_counts (counted budget) (route.constructions.solved_within budget player held),
      (valued budget player held).elim fun bound claimed =>
        ⟨bound, (route.constructions.advantages_eq_solved player) ▸ claimed.1,
          (route.bound budget player held).trans claimed.2⟩⟩⟩

end

end Demonstrandum
