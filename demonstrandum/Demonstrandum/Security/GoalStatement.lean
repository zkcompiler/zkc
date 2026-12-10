module

public import Demonstrandum.Security.Spec.GoalStatement
public import Demonstrandum.Security.Spec.Route

/-!
# From a route to the statement of a goal

The last step of every proof of a goal. The game of the goal's property has a route whose
targets are left: the problems of the goal's reductions. The players that the reductions'
code builds have the advantages of the route's built players, and the goal's error has a
value that is not below the route's bound at those advantages. Then the goal's statement
holds. What a proof of a goal owes is therefore the route, the two facts that tie it to the
goal's data, and nothing about any player.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary}

/-- The statement of a goal from a route of the game of its property. -/
theorem goalStatement_of_route (model : Model vocabulary) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length)
    {game : PropertyGame} (found : property model scheme.goals[position].property = some game)
    {played : Game} (plays : game scheme scheme.goals[position] = some played)
    {targets : List Game} (route : Route played targets)
    (solved : ∀ player, advantages model scheme.goals[position].reductions played player =
      some (route.constructions.advantages player))
    (valued : ∀ budget player, played.within budget player →
      ∃ bound, errorAt scheme.naturals budget (route.constructions.advantages player)
          scheme.goals[position].error = some bound ∧
        route.error budget (route.constructions.advantages player) ≤ bound) :
    GoalStatement model scheme position :=
  ⟨game, found, played, plays, fun budget player held =>
    ⟨_, solved player,
      (valued budget player held).elim fun bound claimed =>
        ⟨bound, claimed.1, (route.bound budget player held).trans claimed.2⟩⟩⟩

end

end Demonstrandum
