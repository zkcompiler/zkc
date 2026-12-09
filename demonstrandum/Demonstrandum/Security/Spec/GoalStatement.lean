module

public import Demonstrandum.Security.Spec.Model
public import Quod.Datum.Scheme

/-!
# The statement of a goal

One function gives the proposition that a goal claims of a scheme. It takes the model, the
scheme with its code in hand, and the position of the goal among the scheme's goals. The
meanings in the proposition are the interpreter's on that code, and a cost is the code's; so a
statement cannot be about a verifier other than the one it is given, nor about a goal that the
scheme does not hold.

Every property has one shape. The goal names its property by key, and the theory gives the
game of that key at the scheme, the goal and a budget. The claim is that no player of the
game has an advantage above the goal's error. The error is data of the goal: an expression
over the scheme's naturals, the budget and the advantages of the solvers that the goal's
reductions build from the player, each against the game that the model holds for its
problem. A reduction is code and a map of players, so it cannot choose a solution that no
algorithm finds, and the error cannot hide an assumption.

A claim is a declaration, in a module of a scheme that holds its statements and no proof: the
proposition as this function at the registered model, at the code that the loader declared for
the scheme's digests, and at a position. The gate checks that the declaration is this function
at those and compares the type of the goal's theorem with it; a reader of a release reads that
module, this function, the model and the games that it names, and nothing of a proof.

How a game reads an outcome: where the honest code must accept, a stop is a failure; where an
adversary wins by an acceptance, a stop counts for the adversary. The verdict of an
interaction is that of the side that the game runs as the honest one, and then the decision
on the transcript: a rejection by a role that the adversary plays does not exist, since an
adversary has no exit.

SKELETON: the statement is real over two holes. HOLE(security.games): the games of the
properties. HOLE(security.reduction): the player that a reduction builds.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary}

/-- The value of an error at the scheme's naturals, a budget and the advantages of the
reductions' solvers, in the order of the goal's reductions. A ratio with no denominator and an
advantage that the goal has no reduction for are nothing: an error is never made large by
what is missing. -/
noncomputable def errorAt (naturals : List Nat) (budget : Budget) (advantages : List ENNReal) :
    Error → ENNReal
  | .ratio numerator denominator =>
    if denominator.eval naturals [] = 0 then 0
    else (numerator.eval naturals [] : ENNReal) / (denominator.eval naturals [] : ENNReal)
  | .count operation => (budget operation : ENNReal)
  | .advantage reduction => advantages.getD reduction 0
  | .add left right => errorAt naturals budget advantages left + errorAt naturals budget advantages right
  | .mul left right => errorAt naturals budget advantages left * errorAt naturals budget advantages right

/-- The game of a property: at a scheme, a goal of it and a budget; none where the goal does
not give what the property takes. -/
abbrev PropertyGame (model : Model vocabulary) :=
  Scheme Resolved → Goal Resolved → Budget → Option (Game model.interpretation)

set_option warn.sorry false in
/-- The games of the properties of the theory, by key: completeness, soundness, knowledge
soundness, the two forms of zero knowledge, the two forms of unforgeability. Each closes the
code by the model's world, runs an interaction by `link` with the adversary in the place of
the roles it plays, and holds its players to the budget.

HOLE(security.games): the body. -/
@[no_expose] def property (model : Model vocabulary) : Key → Option (PropertyGame model) :=
  sorry

set_option warn.sorry false in
/-- The player of a problem's game that the code part of a reduction is, around a player of
the goal's game: the meaning of the reduction with the player in the place of its callee,
kept to what the problem allows.

HOLE(security.reduction): the body. -/
@[no_expose] def solver (model : Model vocabulary) (reduction : Resolved)
    (problem : Game model.interpretation) {allowed : Operation model.interpretation → Bool}
    (player : Adversary model.interpretation allowed) :
    Adversary model.interpretation problem.allowed :=
  sorry

/-- The advantages of the solvers that reductions build from a player, in order; none where
the model has no game for a problem. -/
noncomputable def advantages (model : Model vocabulary) (reductions : List (Resolved × Key))
    {allowed : Operation model.interpretation → Bool}
    (player : Adversary model.interpretation allowed) : Option (List ENNReal) :=
  reductions.mapM fun reduction =>
    (model.problem reduction.2).map fun problem =>
      problem.advantage (solver model reduction.1 problem player)

/-- The proposition that the goal at `position` claims of `scheme` in `model`: the theory has
the game of the goal's property, and at every budget no player of it has an advantage above
the goal's error at that budget and at the advantages of the solvers that the goal's
reductions build from the player. -/
def GoalStatement (model : Model vocabulary) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length) : Prop :=
  let goal := scheme.goals[position]
  ∃ game, property model goal.property = some game ∧
    ∀ budget : Budget, ∃ played, game scheme goal budget = some played ∧
      ∀ player : Adversary model.interpretation played.allowed,
        ∃ solved, advantages model goal.reductions player = some solved ∧
          played.advantage player ≤ errorAt scheme.naturals budget solved goal.error

end

end Demonstrandum
