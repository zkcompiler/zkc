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
problem. An error that has no value (a divisor that is zero, a subtraction below zero, a
natural or a reduction that the scheme does not have) bounds nothing: the claim of such a
goal is false, so it cannot be proved by a bound that came out of a default. A reduction is code and a map of players, so it cannot choose a solution that no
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

SKELETON: the statement is real over two holes: the games of the properties, and the player
that a reduction builds.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary}

/-- The value of an error at the scheme's naturals, a budget and the advantages of the
reductions' solvers, in the order of the goal's reductions; none where a part of it has no
value: a natural that does not evaluate strictly, a ratio whose denominator is zero, an
advantage that the goal has no reduction for. -/
noncomputable def errorAt (naturals : List Nat) (budget : Budget) (advantages : List ENNReal) :
    Error → Option ENNReal
  | .ratio numerator denominator =>
    (numerator.eval? naturals []).bind fun top =>
      (denominator.eval? naturals []).bind fun bottom =>
        if bottom = 0 then none else some ((top : ENNReal) / (bottom : ENNReal))
  | .count operation => some (budget operation : ENNReal)
  | .advantage reduction => advantages[reduction]?
  | .add left right =>
    (errorAt naturals budget advantages left).bind fun first =>
      (errorAt naturals budget advantages right).map fun second => first + second
  | .mul left right =>
    (errorAt naturals budget advantages left).bind fun first =>
      (errorAt naturals budget advantages right).map fun second => first * second

/-- The game of a property: at a scheme, a goal of it and a budget; none where the goal does
not give what the property takes. -/
abbrev PropertyGame (model : Model vocabulary) :=
  Scheme Resolved → Goal Resolved → Budget → Option (Game model.interpretation)

set_option warn.sorry false in
/-- The games of the properties of the theory, by key: completeness, soundness, knowledge
soundness, the two forms of zero knowledge, the two forms of unforgeability. Each closes the
code by the model's world, runs an interaction by `run` with the adversary in the place of
the roles it plays and the honest roles in the sides that the game names, and holds its
players to the budget. Which honest roles are one side is part of a game: against roles that
are deployed apart a player may do what the one program of those roles refuses as out of
turn.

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
the game of the goal's property, and at every budget the goal's error has a value at that
budget and at the advantages of the solvers that the goal's reductions build from the player,
and no player of the game has an advantage above it. -/
def GoalStatement (model : Model vocabulary) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length) : Prop :=
  let goal := scheme.goals[position]
  ∃ game, property model goal.property = some game ∧
    ∀ budget : Budget, ∃ played, game scheme goal budget = some played ∧
      ∀ player : Adversary model.interpretation played.allowed,
        ∃ solved, advantages model goal.reductions player = some solved ∧
          ∃ bound, errorAt scheme.naturals budget solved goal.error = some bound ∧
            played.advantage player ≤ bound

end

end Demonstrandum
