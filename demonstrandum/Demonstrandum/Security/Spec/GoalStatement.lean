module

public import Demonstrandum.Security.Spec.Games

/-!
# The statement of a goal

One function gives the proposition that a goal claims of a scheme. It takes the model, the
scheme with its code in hand, and the position of the goal among the scheme's goals. The
meanings in the proposition are the interpreter's on that code, and a cost is the code's; so a
statement cannot be about a verifier other than the one it is given, nor about a goal that the
scheme does not hold.

Every property has one shape. The goal names its property by key, and the theory gives the
game of that key at the scheme and the goal. The claim is that, at every budget, no player
of the game within the budget has an advantage above the goal's error. The error is data of the goal: an expression
over the scheme's naturals, the budget and the advantages of the solvers that the goal's
reductions build from the player, each against the game that the model holds for its
problem. An error that has no value (a divisor that is zero, a subtraction below zero, a
natural or a reduction that the scheme does not have) bounds nothing: the claim of such a
goal is false, so it cannot be proved by a bound that came out of a default. A reduction is to be code and a map of players that the theory states, so that it cannot choose a solution that no
algorithm finds and the error cannot hide an assumption; no such player is built yet (below). The claim holds each solver to the
counts that its reduction states, at the budget: an advantage against a problem says nothing
of a solver that may ask the problem's oracles without a bound.

A claim is a declaration, in a module of a scheme that holds its statements and no proof: the
proposition as this function at the registered model, at the code that the loader declared for
the scheme's digests, and at a position. The gate checks that the declaration is this function
at those and compares the type of the goal's theorem with it; a reader of a release reads that
module, this function, the model and the games that it names, and nothing of a proof.

How a game reads an outcome: where the honest code must accept, a stop or a fault is a
failure; where an adversary wins by an acceptance, either counts for the adversary. The verdict of an
interaction is that of the side that the game runs as the honest one, and then the decision
on the transcript: a rejection by a role that the adversary plays does not exist, since an
adversary has no exit.

SKELETON: the statement is real over the games of the properties, which are in
`Spec/Games`. Owed: the player that a reduction builds. The theory builds none, so the
statement of a goal with a reduction is false, and only a goal with no reduction can be
proved. A reduction's solver is a composition of the theory's constructions (the built
players of its routes), which code around the player is not; naming them needs the
deployment of the scheme, which the datum does not hold yet. Owed with it: the local work of a solver, which no count of queries holds
(a reduction that searches the problem's space with functions alone asks nothing): the
claim will hold the cost of each reduction's code (`cost`) to a bound that the
goal states; until then a reader of a release reads the reduction's code for it.

Owed too, and read by no statement today: the construction that a goal names, the keys of a
scheme, the code of a reduction and the tag of a scheme. A statement is relative to its
model, and a model is any record: the meanings of the functions and which operations are
ideal are chosen where the model is written, so the same code has a true goal in one model
and a false one in another. What a model may choose is to be the carriers and the meanings of
each unit's functions, with the ideal operations taken from a list that the theory states.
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
  | .count queries => some (budget queries : ENNReal)
  | .advantage reduction => advantages[reduction]?
  | .add left right =>
    (errorAt naturals budget advantages left).bind fun first =>
      (errorAt naturals budget advantages right).map fun second => first + second
  | .mul left right =>
    (errorAt naturals budget advantages left).bind fun first =>
      (errorAt naturals budget advantages right).map fun second => first * second

/-- The value of a count at the scheme's naturals and a budget; none where a natural does not
evaluate strictly. -/
def countAt (naturals : List Nat) (budget : Budget) : Count → Option Nat
  | .natural value => value.eval? naturals []
  | .queries counted => some (budget counted)
  | .add left right =>
    (countAt naturals budget left).bind fun first =>
      (countAt naturals budget right).map fun second => first + second
  | .mul left right =>
    (countAt naturals budget left).bind fun first =>
      (countAt naturals budget right).map fun second => first * second

/-- The budget that the counts of a reduction are at the scheme's naturals and a budget of the
goal's player: the value of each listed class, and nothing of a class that is not listed;
none where a count has no value. -/
def countsAt (naturals : List Nat) (budget : Budget) (counts : List (Key × Count)) :
    Option Budget :=
  (counts.mapM fun entry => (countAt naturals budget entry.2).map fun value => (entry.1, value)).map
    fun valued counted => (valued.lookup counted).getD 0

/-- The player of a problem's game that a reduction of a goal builds from a player of the
goal's game. The theory builds none yet, so a goal with a reduction claims what is false, as
a goal of a property that has no game does. What will build it is not settled: the solver
that a route gives is a composition of the theory's constructions, and the code part of a
reduction is a part of such a solver and not the whole of it, so the meaning of that code
around the player is not this function. -/
def solver : Model vocabulary → Resolved → (problem game : Game) → game.Player →
    Option problem.Player :=
  fun _ _ _ _ _ => none

/-- The solvers that reductions build from a player, in order; none where the model has no
game for a problem, or a reduction's code is no player of its problem. -/
def solvers (model : Model vocabulary) (reductions : List (Reduction Resolved))
    (game : Game) (player : game.Player) : Option (List Solver) :=
  reductions.mapM fun reduction =>
    (model.problem reduction.problem).bind fun problem =>
      (solver model reduction.code problem game player).map fun built => ⟨problem, built⟩

/-- The proposition that the goal at `position` claims of `scheme` in `model`: the theory has
the game of the goal's property at the scheme and the goal, and at every budget, for every
player of the game within the budget, the goal's reductions build solvers from the player,
each within the counts that its reduction states at the budget, the goal's error has a value
at the budget and at the advantages of those solvers, and the player's advantage is not
above it. -/
def GoalStatement (model : Model vocabulary) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length) : Prop :=
  let goal := scheme.goals[position]
  ∃ game, property model goal.property = some game ∧
    ∃ played, game scheme goal = some played ∧
      ∀ budget : Budget, ∀ player : played.Player, played.within budget player →
        ∃ solved, solvers model goal.reductions played player = some solved ∧
          List.Forall₂ (fun (reduction : Reduction Resolved) (built : Solver) =>
            ∃ counts, countsAt scheme.naturals budget reduction.counts = some counts ∧
              built.problem.within counts built.player) goal.reductions solved ∧
          ∃ bound, errorAt scheme.naturals budget
              (solved.map fun built => built.problem.advantage built.player) goal.error =
                some bound ∧
            played.advantage player ≤ bound

end

end Demonstrandum
