module

public import Demonstrandum.Statement.Template

/-!
# The statement of a goal

One function gives the proposition that a goal claims of a checked scheme. It takes the
registry of deployments, the model, the scheme and the position of the goal among the scheme's
goals. The meanings in the proposition are the interpreter's on the generated programs, and a
cost is the code's; so a statement cannot be about a verifier other than the one that the
registry reads the scheme's deployment into over its stages, nor about a goal that the scheme
does not hold.

Every property has one shape. The goal names its property by key, and the theory gives the
template of that key (`property`), whose preparation reads the pieces of the game from the
scheme and the goal's constructed algorithm and whose game is played at the pieces, the model
and a budget (`Template.play`). The claim is that, at every budget, the game exists, the
goal's constructed algorithm is within its stated counts, and no player of the game within
the budget has an advantage above the goal's error. The error is data of the goal: an
expression over the scheme's naturals, the budget and the advantages of the solvers that the
goal's reductions build from the player, each against the game that the model holds for its
problem. An error that has no value (a divisor that is zero, a subtraction below zero, a
natural or a reduction that the scheme does not have) bounds nothing: the claim of such a goal
is false, so it cannot be proved by a bound that came out of a default.

A solver is constructed (`Model.solve`): the generic part of the theory's registry that the
reduction names (`genericParts`), from the face of the goal's game to the face of the
problem's, around the reduction's code part, built from the player. The claim holds each
solver to the counts that its reduction states at the budget, of the problem's classes, of the
runs of the player and of the calls of the code part: an advantage against a problem says
nothing of a solver that may ask the problem's oracles without a bound.

This function gives the property at one model. A published statement binds the model by a
registry with admission (`Demonstrandum.Statement.Registry`): the scheme is admitted, and the
goal is stated at every model of the set that the registry gives a request, each of which
covers the goal. What is published of a scheme speaks of an instance by its digest
(`Demonstrandum.Statement.Published`).
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary}

/-- Evaluate both terms strictly before forming a ratio. Admission and
the numerical statement use the same test, including in a product by zero. -/
def ratioTerms (naturals : List Nat) (numerator denominator : NatExpr) : Option (Nat × Nat) := do
  let top ← numerator.eval? naturals []
  let bottom ← denominator.eval? naturals []
  if bottom = 0 then none else some (top, bottom)

/-- The value of an error at the scheme's naturals, a budget and the advantages of the
reductions' solvers, in the order of the goal's reductions; none where a part of it has no
value: a natural that does not evaluate strictly, a ratio whose denominator is zero, an
advantage that the goal has no reduction for. -/
noncomputable def errorAt (naturals : List Nat) (budget : Budget) (advantages : List ENNReal) :
    Error → Option ENNReal
  | .ratio numerator denominator =>
    (ratioTerms naturals numerator denominator).map fun (top, bottom) =>
      (top : ENNReal) / (bottom : ENNReal)
  | .count queries => some (budget queries : ENNReal)
  | .advantage reduction => advantages[reduction]?
  | .add left right =>
    (errorAt naturals budget advantages left).bind fun first =>
      (errorAt naturals budget advantages right).map fun second => first + second
  | .mul left right =>
    (errorAt naturals budget advantages left).bind fun first =>
      (errorAt naturals budget advantages right).map fun second => first * second
  | .squareRoot inner => (errorAt naturals budget advantages inner).map fun value =>
    value ^ (1 / 2 : ℝ)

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

/-- A constructed algorithm is within its stated counts at the scheme's naturals and a budget:
the registry has its generic part, and the part's runs of the adversary and calls of the code
part at the budget are not above the counts that the goal states. -/
def _root_.Quod.Datum.Constructed.within (naturals : List Nat) (budget : Budget)
    (constructed : Constructed Resolved) : Prop :=
  ∃ part, genericParts constructed.generic = some part ∧
    (∃ runs, countAt naturals budget constructed.runs = some runs ∧ part.runs budget ≤ runs) ∧
    ∃ calls, countAt naturals budget constructed.calls = some calls ∧ part.calls budget ≤ calls

/-- The solver that a reduction builds from a player of a game: the generic part that the
reduction names, from the face of the game to the face of the problem's game, around the
reduction's code part; none where the model has no game for the problem or the registry has no
such part. -/
noncomputable def Model.solve (model : Model vocabulary) (naturals : List Nat) (game : Game)
    (budget : Budget) (player : game.Player) (reduction : Reduction Resolved) : Option Solver :=
  match model.problem reduction.problem with
  | some problem =>
    match genericParts reduction.construction.generic with
    | some part =>
      (part.generic (Value := Val model.interpretation.carrier) game.face problem.face).map
        fun generic => ⟨problem, generic.build
          (model.call reduction.construction.code naturals problem.oracles) budget player⟩
    | none => none
  | none => none

/-- The proposition that the goal at `position` claims of `scheme` in `model`, at a registry of
deployments: the theory has the template of the goal's property, and at every budget the
template prepares the game's pieces at the registry, the scheme and the goal's constructed
algorithm, which is within its stated counts, and gives the game; for every player of the game
within the budget the goal's reductions build solvers from the player, each within its stated
counts, the goal's error has
a value at the budget and at the advantages of those solvers, and the player's advantage is not
above it. -/
def GoalStatement (deployments : Deployments) (model : Model vocabulary) (scheme : CheckedScheme)
    (position : Fin scheme.goals.length) : Prop :=
  let goal := scheme.goals[position]
  ∃ template, property goal.property = some template ∧
    ∀ budget : Budget, ∃ game, template.play deployments model scheme goal.construction budget =
        some game ∧
      (∀ constructed ∈ goal.construction, constructed.within scheme.naturals budget) ∧
      ∀ player : game.Player, game.within budget player →
        ∃ solved, goal.reductions.mapM (model.solve scheme.naturals game budget player) =
            some solved ∧
          List.Forall₂ (fun (reduction : Reduction Resolved) (built : Solver) =>
            reduction.construction.within scheme.naturals budget ∧
            ∃ counts, countsAt scheme.naturals budget reduction.counts = some counts ∧
              built.problem.within counts built.player) goal.reductions solved ∧
          ∃ bound, errorAt scheme.naturals budget
              (solved.map fun built => built.problem.advantage built.player) goal.error =
                some bound ∧
            game.advantage player ≤ bound

end

end Demonstrandum
