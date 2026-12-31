module

public import Demonstrandum.Statement.GoalStatement

/-!
# The coverage of a goal by a model

A goal names what a model may lack. The code of its game asks operations, its reductions name
problems, its counts and its error read classes, and its coins are of types that have as many values
as the model gives them. A model covers the goal (`Model.covers`), at a deployment, where it has
all of these and the theory has a template of the goal's property that gives the pieces of a game.

Coverage is decided, and says nothing of security: a goal that is covered may be false. The
statement of a goal at an assembly asks for it (`Demonstrandum.Assembly.Statement`), and what
follows from it is in `Demonstrandum.Bridge.World.Coverage`.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {v : Vocabulary}

namespace Model

variable (m : Model v)

/-- The error has a value using only the scheme's naturals, the game's own counters and the
advantages of the goal's reductions. -/
def coversError (naturals : List Nat) (classes : List Key) (reductions : Nat) : Error → Bool
  | .ratio top bottom => (ratioTerms naturals top bottom).isSome
  | .count charge => classes.contains charge
  | .advantage reduction => decide (reduction < reductions)
  | .add left right | .mul left right =>
    coversError naturals classes reductions left && coversError naturals classes reductions right
  | .squareRoot inner => coversError naturals classes reductions inner

/-- A count has a value at every budget and reads a budget at the listed classes only: each
natural of it has a value at the scheme's naturals, also under a multiplier that is zero, and
each class whose queries it counts is listed. -/
def coversCount (naturals : List Nat) (classes : List Key) : Count → Bool
  | .natural value => (value.eval? naturals []).isSome
  | .queries counted => classes.contains counted
  | .add left right | .mul left right =>
    coversCount naturals classes left && coversCount naturals classes right

/-- The counts that a reduction states of its solver, between the classes of the goal's game and
the classes of the problem's game: no class is stated twice, each stated class is a class of the
problem's game, and each count is covered at the classes of the goal's game. Of a class of the
problem's game that is not stated, the solver asks nothing. -/
def coversCounts (naturals : List Nat) (source target : List Key)
    (counts : List (Key × Count)) : Bool :=
  decide (counts.map (·.1)).Nodup &&
    counts.all fun stated => target.contains stated.1 && coversCount naturals source stated.2

/-- The counts of a constructed algorithm, its runs of the adversary and its calls of the code
part, are covered at the classes of the goal's game. -/
def coversConstructed (naturals : List Nat) (classes : List Key)
    (constructed : Constructed Resolved) : Bool :=
  coversCount naturals classes constructed.runs && coversCount naturals classes constructed.calls

/-- A reduction is covered at the classes of the goal's game: the theory's registry has its
generic part, a generic part calls its code part at the scheme's naturals (`callable`), the
model has its problem, no two classes of the problem's game have one name, and the counts of its
constructed algorithm and of its solver are covered. The types of what the code part is given
and gives are not fixed here: a part states no port for a reduction. -/
def coversReduction (naturals : List Nat) (source : List Key) (reduction : Reduction Resolved) :
    Bool :=
  genericKeys.contains reduction.construction.generic &&
    callable v naturals reduction.construction.code &&
    (m.problem reduction.problem).any fun problem =>
      decide problem.names.Nodup &&
        coversConstructed naturals source reduction.construction &&
        coversCounts naturals source problem.names reduction.counts

/-- The names of the classes of a template's games at the model: the model's, and then the
game's own (`Template.named`). -/
def names (template : Template v) : List Key := m.classes.map (·.1) ++ template.ownClasses

/-- Code that the model runs at the naturals: it is checked, it takes as many naturals, and its
operations are among the model's services. -/
def runsCode (statement : Bool) (naturals : List Nat) (code : Resolved) : Bool :=
  code.checked v statement && naturals.length == code.signature.naturals &&
    Execution.covers v m.serviceKeys code

/-- **Coverage** of a goal by a model, at a deployment: the theory has the template of the goal's
property, and its preparation gives the pieces of the game at the deployment, the scheme and the
goal's constructed algorithm (`Template.prepare`), which decides every condition on the scheme and
the algorithm: the calling convention, the setup, a key generation, a generic part and the port of
its code part, and that a property that takes no algorithm is given none; the code that the game
runs is code that the model runs, each at its naturals (`Template.code`); no two classes of the game
have one name, so a budget gives each class its own number; the counts of the goal's constructed
algorithm are covered at the game's classes; each of the goal's reductions is covered
(`Model.coversReduction`): it names a part of the theory's registry and a problem of the model, its
code part is code that a generic part calls (checked, at the scheme's naturals, performing no
operation), and what it states of its algorithm and of its solver reads the budget at the game's
classes and names classes of the problem's game, each once; the goal's error has a value, counting
the game's classes; and the deployment draws every type of coin that the claim's hearer draws, where
each primitive type has as many values as the model ranks (`CheckedScheme.coinsDrawn`). A covered
goal has a game at every budget, played by a player within it
(`Demonstrandum.Template.game_of_prepared`), and each count that it states has a value at every
budget, which a budget changes at the game's classes only
(`Demonstrandum.Model.counts_of_coversConstructed`,
`Demonstrandum.Model.counts_of_coversReduction`).

The coins are asked of the model and not of the scheme alone, since the number of values of a type
is the model's: two models can rank a type differently, and each is asked at its own numbers.

Coverage does not fix that a reduction's solver exists: where a part applies between the face
of the goal's game and the face of a problem is an equality of faces, which no check of data
decides, so a covered goal with a reduction may build no solver and then claims what is false.
A goal over a channel is not covered: the verifier is asked to run alone in the model's world,
which does not answer what it hears. -/
noncomputable def covers (deployment : Deployment) (scheme : CheckedScheme)
    (position : Fin scheme.goals.length) : Bool :=
  let goal := scheme.goals[position]
  match property (vocabulary := v) goal.property with
  | none => false
  | some template =>
    match template.prepare deployment scheme goal.construction with
    | none => false
    | some pieces =>
      (template.code pieces).all (fun code => m.runsCode code.statement code.naturals code.code) &&
        decide (m.names template).Nodup &&
        goal.construction.all (coversConstructed scheme.naturals (m.names template)) &&
        goal.reductions.all (m.coversReduction scheme.naturals (m.names template)) &&
        coversError scheme.naturals (m.names template) goal.reductions.length goal.error &&
        scheme.coinsDrawn deployment m.interpretation.ranks.sizes

end Model

end

end Demonstrandum
