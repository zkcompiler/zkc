module

public import Demonstrandum.Security.Spec.World
public import VCVio.StateSeparating.Advantage.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Games and the model

A game has the probability library's shape. It gives a player oracles, an input and a type of
output, and it has the advantage of each player. A player is typed by its game: at an input,
a computation over the game's oracles. The oracles are operations of the model that the game
allows and oracles of the game's own (an entry of a scheme to be asked, a cell of a table);
no code performs the latter, so they are no operations of a vocabulary.

Two makers of a game are here. In a game that a player wins or loses, a world answers
the oracles, the game draws what it hides and what it shows, the player runs, and a referee
that reads the world's state says whether the player won; the advantage is the probability
of that above a baseline. In a game of two worlds of one interface, the player says a bit,
and the advantage is the library's advantage of the two handlers, so the library's rules
for two handlers apply to it as they are. The advantage is the field, and not a play with a
baseline: a game of two worlds written as the guess of a hidden bit has half the advantage,
and a problem's game has to be the library's number for the library's theorems to be used.

A budget is a number for each named class of queries, and a hypothesis on a player: the
library's bound on its queries of each class of the game. It is no counter in a world.

A problem that a claim is reduced to and the game of a property are both games. So a
reduction is a map of players.

A model is what a statement reads beside the code, as one record for the units that the code
reaches: the interpretation of their vocabulary, the draws from its coin types, the ideal
implementations by name, and the games of the problems by key. A statement takes the model;
it has no other argument that a claim chooses. Which model a claim may name is a rule of the
gate: the one registered for the units of the scheme.

The store of the oracle messages is no entry of a model: it is the one world that the
interpretation gives for every kind of the vocabulary (`World.store`), and the model's world
holds it. So a run of all the roles of an interaction is closed by the model's world,
whether or not it sends an oracle message.

SKELETON: real. The run under the store is not the ideal interaction of the theory at
every process: the store answers a handle that no send replied by choice where the ideal
interaction rejects, and it names a message by its place among the messages sent where the
theory names it by its place among the handles heard. Owed: that every output of the run of
a checked description's public verifier against a prover, with its decision, under the
store from a state that holds nothing, is an output that the ideal interaction accepts on
some path; and the store's state as something that a construction of the theory reads (a
referee that resolves a handle to its payload), which an ideal implementation gives by its
name and the store, inside the model's world, does not yet.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- A game. -/
structure Game where
  Index : Type
  /-- What a player may ask. -/
  oracles : OracleSpec.{0, 0} Index
  Input : Type
  Output : Type
  /-- The named classes of the queries that are counted. -/
  classes : List (Key × (Index → Bool))
  /-- The advantage of a player. -/
  advantage : (Input → OracleComp oracles Output) → ENNReal

/-- A player of a game: at an input, a computation over the game's oracles. -/
abbrev Game.Player (game : Game) := game.Input → OracleComp game.oracles game.Output

/-- A number for each named class of queries. -/
abbrev Budget := Key → Nat

/-- A game with a player of it: what a reduction builds. -/
structure Solver where
  problem : Game
  player : problem.Player

/-- A player within a budget: at every input and for each named class of the game, it makes
at most the budget's number of queries of the class. -/
def Game.within (game : Game) (budget : Budget) (player : game.Player) : Prop :=
  ∀ input, ∀ entry ∈ game.classes,
    (player input).IsQueryBoundP (fun index => entry.2 index = true) (budget entry.1)

/-- A play that a player wins or loses. The world answers the oracles; `setup` draws what is
hidden and what is shown; the player runs at what is shown; the referee, which reads the
world's state and may draw, says whether the player won. -/
def play {Index : Type} {oracles : OracleSpec.{0, 0} Index} {State Hidden Input Output : Type}
    (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output → StateT State ProbComp Bool)
    (player : Input → OracleComp oracles Output) : ProbComp Bool :=
  (do
    let (secret, input) ← setup
    let output ← simulateQ world (player input)
    referee secret output).run' initial

/-- A game that a player wins or loses: the advantage is the probability that the player wins
a play, above the baseline (nothing for a search, a half for a guess). -/
noncomputable def Game.search {Index : Type} (oracles : OracleSpec.{0, 0} Index)
    {State Hidden Input Output : Type}
    (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output → StateT State ProbComp Bool)
    (baseline : ENNReal) (classes : List (Key × (Index → Bool))) : Game where
  Index := Index
  oracles := oracles
  Input := Input
  Output := Output
  classes := classes
  advantage := fun player =>
    Pr{let won ← play world initial setup referee player}[won = true] - baseline

/-- A game of two worlds of one interface. The player says a bit, and the advantage is the
library's advantage of the two handlers under the player. -/
noncomputable def Game.distinguish {Index : Type} (oracles : OracleSpec.{0, 0} Index)
    {Left Right : Type}
    (left : QueryImpl.Stateful unifSpec oracles Left) (leftInitial : Left)
    (right : QueryImpl.Stateful unifSpec oracles Right) (rightInitial : Right)
    (classes : List (Key × (Index → Bool))) : Game where
  Index := Index
  oracles := oracles
  Input := Unit
  Output := Bool
  classes := classes
  advantage := fun player => left.advantage leftInitial right rightInitial (player ())

/-- A player within a budget is within every budget that is not below it. -/
theorem Game.within_mono (game : Game) {small large : Budget} (below : ∀ counted, small counted ≤ large counted)
    {player : game.Player} (held : game.within small player) : game.within large player :=
  fun input entry member => (held input entry member).mono (below entry.1)

variable {vocabulary : Vocabulary}

/-- An ideal implementation of a model, by name: a random oracle, a setup. The store of the
oracle messages is none of them: the interpretation gives it. A construction of the theory (an extractor that reads the queries, a
simulator that programs the answers) finds it by its name and reads its state. -/
structure Ideal (I : Interpretation vocabulary) where
  name : Key
  provides : List OperationKey
  world : World I provides

/-- The ideal implementations of a list together: one world of all their interfaces. -/
def Ideal.together {I : Interpretation vocabulary} :
    (ideals : List (Ideal I)) → World I (ideals.flatMap (·.provides))
  | [] => World.none I
  | ideal :: rest => ideal.world.or (Ideal.together rest)

/-- A model. -/
structure Model (vocabulary : Vocabulary) where
  interpretation : Interpretation vocabulary
  sampling : Sampling interpretation
  ideals : List (Ideal interpretation)
  /-- The games of the problems that a claim may be reduced to, by key. -/
  problem : Key → Option Game

/-- What a model answers: what is said in public, the verifier's coins, a role's samples, the
send and the query of each kind of oracle message, and the operations of its ideal
implementations. -/
def Model.provides (model : Model vocabulary) : List OperationKey :=
  [Core.send.key] ++ ([Core.coin.key] ++ ([Core.sample.key] ++
    (storeKeys vocabulary ++ model.ideals.flatMap (·.provides))))

/-- The world of a model: what closes a process in a game. A run of all the roles of an
interaction is closed by it: the wire, the draws, the store of the oracle messages, and the
model's ideal implementations. -/
noncomputable def Model.world (model : Model vocabulary) :
    World model.interpretation model.provides :=
  (World.wire model.interpretation).or
    (model.sampling.coins.or (model.sampling.samples.or
      ((World.store model.interpretation).or (Ideal.together model.ideals))))

end

end Demonstrandum
