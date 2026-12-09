module

public import Demonstrandum.Security.Spec.World

/-!
# Games and the model

A game is who may play it, a play that ends in a bit, and the probability that a player
without skill has: nothing for a search, a half for a guess. The game keeps what it draws; a
player sees what the play gives it. A problem that a claim is reduced to and the game of a
property are both games, and a player of either is an adversary over the operations that the
game allows. So a reduction is a map of players.

A model is what a statement reads beside the code, as one record for the units that the code
reaches: the interpretation of their vocabulary, the draws from its coin types, the ideal
implementations by name, and the games of the problems by key. A statement takes the model;
it has no other argument that a claim chooses. Which model a claim may name is a rule of the
gate: the one registered for the units of the scheme.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary}

/-- A game. -/
structure Game (I : Interpretation vocabulary) where
  /-- The operations that a player may perform. -/
  allowed : Operation I → Bool
  /-- The play of a player: the game draws what it hides, runs the player and says whether the
  player won. -/
  play : Adversary I allowed → ProbComp Bool
  /-- The probability that a player without skill wins. -/
  baseline : ENNReal

/-- The advantage of a player: how far above the baseline it wins. -/
noncomputable def Game.advantage {I : Interpretation vocabulary} (game : Game I)
    (player : Adversary I game.allowed) : ENNReal :=
  Pr{let won ← game.play player}[won = true] - game.baseline

/-- An ideal implementation of a model, by name: a random oracle, a setup, the store of a kind
of oracle message. A construction of the theory (an extractor that reads the queries, a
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
  problem : Key → Option (Game interpretation)

/-- What a model answers: the verifier's coins, a role's samples, and the operations of its
ideal implementations. -/
def Model.provides (model : Model vocabulary) : List OperationKey :=
  [Core.coin.key] ++ ([Core.sample.key] ++ model.ideals.flatMap (·.provides))

/-- The world of a model: what closes a process in a game. -/
def Model.world (model : Model vocabulary) : World model.interpretation model.provides :=
  model.sampling.coins.or (model.sampling.samples.or (Ideal.together model.ideals))

end

end Demonstrandum
