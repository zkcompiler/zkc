module

public import Demonstrandum.Security.Spec.World
public import Demonstrandum.Game

/-!
# The model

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
