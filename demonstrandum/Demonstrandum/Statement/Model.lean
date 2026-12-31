module

public import Demonstrandum.Statement.Execution
public import Demonstrandum.Statement.Sampling
public import Demonstrandum.Game
public import Quod.Datum.Selection

/-!
# The model

A model is what a statement reads beside the code, as one record for the units that the code
reaches: the interpretation of their vocabulary, the draws from its coin types, the ideal
implementations by name, and the games of the problems by key. The generic games use this model. The
statement of a goal at an assembly is about the one model that the assembly gives.

The service world is total and has a public restriction. Code runs with the same state
and an additional interface to the ordered message table. A query with an incorrect
label or position stops the run with a fault. An implementation installed by a library
cannot replace this transition.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- One installed service. Its ports determine the domain of its world. -/
structure Ideal (I : Interpretation vocabulary) where
  service : ServiceName
  world : World I service.operations

abbrev Ideal.provides {I : Interpretation vocabulary} (ideal : Ideal I) : List OperationKey :=
  ideal.service.operations

/-- The ideal implementations of a list together: one world of all their interfaces. -/
def Ideal.together {I : Interpretation vocabulary} :
    (ideals : List (Ideal I)) → World I (ideals.flatMap (·.provides))
  | [] => World.none I
  | ideal :: rest => ideal.world.or (Ideal.together rest)

/-- Embed the state of the only service in a single-entry installation. -/
def Ideal.single {I : Interpretation vocabulary} (ideal : Ideal I)
    (state : ideal.world.State) : (Ideal.together [ideal]).State :=
  (state, ())

/-- A model. -/
structure Model (vocabulary : Vocabulary) where
  interpretation : Interpretation vocabulary
  sampling : Sampling interpretation
  ideals : List (Ideal interpretation)
  /-- The games of the problems that a claim may be reduced to, by key. -/
  problems : List (Key × Game)

/-- All problem games are visible to the admission check. -/
def Model.problem (model : Model vocabulary) (key : Key) : Option Game :=
  model.problems.lookup key

/-- Operations handled by the total services. -/
def Model.serviceKeys (model : Model vocabulary) : List OperationKey :=
  [Core.send.key] ++ ([Core.coin.key] ++ ([Core.sample.key] ++ model.ideals.flatMap (·.provides)))

/-- The code interface includes sends and queries. -/
def Model.provides (model : Model vocabulary) : List OperationKey :=
  model.serviceKeys ++ storeKeys vocabulary

/-- The wire, draws and installed services. -/
def Model.services (model : Model vocabulary) : World model.interpretation model.serviceKeys :=
  (World.wire model.interpretation).or
    (model.sampling.coins.or (model.sampling.samples.or (Ideal.together model.ideals)))

/-- The same services on the state shared by code and players. -/
def Model.world (model : Model vocabulary) : World model.interpretation model.serviceKeys :=
  Execution.withTable model.services

/-- Assemble the state from its observable components. Draws have no local state. -/
def Model.state (model : Model vocabulary)
    (said : List (Val model.interpretation.carrier)) (sent : List (Sent model.interpretation))
    (installed : (Ideal.together model.ideals).State) : model.world.State :=
  ⟨sent, said, (), (), installed⟩

end

end Demonstrandum
