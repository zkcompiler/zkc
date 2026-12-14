module

public import Demonstrandum.Statement.GoalStatement

/-!
# A goal over a registry of models

A request names the units, the services and the problems of a model. The names of units do
not fix the model: two libraries of the same units can write a value of a primitive type in
two ways, each a format that reads back what it writes, and a goal can hold at the one and
fail at the other. So a statement over the valid assemblies of some names has no one truth
value. Here a name of a unit carries its arguments, which say which of its models is meant
(which format, for instance), and a registry gives the set of whole models that a request
denotes. A goal is registered where the registry has a set for the request, the set is
inhabited, and the goal's statement holds at every model in it.

The registry is the one constant that gives names their meaning, and it is a parameter of the
statement, so it is visible in it. A set of whole models fixes every part that a statement
reads (the interpretation, the formats, the draws, the services and the problems); a set
that leaves a part free holds the models that differ there, and the goal has to hold at each.
One model in the set at which the goal's statement fails refutes the goal, and a request
that the registry does not know registers nothing: a name without the arguments that the
registry reads is such a request.

This is added beside the selection of a model by an approved assembly
(`Demonstrandum.Statement.Selection`), which it does not change.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {v : Vocabulary}

/-- The name of a unit with the naturals that the name carries: which of the unit's models is
meant. -/
structure UnitArguments where
  name : UnitName
  arguments : List Nat
  deriving DecidableEq

/-- A request whose names of units carry their arguments: the units, the services and the
problems of a model, by name. It is data, with no place to supply an implementation. -/
structure ArgumentRequest where
  units : List UnitArguments
  services : List ServiceName
  problems : List Key
  deriving DecidableEq

/-- The names of a request, without the arguments of its units. -/
def ArgumentRequest.names (request : ArgumentRequest) : ModelRequest :=
  ⟨request.units.map (·.name), request.services, request.problems⟩

/-- A registry: the set of whole models that a request denotes, or none for a request that it
does not know. -/
abbrev Registry (v : Vocabulary) := ArgumentRequest → Option (Set (Model v))

/-- The statement of a goal over a registry: the registry has a set of models for the request,
the set is inhabited, and the goal's statement holds at every model in it. -/
def Registered (registry : Registry v) (request : ArgumentRequest) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length) : Prop :=
  ∃ models, registry request = some models ∧ models.Nonempty ∧
    ∀ model ∈ models, GoalStatement model scheme position

variable {registry : Registry v} {request : ArgumentRequest} {scheme : Scheme Resolved}
  {position : Fin scheme.goals.length} {models : Set (Model v)}

/-- At a request that the registry knows, the goal is registered exactly where the set is
inhabited and the goal's statement holds at every model in it. -/
theorem registered_iff (found : registry request = some models) :
    Registered registry request scheme position ↔
      models.Nonempty ∧ ∀ model ∈ models, GoalStatement model scheme position := by
  constructor
  · rintro ⟨given, same, inhabited, holds⟩
    rw [found, Option.some.injEq] at same
    subst same
    exact ⟨inhabited, holds⟩
  · rintro ⟨inhabited, holds⟩
    exact ⟨models, found, inhabited, holds⟩

/-- A request that the registry does not know registers no goal. -/
theorem not_registered_of_none (refused : registry request = none) :
    ¬ Registered registry request scheme position := by
  rintro ⟨_, found, _⟩
  rw [refused] at found
  cases found

/-- A model in the set at which the goal's statement fails refutes the goal. -/
theorem not_registered_of_fails (found : registry request = some models) {model : Model v}
    (member : model ∈ models) (fails : ¬ GoalStatement model scheme position) :
    ¬ Registered registry request scheme position :=
  fun registered => fails (((registered_iff found).mp registered).2 model member)

/-- Where the registry pins one model, the goal is registered exactly where its statement
holds at that model. -/
theorem registered_singleton_iff {model : Model v} (found : registry request = some {model}) :
    Registered registry request scheme position ↔ GoalStatement model scheme position := by
  rw [registered_iff found]
  constructor
  · rintro ⟨_, holds⟩
    exact holds model rfl
  · intro holds
    exact ⟨⟨model, rfl⟩, fun other member => by rw [member]; exact holds⟩

end

end Demonstrandum
