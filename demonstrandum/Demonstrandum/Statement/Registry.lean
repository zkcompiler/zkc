module

public import Demonstrandum.Statement.Selection

/-!
# A goal over a registry of models

A request names the units, the services and the problems of a model. The names of units do
not fix the model: two libraries of the same units can write a value of a primitive type in
two ways, each a format that reads back what it writes, and a goal can hold at the one and
fail at the other. So a statement over the valid assemblies of some names has no one truth
value. Here a name of a unit carries its arguments, which say which of its models is meant
(which format, for instance), and a registry gives the set of whole models that a request
denotes.

The registry is the one constant that gives names their meaning, and it is a parameter of the
statement, so it is visible in it. A set of whole models fixes every part that a statement
reads (the interpretation, the formats, the draws, the services and the problems); a set
that leaves a part free holds the models that differ there, and the goal has to hold at each.
One model in the set at which the goal's statement fails refutes the goal, and a request
that the registry does not know states nothing: a name without the arguments that the
registry reads is such a request.

The statement of a goal over a registry (`Stated`) asks four things. The scheme is well
formed: its goals carry one relation, which belongs to the scheme; the input check of the
games asks the rest of what a scheme owes, a verifier that returns the empty tuple and no key
generation. The registry knows the request. Its set of models is inhabited. At every model of
the set the model covers the goal (`Model.coversGoal`) and the goal's statement holds. It is
two parts with names of their own: admission (`Admits`), which is the well-formedness, the
known request and the coverage and says nothing of security, and the statement without them
(`Registered`). A goal is stated exactly where it is admitted and registered
(`stated_iff_admits`), so a goal that fails has failed in one of them by name.

An approved assembly is a registry of one model: its own, at the request of its names with no
argument, where the assembly is valid (`Assembly.registry`). The statement of a goal at an
assembly is the statement over that registry (`Assembly.statement`), so selection by names is
an instance of the registry and asks what the registry asks.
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

/-- A request of names as a request whose names of units carry no argument. -/
def ArgumentRequest.ofNames (request : ModelRequest) : ArgumentRequest :=
  ⟨request.units.map fun name => ⟨name, []⟩, request.services, request.problems⟩

/-- A registry: the set of whole models that a request denotes, or none for a request that it
does not know. -/
abbrev Registry (v : Vocabulary) := ArgumentRequest → Option (Set (Model v))

/-- The statement of a goal over a registry, without admission: the registry has a set of
models for the request, the set is inhabited, and the goal's statement holds at every model in
it. -/
def Registered (registry : Registry v) (request : ArgumentRequest) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length) : Prop :=
  ∃ models, registry request = some models ∧ models.Nonempty ∧
    ∀ model ∈ models, GoalStatement model scheme position

/-- A scheme has one relation: every goal of it carries the same relation. The relation
belongs to the scheme, and its goals are claims of their properties about that one relation:
soundness about the claims that it relates to no witness, completeness about the claims and
witnesses that it relates. The datum holds a relation in each goal, so a scheme is well formed
for a statement where those relations are one. -/
def oneRelation (scheme : Scheme Resolved) : Prop :=
  ∃ relation : Resolved, ∀ goal ∈ scheme.goals, goal.relation = relation

/-- Admission of a goal over a registry, which says nothing of security: the scheme has one
relation, the registry has a set of models for the request, the set is inhabited, and every
model in it covers the goal. -/
def Admits (registry : Registry v) (request : ArgumentRequest) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length) : Prop :=
  oneRelation scheme ∧ ∃ models, registry request = some models ∧ models.Nonempty ∧
    ∀ model ∈ models, model.coversGoal scheme position = true

/-- The statement of a goal over a registry with admission: the scheme has one relation, the
registry has a set of models for the request, the set is inhabited, and at every model in it
the model covers the goal and the goal's statement holds. -/
def Stated (registry : Registry v) (request : ArgumentRequest) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length) : Prop :=
  oneRelation scheme ∧ ∃ models, registry request = some models ∧ models.Nonempty ∧
    ∀ model ∈ models, model.coversGoal scheme position = true ∧
      GoalStatement model scheme position

/-- The registry of an approved assembly: its one model, at the request of its names with no
argument, where the assembly is valid; it knows no other request. -/
def Assembly.registry (a : Assembly v) : Registry v := fun request =>
  if request = .ofNames a.names ∧ a.valid = true then some {a.model} else none

/-- The statement of a goal at an approved assembly and a request of names: the statement over
the registry of the assembly, at the names with no argument. -/
def Assembly.statement (a : Assembly v) (request : ModelRequest) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length) : Prop :=
  Stated a.registry (.ofNames request) scheme position

variable {registry : Registry v} {request : ArgumentRequest} {scheme : Scheme Resolved}
  {position : Fin scheme.goals.length} {models : Set (Model v)}

/-- The names of a request of names with no argument are those names. -/
theorem ArgumentRequest.names_ofNames (names : ModelRequest) :
    (ArgumentRequest.ofNames names).names = names := by
  obtain ⟨units, services, problems⟩ := names
  simp [ArgumentRequest.names, ArgumentRequest.ofNames, Function.comp_def]

/-- Two requests of names with no argument are one exactly where the names are. -/
theorem ArgumentRequest.ofNames_inj {names other : ModelRequest} :
    ArgumentRequest.ofNames names = ArgumentRequest.ofNames other ↔ names = other :=
  ⟨fun same => by rw [← names_ofNames names, same, names_ofNames], congrArg _⟩

/-- A goal over a registry with admission is registered. -/
theorem Stated.registered (stated : Stated registry request scheme position) :
    Registered registry request scheme position :=
  let ⟨_, models, found, inhabited, holds⟩ := stated
  ⟨models, found, inhabited, fun model member => (holds model member).2⟩

/-- A goal over a registry with admission is admitted. -/
theorem Stated.admits (stated : Stated registry request scheme position) :
    Admits registry request scheme position :=
  let ⟨one, models, found, inhabited, holds⟩ := stated
  ⟨one, models, found, inhabited, fun model member => (holds model member).1⟩

/-- A goal is stated exactly where it is admitted and registered. -/
theorem stated_iff_admits :
    Stated registry request scheme position ↔
      Admits registry request scheme position ∧ Registered registry request scheme position := by
  constructor
  · exact fun stated => ⟨stated.admits, stated.registered⟩
  · rintro ⟨⟨one, models, found, inhabited, covers⟩, others, same, _, holds⟩
    rw [found, Option.some.injEq] at same
    subst same
    exact ⟨one, models, found, inhabited, fun model member =>
      ⟨covers model member, holds model member⟩⟩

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

/-- At a request that the registry knows, a goal is stated exactly where the scheme has one
relation, the set is inhabited, and every model in it covers the goal and states it. -/
theorem stated_iff (found : registry request = some models) :
    Stated registry request scheme position ↔
      oneRelation scheme ∧ models.Nonempty ∧ ∀ model ∈ models,
        model.coversGoal scheme position = true ∧ GoalStatement model scheme position := by
  constructor
  · rintro ⟨one, given, same, inhabited, holds⟩
    rw [found, Option.some.injEq] at same
    subst same
    exact ⟨one, inhabited, holds⟩
  · rintro ⟨one, inhabited, holds⟩
    exact ⟨one, models, found, inhabited, holds⟩

/-- A request that the registry does not know registers no goal. -/
theorem not_registered_of_none (refused : registry request = none) :
    ¬ Registered registry request scheme position := by
  rintro ⟨_, found, _⟩
  rw [refused] at found
  cases found

/-- A request that the registry does not know states no goal. -/
theorem not_stated_of_none (refused : registry request = none) :
    ¬ Stated registry request scheme position :=
  fun stated => not_registered_of_none refused stated.registered

/-- A model in the set at which the goal's statement fails refutes the goal. -/
theorem not_registered_of_fails (found : registry request = some models) {model : Model v}
    (member : model ∈ models) (fails : ¬ GoalStatement model scheme position) :
    ¬ Registered registry request scheme position :=
  fun registered => fails (((registered_iff found).mp registered).2 model member)

/-- A model in the set that does not cover the goal refutes the goal. -/
theorem not_stated_of_uncovered (found : registry request = some models) {model : Model v}
    (member : model ∈ models) (uncovered : model.coversGoal scheme position = false) :
    ¬ Stated registry request scheme position := fun stated => by
  rw [((stated_iff found).mp stated).2.2 model member |>.1] at uncovered
  cases uncovered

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

/-- Where the registry pins one model, the goal is stated exactly where the scheme has one
relation, the model covers the goal, and the goal's statement holds at the model. -/
theorem stated_singleton_iff {model : Model v} (found : registry request = some {model}) :
    Stated registry request scheme position ↔
      oneRelation scheme ∧ model.coversGoal scheme position = true ∧
        GoalStatement model scheme position := by
  rw [stated_iff found]
  constructor
  · rintro ⟨one, _, holds⟩
    exact ⟨one, holds model rfl⟩
  · rintro ⟨one, holds⟩
    exact ⟨one, ⟨model, rfl⟩, fun other member => by rw [member]; exact holds⟩

/-- The registry of an assembly at a request of names with no argument: the assembly's model
where the names are the assembly's and the assembly is valid, and none otherwise. -/
theorem Assembly.registry_ofNames (a : Assembly v) (names : ModelRequest) :
    a.registry (.ofNames names) =
      if names = a.names ∧ a.valid = true then some {a.model} else none := by
  unfold Assembly.registry
  simp only [ArgumentRequest.ofNames_inj]

end

end Demonstrandum
