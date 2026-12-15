module

public import Demonstrandum.Statement.Assembly
public import Demonstrandum.Statement.GoalStatement

/-!
# A goal over a registry of models

A request names the units, the services and the problems of a model. The names of units do
not fix the model: two libraries of the same units can write a value of a primitive type in
two ways, each a format that reads back what it writes, and a goal can hold at the one and
fail at the other. So a statement over the valid assemblies of some names has no one truth
value. Here a name of a unit carries its arguments, which say which of its models is meant
(which format, for instance), and a registry gives the set of whole models that a request
denotes.

**The request is checked before it is interpreted.** The registry says, of each unit that it
knows, how many arguments it reads and the bound of each (`Registry.arguments`). A request is
accepted (`Registry.accepts`) where each of its units is known, has as many arguments as the
registry reads, each below its bound, and no unit is named twice. A registry that reads an
argument modulo its bound (a selector of eight bits) would read two arguments alike; with the
check, the one at or above the bound is refused, so two requests that differ are two requests
and one of them is refused before any model is consulted. The set of models depends on the
request alone (`Registry.denotes`): no goal can discard a model that does not cover it.

The registry is the one constant that gives names their meaning, and it is a parameter of the
statement, so it is visible in it. It also holds the registry of deployments of its units
(`Registry.deployments`), which reads a scheme's deployment into its generated programs: the
scheme is admitted, its programs are covered and its goal is stated at the programs that this
registry gives. A set of whole models fixes every part that a statement reads (the
interpretation, the formats, the draws, the services and the problems); a set that leaves a
part free holds the models that differ there, and the goal has to hold at each.

The statement of a goal over a registry (`Stated`) asks four things, whose failures stay apart:

- the scheme is admitted at the registry's deployments (`CheckedScheme.admitted`); else it is
  **malformed**;
- the registry accepts the request and has a set of models for it, which is inhabited; else
  the request is **refused**;
- every model in the set covers the goal (`Model.covers`): the model's services answer the
  operations of the generated programs and the relation, the theory has the property's
  template and the scheme its calling convention, the goal's constructed algorithms name
  parts of the registry and its problems are the model's, and the goal's error has a value;
  else a model **does not cover** the goal;
- the goal's statement holds at every model in the set; else the goal is **false**.

Admission and coverage say nothing of security (`Admits`); the statement without them is
`Registered`; a goal is stated exactly where it is admitted and registered
(`stated_iff_admits`).

An approved assembly is a registry of one model: its own, at the request of its names with no
argument, where the assembly is valid, with the assembly's registry of deployments: the
statement layer's readers and those that its units supply (`Assembly.registry`). The statement
of a goal at an assembly is the statement over that registry (`Assembly.statement`).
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

/-- A registry: of each unit that it knows, by name, the bound of each argument that it reads;
the set of whole models that a request denotes, or none for a request that it does not know;
and the registry of deployments of its units, which reads a scheme's deployment into its
generated programs. -/
structure Registry (v : Vocabulary) where
  arguments : UnitName → Option (List Nat)
  models : ArgumentRequest → Option (Set (Model v))
  deployments : Deployments

namespace Registry

variable (registry : Registry v)

/-- A unit of a request is in canonical form: the registry knows it, and it has as many
arguments as the registry reads, each below its bound. -/
def canonical (unit : UnitArguments) : Bool :=
  match registry.arguments unit.name with
  | some bounds => unit.arguments.length == bounds.length &&
      (unit.arguments.zip bounds).all fun (argument, bound) => decide (argument < bound)
  | none => false

/-- The registry accepts a request: each of its units is in canonical form and no unit is named
twice. -/
def accepts (request : ArgumentRequest) : Bool :=
  request.units.all registry.canonical && decide (request.units.map (·.name)).Nodup

/-- The set of models that a request denotes, where the registry accepts it: the request is
checked before the registry interprets it. -/
def denotes (request : ArgumentRequest) : Option (Set (Model v)) :=
  if registry.accepts request then registry.models request else none

end Registry

/-! ## The coverage of a goal by a model -/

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

/-- Code that the model runs at the naturals: it is checked, it takes as many naturals, and its
operations are among the model's services. -/
def runsCode (statement : Bool) (naturals : List Nat) (code : Resolved) : Bool :=
  code.checked v statement && naturals.length == code.signature.naturals &&
    Execution.covers v m.serviceKeys code

/-- **Coverage** of a goal by a model, at a registry of deployments: the theory has the
template of the goal's property, and the signing oracle of unforgeability runs a prover that
the model runs, with the signer's convention; the generated verifier, the relation and the keys
are code that the model runs at the scheme's naturals (the keys after them at the addresses of
the setup's roles); the scheme has the calling convention of the games, and of the prover where
the property runs it; a property that takes an algorithm has one; the goal's constructed
algorithms name parts of the theory's registry and its problems are the model's; and the goal's
error has a value, counting the model's classes and the game's own. A goal over a channel is
not covered: the verifier is asked to run alone in the model's world, which does not answer
what it hears. -/
def covers (deployments : Deployments) (scheme : CheckedScheme)
    (position : Fin scheme.goals.length) : Bool :=
  let goal := scheme.goals[position]
  (templated.contains goal.property &&
      (goal.property != Property.unforgeability ||
        ((scheme.signingInputs v deployments).isSome &&
          (scheme.prover v deployments).any (m.runsCode false scheme.naturals)))) &&
    (scheme.verifier v deployments).any (m.runsCode false scheme.naturals) &&
    m.runsCode true scheme.naturals scheme.relation &&
    (scheme.keys v).all (m.runsCode false (scheme.naturals ++ List.range scheme.setupRoles)) &&
    (scheme.inputs v deployments).isSome &&
    (goal.property != Property.completeness ||
      ((scheme.proverInputs v deployments).isSome &&
        (scheme.prover v deployments).any (m.runsCode false scheme.naturals))) &&
    (goal.property != Property.knowledge || goal.construction.isSome) &&
    goal.construction.all (fun constructed => genericKeys.contains constructed.generic) &&
    goal.reductions.all (fun reduction =>
      genericKeys.contains reduction.construction.generic &&
        (m.problem reduction.problem).isSome) &&
    coversError scheme.naturals (m.classes.map (·.1) ++ ownClasses goal.property)
      goal.reductions.length goal.error

end Model

/-! ## The statement -/

/-- The statement of a goal over a registry, without admission: the registry denotes a set of
models at the request, the set is inhabited, and the goal's statement holds at every model in
it. -/
def Registered (registry : Registry v) (request : ArgumentRequest) (scheme : CheckedScheme)
    (position : Fin scheme.goals.length) : Prop :=
  ∃ models, registry.denotes request = some models ∧ models.Nonempty ∧
    ∀ model ∈ models, GoalStatement registry.deployments model scheme position

/-- Admission of a goal over a registry, which says nothing of security: the scheme is
admitted, the registry denotes a set of models at the request, the set is inhabited, and every
model in it covers the goal. -/
def Admits (registry : Registry v) (request : ArgumentRequest) (scheme : CheckedScheme)
    (position : Fin scheme.goals.length) : Prop :=
  scheme.admitted v registry.deployments = true ∧ ∃ models,
    registry.denotes request = some models ∧ models.Nonempty ∧
      ∀ model ∈ models, model.covers registry.deployments scheme position = true

/-- **The statement of a goal over a registry**: the scheme is admitted, the registry denotes
a set of models at the request, the set is inhabited, and at every model in it the model covers
the goal and the goal's statement holds. -/
def Stated (registry : Registry v) (request : ArgumentRequest) (scheme : CheckedScheme)
    (position : Fin scheme.goals.length) : Prop :=
  scheme.admitted v registry.deployments = true ∧ ∃ models,
    registry.denotes request = some models ∧ models.Nonempty ∧
      ∀ model ∈ models, model.covers registry.deployments scheme position = true ∧
        GoalStatement registry.deployments model scheme position

/-- The registry of an approved assembly: it knows the units of the assembly's names and reads
no argument of them; its one model, at the request of its names with no argument, where the
assembly is valid; it knows no other request; and its registry of deployments is the
assembly's. -/
def Assembly.registry (a : Assembly v) : Registry v where
  arguments := fun name => if a.names.units.contains name then some [] else none
  models := fun request =>
    if request = .ofNames a.names ∧ a.valid = true then some {a.model} else none
  deployments := a.deployments

/-- The statement of a goal at an approved assembly and a request of names: the statement over
the registry of the assembly, at the names with no argument. -/
def Assembly.statement (a : Assembly v) (request : ModelRequest) (scheme : CheckedScheme)
    (position : Fin scheme.goals.length) : Prop :=
  Stated a.registry (.ofNames request) scheme position

variable {registry : Registry v} {request : ArgumentRequest} {scheme : CheckedScheme}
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

/-- A request that the check refuses denotes nothing, whatever the registry's models are. -/
theorem Registry.denotes_of_refused (refused : registry.accepts request = false) :
    registry.denotes request = none := by
  simp [Registry.denotes, refused]

/-- A request that the check accepts denotes what the registry's models give it. -/
theorem Registry.denotes_of_accepts (accepted : registry.accepts request = true) :
    registry.denotes request = registry.models request := by
  simp [Registry.denotes, accepted]

/-- A goal over a registry with admission is registered. -/
theorem Stated.registered (stated : Stated registry request scheme position) :
    Registered registry request scheme position :=
  let ⟨_, models, found, inhabited, holds⟩ := stated
  ⟨models, found, inhabited, fun model member => (holds model member).2⟩

/-- A goal over a registry with admission is admitted. -/
theorem Stated.admits (stated : Stated registry request scheme position) :
    Admits registry request scheme position :=
  let ⟨admitted, models, found, inhabited, holds⟩ := stated
  ⟨admitted, models, found, inhabited, fun model member => (holds model member).1⟩

/-- A goal is stated exactly where it is admitted and registered. -/
theorem stated_iff_admits :
    Stated registry request scheme position ↔
      Admits registry request scheme position ∧ Registered registry request scheme position := by
  constructor
  · exact fun stated => ⟨stated.admits, stated.registered⟩
  · rintro ⟨⟨admitted, models, found, inhabited, covers⟩, others, same, _, holds⟩
    rw [found, Option.some.injEq] at same
    subst same
    exact ⟨admitted, models, found, inhabited, fun model member =>
      ⟨covers model member, holds model member⟩⟩

/-- At a request that the registry denotes, the goal is registered exactly where the set is
inhabited and the goal's statement holds at every model in it. -/
theorem registered_iff (found : registry.denotes request = some models) :
    Registered registry request scheme position ↔
      models.Nonempty ∧
        ∀ model ∈ models, GoalStatement registry.deployments model scheme position := by
  constructor
  · rintro ⟨given, same, inhabited, holds⟩
    rw [found, Option.some.injEq] at same
    subst same
    exact ⟨inhabited, holds⟩
  · rintro ⟨inhabited, holds⟩
    exact ⟨models, found, inhabited, holds⟩

/-- At a request that the registry denotes, a goal is stated exactly where the scheme is
admitted, the set is inhabited, and every model in it covers the goal and states it. -/
theorem stated_iff (found : registry.denotes request = some models) :
    Stated registry request scheme position ↔
      scheme.admitted v registry.deployments = true ∧ models.Nonempty ∧ ∀ model ∈ models,
        model.covers registry.deployments scheme position = true ∧
          GoalStatement registry.deployments model scheme position := by
  constructor
  · rintro ⟨admitted, given, same, inhabited, holds⟩
    rw [found, Option.some.injEq] at same
    subst same
    exact ⟨admitted, inhabited, holds⟩
  · rintro ⟨admitted, inhabited, holds⟩
    exact ⟨admitted, models, found, inhabited, holds⟩

/-- **A malformed scheme** states no goal. -/
theorem not_stated_of_malformed (malformed : scheme.admitted v registry.deployments = false) :
    ¬ Stated registry request scheme position := fun stated => by
  rw [stated.1] at malformed
  cases malformed

/-- **A refused request** registers no goal. -/
theorem not_registered_of_refused (refused : registry.denotes request = none) :
    ¬ Registered registry request scheme position := by
  rintro ⟨_, found, _⟩
  rw [refused] at found
  cases found

/-- A refused request states no goal. -/
theorem not_stated_of_refused (refused : registry.denotes request = none) :
    ¬ Stated registry request scheme position :=
  fun stated => not_registered_of_refused refused stated.registered

/-- **A model that does not cover** the goal, in the set, refutes the goal. -/
theorem not_stated_of_uncovered (found : registry.denotes request = some models) {model : Model v}
    (member : model ∈ models)
    (uncovered : model.covers registry.deployments scheme position = false) :
    ¬ Stated registry request scheme position := fun stated => by
  rw [((stated_iff found).mp stated).2.2 model member |>.1] at uncovered
  cases uncovered

/-- **A goal that is false** at a model in the set is not registered. -/
theorem not_registered_of_false (found : registry.denotes request = some models)
    {model : Model v} (member : model ∈ models)
    (fails : ¬ GoalStatement registry.deployments model scheme position) :
    ¬ Registered registry request scheme position :=
  fun registered => fails (((registered_iff found).mp registered).2 model member)

/-- A goal that is false at a model in the set is not stated. -/
theorem not_stated_of_false (found : registry.denotes request = some models) {model : Model v}
    (member : model ∈ models) (fails : ¬ GoalStatement registry.deployments model scheme position) :
    ¬ Stated registry request scheme position :=
  fun stated => not_registered_of_false found member fails stated.registered

/-- Where the registry denotes one model, the goal is registered exactly where its statement
holds at that model. -/
theorem registered_singleton_iff {model : Model v}
    (found : registry.denotes request = some {model}) :
    Registered registry request scheme position ↔
      GoalStatement registry.deployments model scheme position := by
  rw [registered_iff found]
  constructor
  · rintro ⟨_, holds⟩
    exact holds model rfl
  · intro holds
    exact ⟨⟨model, rfl⟩, fun other member => by rw [member]; exact holds⟩

/-- Where the registry denotes one model, the goal is stated exactly where the scheme is
admitted, the model covers the goal, and the goal's statement holds at the model. -/
theorem stated_singleton_iff {model : Model v} (found : registry.denotes request = some {model}) :
    Stated registry request scheme position ↔
      scheme.admitted v registry.deployments = true ∧
        model.covers registry.deployments scheme position = true ∧
          GoalStatement registry.deployments model scheme position := by
  rw [stated_iff found]
  constructor
  · rintro ⟨admitted, _, holds⟩
    exact ⟨admitted, holds model rfl⟩
  · rintro ⟨admitted, holds⟩
    exact ⟨admitted, ⟨model, rfl⟩, fun other member => by rw [member]; exact holds⟩

/-- The registry of an assembly accepts the request of its names with no argument where the
names name no unit twice. -/
theorem Assembly.accepts_ofNames (a : Assembly v) (distinct : (a.names.units).Nodup) :
    a.registry.accepts (.ofNames a.names) = true := by
  simp only [Registry.accepts, ArgumentRequest.ofNames, Bool.and_eq_true, List.all_eq_true,
    List.mem_map]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨name, member, rfl⟩
    simp [Registry.canonical, Assembly.registry, member]
  · simpa [List.map_map, Function.comp_def] using distinct

/-- The registry of an assembly at a request of names with no argument, where it accepts it:
the assembly's model where the names are the assembly's and the assembly is valid, and none
otherwise. -/
theorem Assembly.registry_ofNames (a : Assembly v) (names : ModelRequest)
    (accepted : a.registry.accepts (.ofNames names) = true) :
    a.registry.denotes (.ofNames names) =
      if names = a.names ∧ a.valid = true then some {a.model} else none := by
  rw [Registry.denotes_of_accepts accepted]
  simp only [Assembly.registry, ArgumentRequest.ofNames_inj]

end

end Demonstrandum
