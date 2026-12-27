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
statement, so it is visible in it. So is the deployment (`Demonstrandum.Deployment`): the scheme is
admitted, its programs are covered and its goal is stated at the programs that the deployment makes.
A set of whole models fixes every part that a statement reads of the world (the interpretation, the
formats, the draws, the services and the problems); a set that leaves a part free holds the models
that differ there, and the goal has to hold at each.

The statement of a goal over a registry (`Stated`) asks four things, whose failures stay apart:

- the scheme is admitted at the deployment (`CheckedScheme.admitted`); else it is **malformed**;
- the registry accepts the request and has a set of models for it, which is inhabited; else
  the request is **refused**;
- every model in the set covers the goal (`Model.covers`): the theory has the property's
  template and its preparation gives the game's pieces at the scheme and the goal's constructed
  algorithm, the model runs the code that the game runs, the goal's reductions name parts of
  the registry and its problems are the model's, the goal's error has a value, and every type of
  coin that the scheme draws can be drawn at the model's own numbers of values; else a model
  **does not cover** the goal;
- the goal's statement holds at every model in the set; else the goal is **false**.

Admission and coverage say nothing of security (`Admits`); the statement without them is
`Registered`; a goal is stated exactly where it is admitted and registered
(`stated_iff_admits`).

An approved assembly is a registry of one model: its own, at the request of its names with no
argument, where the assembly is valid (`Assembly.registry`). The statement of a goal at an assembly
is the statement over that registry (`Assembly.statement`).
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

/-- A registry: of each unit that it knows, by name, the bound of each argument that it reads; and
the set of whole models that a request denotes, or none for a request that it does not know. -/
structure Registry (v : Vocabulary) where
  arguments : UnitName → Option (List Nat)
  models : ArgumentRequest → Option (Set (Model v))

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
is the model's: two models of one set can rank a type differently, and each is asked at its own
numbers.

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

/-! ## The statement -/

/-- The statement of a goal over a registry at a deployment, without admission: the registry denotes
a set of models at the request, the set is inhabited, and the goal's statement holds at every model
in it. -/
def Registered (registry : Registry v) (deployment : Deployment) (request : ArgumentRequest)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length) : Prop :=
  ∃ models, registry.denotes request = some models ∧ models.Nonempty ∧
    ∀ model ∈ models, GoalStatement deployment model scheme position

/-- Admission of a goal over a registry at a deployment, which says nothing of security: the scheme
is admitted, the registry denotes a set of models at the request, the set is inhabited, and every
model in it covers the goal. -/
def Admits (registry : Registry v) (deployment : Deployment) (request : ArgumentRequest)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length) : Prop :=
  scheme.admitted v deployment = true ∧ ∃ models,
    registry.denotes request = some models ∧ models.Nonempty ∧
      ∀ model ∈ models, model.covers deployment scheme position = true

/-- **The statement of a goal over a registry**, at a deployment: the scheme is admitted, the
registry denotes a set of models at the request, the set is inhabited, and at every model in it the
model covers the goal and the goal's statement holds. -/
def Stated (registry : Registry v) (deployment : Deployment) (request : ArgumentRequest)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length) : Prop :=
  scheme.admitted v deployment = true ∧ ∃ models,
    registry.denotes request = some models ∧ models.Nonempty ∧
      ∀ model ∈ models, model.covers deployment scheme position = true ∧
        GoalStatement deployment model scheme position

/-- The registry of an approved assembly: it knows the units of the assembly's names and reads no
argument of them; its one model, at the request of its names with no argument, where the assembly is
valid; and it knows no other request. -/
def Assembly.registry (a : Assembly v) : Registry v where
  arguments := fun name => if a.names.units.contains name then some [] else none
  models := fun request =>
    if request = .ofNames a.names ∧ a.valid = true then some {a.model} else none

/-- The statement of a goal at an approved assembly, a deployment and a request of names: the
statement over the registry of the assembly, at the names with no argument. -/
def Assembly.statement (a : Assembly v) (deployment : Deployment) (request : ModelRequest)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length) : Prop :=
  Stated a.registry deployment (.ofNames request) scheme position

variable {registry : Registry v} {deployment : Deployment} {request : ArgumentRequest}
  {scheme : CheckedScheme} {position : Fin scheme.goals.length} {models : Set (Model v)}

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
theorem Stated.registered (stated : Stated registry deployment request scheme position) :
    Registered registry deployment request scheme position :=
  let ⟨_, models, found, inhabited, holds⟩ := stated
  ⟨models, found, inhabited, fun model member => (holds model member).2⟩

/-- A goal over a registry with admission is admitted. -/
theorem Stated.admits (stated : Stated registry deployment request scheme position) :
    Admits registry deployment request scheme position :=
  let ⟨admitted, models, found, inhabited, holds⟩ := stated
  ⟨admitted, models, found, inhabited, fun model member => (holds model member).1⟩

/-- A goal is stated exactly where it is admitted and registered. -/
theorem stated_iff_admits :
    Stated registry deployment request scheme position ↔
      Admits registry deployment request scheme position ∧
        Registered registry deployment request scheme position := by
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
    Registered registry deployment request scheme position ↔
      models.Nonempty ∧
        ∀ model ∈ models, GoalStatement deployment model scheme position := by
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
    Stated registry deployment request scheme position ↔
      scheme.admitted v deployment = true ∧ models.Nonempty ∧ ∀ model ∈ models,
        model.covers deployment scheme position = true ∧
          GoalStatement deployment model scheme position := by
  constructor
  · rintro ⟨admitted, given, same, inhabited, holds⟩
    rw [found, Option.some.injEq] at same
    subst same
    exact ⟨admitted, inhabited, holds⟩
  · rintro ⟨admitted, inhabited, holds⟩
    exact ⟨admitted, models, found, inhabited, holds⟩

/-- **A malformed scheme** states no goal. -/
theorem not_stated_of_malformed (malformed : scheme.admitted v deployment = false) :
    ¬ Stated registry deployment request scheme position := fun stated => by
  rw [stated.1] at malformed
  cases malformed

/-- **A refused request** registers no goal. -/
theorem not_registered_of_refused (refused : registry.denotes request = none) :
    ¬ Registered registry deployment request scheme position := by
  rintro ⟨_, found, _⟩
  rw [refused] at found
  cases found

/-- A refused request states no goal. -/
theorem not_stated_of_refused (refused : registry.denotes request = none) :
    ¬ Stated registry deployment request scheme position :=
  fun stated => not_registered_of_refused refused stated.registered

/-- **A model that does not cover** the goal, in the set, refutes the goal. -/
theorem not_stated_of_uncovered (found : registry.denotes request = some models) {model : Model v}
    (member : model ∈ models)
    (uncovered : model.covers deployment scheme position = false) :
    ¬ Stated registry deployment request scheme position := fun stated => by
  rw [((stated_iff found).mp stated).2.2 model member |>.1] at uncovered
  cases uncovered

/-- **A goal that is false** at a model in the set is not registered. -/
theorem not_registered_of_false (found : registry.denotes request = some models)
    {model : Model v} (member : model ∈ models)
    (fails : ¬ GoalStatement deployment model scheme position) :
    ¬ Registered registry deployment request scheme position :=
  fun registered => fails (((registered_iff found).mp registered).2 model member)

/-- A goal that is false at a model in the set is not stated. -/
theorem not_stated_of_false (found : registry.denotes request = some models) {model : Model v}
    (member : model ∈ models) (fails : ¬ GoalStatement deployment model scheme position) :
    ¬ Stated registry deployment request scheme position :=
  fun stated => not_registered_of_false found member fails stated.registered

/-- Where the registry denotes one model, the goal is registered exactly where its statement
holds at that model. -/
theorem registered_singleton_iff {model : Model v}
    (found : registry.denotes request = some {model}) :
    Registered registry deployment request scheme position ↔
      GoalStatement deployment model scheme position := by
  rw [registered_iff found]
  constructor
  · rintro ⟨_, holds⟩
    exact holds model rfl
  · intro holds
    exact ⟨⟨model, rfl⟩, fun other member => by rw [member]; exact holds⟩

/-- Where the registry denotes one model, the goal is stated exactly where the scheme is
admitted, the model covers the goal, and the goal's statement holds at the model. -/
theorem stated_singleton_iff {model : Model v} (found : registry.denotes request = some {model}) :
    Stated registry deployment request scheme position ↔
      scheme.admitted v deployment = true ∧
        model.covers deployment scheme position = true ∧
          GoalStatement deployment model scheme position := by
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
