module

public import Demonstrandum.Game
public import Quod.Datum.Key

/-!
# Constructed algorithms and the registry of generic parts

An algorithm that a goal needs (the solver of a reduction, an extractor) is constructed: a
generic part of the theory around a code part of the scheme. A generic part reaches the
adversary only by runs, each from a state of its own handler that it gives (so a rewinding is
a run from a state it kept), and the code part only by calls. Its counts are strict: they bound
every path of it, at every budget of the adversary, and they are in its type
(`Generic.runs_within`, `Generic.calls_within`).

A goal names a generic part by its key in the theory's registry (`genericParts`), which is
read once: a statement cannot supply a construction of its own, and a key that the registry
does not have builds nothing. The registry holds:

- `identity`: the adversary itself, run once, its queries passed on; a player of a game is a
  player of every game of the same face;
- `straightLine`: the code part called once on what the target is given, with no run of the
  adversary: a straight-line extractor that is code.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-- What a player is given and asks and what it gives, without an advantage. -/
structure Face where
  Index : Type
  oracles : OracleSpec.{0, 0} Index
  Input : Type
  Output : Type

/-- A player of a face. -/
abbrev Face.Player (face : Face) := face.Input → OracleComp face.oracles face.Output

/-- The face of a game. -/
def Game.face (game : Game) : Face :=
  ⟨game.Index, game.oracles, game.Input, game.Output⟩

/-- The runs of an adversary of `source`: at an input and a state of the construction's
handler, a run to its end, with the state after it. -/
abbrev Runs (source : Face) (State : Type) : OracleSpec.{0, 0} (source.Input × State) :=
  fun _ => source.Output × State

/-- The code part's interface: universal values in, a value or no value out. -/
abbrev Call (Value : Type) : OracleSpec.{0, 0} (List Value) := fun _ => Option Value

/-- A generic part from players of `source` to players of `target` around a code part. -/
structure Generic (source target : Face) (Value : Type) where
  State : Type
  /-- How the part answers the adversary's queries in a run, from its state. -/
  answer : QueryImpl source.oracles (StateT State (OracleComp (target.oracles + Call Value)))
  /-- The part, at a budget of the adversary and an input of the target. -/
  main : Budget → target.Input →
    OracleComp ((target.oracles + Call Value) + Runs source State) target.Output
  /-- How many runs of the adversary, at a budget of the adversary. -/
  runs : Budget → Nat
  /-- How many calls of the code part, at a budget of the adversary. -/
  calls : Budget → Nat
  runs_within : ∀ budget input,
    IsQueryBoundP (main budget input) (fun index => index.isRight = true) (runs budget)
  calls_within : ∀ budget input,
    IsQueryBoundP (main budget input)
      (fun index => (Sum.elim (fun inner => inner.isRight) (fun _ => false) index) = true)
      (calls budget)

/-- The player that a generic part builds from an adversary and the code part's meaning. -/
def Generic.build {source target : Face} {Value : Type} (generic : Generic source target Value)
    (call : QueryImpl (Call Value) (OracleComp target.oracles)) (budget : Budget)
    (adversary : source.Player) : target.Player := fun input =>
  let inner : QueryImpl (target.oracles + Call Value) (OracleComp target.oracles) :=
    ⟨fun
      | .inl asked => liftM (target.oracles.query asked)
      | .inr given => call given⟩
  let run : QueryImpl (Runs source generic.State) (OracleComp target.oracles) :=
    ⟨fun asked => simulateQ inner ((simulateQ generic.answer (adversary asked.1)).run asked.2)⟩
  simulateQ (⟨fun
    | .inl asked => inner asked
    | .inr asked => run asked⟩ :
      QueryImpl ((target.oracles + Call Value) + Runs source generic.State)
        (OracleComp target.oracles)) (generic.main budget input)

/-- An entry of the registry: a generic part at every pair of faces where it applies, with its
counts, which are those of each generic part that it gives. -/
structure GenericPart where
  runs : Budget → Nat
  calls : Budget → Nat
  generic : {Value : Type} → (source target : Face) → Option (Generic source target Value)
  counted : ∀ {Value : Type} (source target : Face) (built : Generic source target Value),
    generic source target = some built → built.runs = runs ∧ built.calls = calls

/-- The adversary itself, run once from the unit state, its queries passed on. -/
def Generic.identity (face : Face) (Value : Type) : Generic face face Value where
  State := Unit
  answer := ⟨fun asked => liftM ((face.oracles + Call Value).query (.inl asked))⟩
  main := fun _ input => do
    let ran ← liftM (((face.oracles + Call Value) + Runs face Unit).query (.inr (input, ())))
    pure ran.1
  runs := fun _ => 1
  calls := fun _ => 0
  runs_within := fun _ _ => by
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩
  calls_within := fun _ _ => by
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨.inl (by simp), fun _ => isQueryBoundP_pure _ _ _⟩

/-- The code part called once on the target's input, with no run of the adversary: its state
has no value, so it has no run to make. -/
def Generic.straightLine (source : Face) {Index : Type} (oracles : OracleSpec.{0, 0} Index)
    (Value : Type) : Generic source ⟨Index, oracles, List Value, Option Value⟩ Value where
  State := Empty
  answer := ⟨fun _ held => held.elim⟩
  main := fun _ input =>
    liftM (((oracles + Call Value) + Runs source Empty).query (.inl (.inr input)))
  runs := fun _ => 0
  calls := fun _ => 1
  runs_within := fun _ _ => by
    rw [isQueryBoundP_query_iff]
    simp
  calls_within := fun _ _ => by
    rw [isQueryBoundP_query_iff]
    simp

/-- A generic part at a face that is equal to its own: the same part, with the same counts. -/
theorem Generic.cast_counts {source first second : Face} {Value : Type} (same : first = second)
    (part : Generic source first Value) :
    (cast (congrArg (Generic source · Value) same) part).runs = part.runs ∧
      (cast (congrArg (Generic source · Value) same) part).calls = part.calls := by
  subst same
  exact ⟨rfl, rfl⟩

open Classical in
/-- The entry `identity`: from a face to the same face. -/
noncomputable def GenericPart.identity : GenericPart where
  runs := fun _ => 1
  calls := fun _ => 0
  generic := fun {Value} source target =>
    if same : source = target then
      some (cast (congrArg (Generic source · Value) same) (Generic.identity source Value))
    else none
  counted := fun {Value} source target built found => by
    by_cases same : source = target
    · rw [dite_eq_left_of_eq_true (eq_true same), Option.some.injEq] at found
      subst found
      exact Generic.cast_counts same _
    · simp [same] at found

open Classical in
/-- The entry `straightLine`: to a face that is given values and gives a value or none. -/
noncomputable def GenericPart.straightLine : GenericPart where
  runs := fun _ => 0
  calls := fun _ => 1
  generic := fun {Value} source target =>
    if shaped : (⟨target.Index, target.oracles, List Value, Option Value⟩ : Face) = target then
      some (cast (congrArg (Generic source · Value) shaped)
        (Generic.straightLine source target.oracles Value))
    else none
  counted := fun {Value} source target built found => by
    by_cases shaped : (⟨target.Index, target.oracles, List Value, Option Value⟩ : Face) = target
    · rw [dite_eq_left_of_eq_true (eq_true shaped), Option.some.injEq] at found
      subst found
      exact Generic.cast_counts shaped _
    · simp [shaped] at found

/-- The key of `identity`. -/
def GenericPart.identityKey : Quod.Datum.Key := key% "identity"

/-- The key of `straightLine`. -/
def GenericPart.straightLineKey : Quod.Datum.Key := key% "straightLine"

/-- The theory's registry of generic parts, by key. -/
noncomputable def genericParts (key : Quod.Datum.Key) : Option GenericPart :=
  if key = GenericPart.identityKey then some .identity
  else if key = GenericPart.straightLineKey then some .straightLine
  else none

/-- The keys of the registry. -/
def genericKeys : List Quod.Datum.Key := [GenericPart.identityKey, GenericPart.straightLineKey]

/-- The registry has a part exactly at its keys. -/
theorem genericParts_isSome (key : Quod.Datum.Key) :
    (genericParts key).isSome = genericKeys.contains key := by
  unfold genericParts genericKeys
  by_cases first : key = GenericPart.identityKey
  · simp [first]
  · by_cases second : key = GenericPart.straightLineKey
    · subst second
      simp [first]
    · simp [first, second]

end

end Demonstrandum
