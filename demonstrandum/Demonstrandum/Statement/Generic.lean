module

public import Demonstrandum.Game
public import Quod.Datum.Key

/-!
# Constructed algorithms and the registry of generic parts

An algorithm that a goal needs (the solver of a reduction, an extractor) is constructed: a
generic part of the theory around a code part of the scheme. A generic part reaches the
adversary only by runs, each from a state of its own handler that it gives (so a rewinding is
a run from a state it kept), and the code part only by calls. Its counts are strict, and they
are in its type: the runs of the adversary bound every path of the part (`Generic.runs_within`),
and the calls of the code part bound every path of the whole run that the part builds
(`Generic.composed`): the part's own calls and those of its handler at every query of the
adversary's runs, before the code part is interpreted, for every adversary within the budget
(`CallsWithin`). A handler that answers the adversary's queries by calling the code part
calls it as often as the adversary asks, and its count says so.

The budget names the classes of the queries of a game. A face carries the classes of its game
(`Face.classes`), so a part reads the budget of its adversary at the classes of the game that
the adversary plays: a part whose handler calls the code part at each query of one class (the
signing oracle of the game of unforgeability, answered by scheme code) counts its calls by the
budget of that class.

A goal names a generic part by its key in the theory's registry (`genericParts`), which is
read once: a statement cannot supply a construction of its own, and a key that the registry
does not have builds nothing. Where a part applies is said in two ways. Where the target is
given values and gives a value or none, an extractor, the entry says so by a mark
(`GenericPart.extracts`), with the law that it then gives a part at every such target, so
whether a goal's extractor is built is decided on the key. Between the face of a game and the
face of a problem, applicability is an equality of faces, which no check of data decides. The
registry holds:

- `identity`: the adversary itself, run once, its queries passed on; a player of a game is a
  player of every game of the same face;
- `straightLine`: the code part called once on what the target is given, with no run of the
  adversary: a straight-line extractor that is code. It is marked.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-- What a player is given and asks and what it gives, with the classes of its queries that a
budget counts, without an advantage: the face of a game. -/
structure Face where
  Index : Type
  oracles : OracleSpec.{0, 0} Index
  Input : Type
  Output : Type
  /-- The named classes of the queries that a budget counts: the game's. -/
  classes : List (Quod.Datum.Key × (Index → Bool))

/-- A player of a face. -/
abbrev Face.Player (face : Face) := face.Input → OracleComp face.oracles face.Output

/-- A player of a face within a budget: at every input and for each class of the face, it makes
at most the budget's number of queries of the class. -/
def Face.within (face : Face) (budget : Budget) (player : face.Player) : Prop :=
  ∀ input, ∀ entry ∈ face.classes,
    (player input).IsQueryBoundP (fun index => entry.2 index = true) (budget entry.1)

/-- The face of a game, with its classes. -/
def Game.face (game : Game) : Face :=
  ⟨game.Index, game.oracles, game.Input, game.Output, game.classes⟩

/-- The face of an extractor: given values, it asks what `oracles` answer and gives a value or
none. -/
abbrev Face.extracting {Index : Type} (oracles : OracleSpec.{0, 0} Index) (Value : Type)
    (classes : List (Quod.Datum.Key × (Index → Bool))) : Face :=
  ⟨Index, oracles, List Value, Option Value, classes⟩

/-- The runs of an adversary of `source`: at an input and a state of the construction's
handler, a run to its end, with the state after it. -/
abbrev Runs (source : Face) (State : Type) : OracleSpec.{0, 0} (source.Input × State) :=
  fun _ => source.Output × State

/-- The code part's interface: universal values in, a value or no value out. -/
abbrev Call (Value : Type) : OracleSpec.{0, 0} (List Value) := fun _ => Option Value

/-- The run that a part composes from an adversary, before the code part is interpreted: the
part's run, each run of the adversary in it made with the part's handler from the state that the
run is asked at, the target's queries and the code part's calls passed on. -/
def composedRun {source target : Face} {Value State : Type}
    (answer : QueryImpl source.oracles (StateT State (OracleComp (target.oracles + Call Value))))
    (main : OracleComp ((target.oracles + Call Value) + Runs source State) target.Output)
    (adversary : source.Player) : OracleComp (target.oracles + Call Value) target.Output :=
  simulateQ (⟨fun
    | .inl asked => liftM ((target.oracles + Call Value).query asked)
    | .inr asked => (simulateQ answer (adversary asked.1)).run asked.2⟩ :
      QueryImpl ((target.oracles + Call Value) + Runs source State)
        (OracleComp (target.oracles + Call Value))) main

/-- **The law of the count of calls**: at every budget and input of the target, for every
adversary within the budget at the source's classes, the composed run calls the code part at
most `calls budget` times on every path. -/
def CallsWithin {source target : Face} {Value State : Type}
    (answer : QueryImpl source.oracles (StateT State (OracleComp (target.oracles + Call Value))))
    (main : Budget → target.Input →
      OracleComp ((target.oracles + Call Value) + Runs source State) target.Output)
    (calls : Budget → Nat) : Prop :=
  ∀ budget input (adversary : source.Player), source.within budget adversary →
    IsQueryBoundP (composedRun answer (main budget input) adversary)
      (fun index => index.isRight = true) (calls budget)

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
  /-- How many calls of the code part in the whole run that the part composes, at a budget of
  the adversary. -/
  calls : Budget → Nat
  runs_within : ∀ budget input,
    IsQueryBoundP (main budget input) (fun index => index.isRight = true) (runs budget)
  calls_within : CallsWithin answer main calls

/-- The run that a generic part composes from an adversary at a budget and an input of the
target, before the code part is interpreted. -/
def Generic.composed {source target : Face} {Value : Type} (generic : Generic source target Value)
    (budget : Budget) (adversary : source.Player) (input : target.Input) :
    OracleComp (target.oracles + Call Value) target.Output :=
  composedRun generic.answer (generic.main budget input) adversary

/-- The player that a generic part builds from an adversary and the code part's meaning: the
composed run with each call of the code part answered by its meaning. -/
def Generic.build {source target : Face} {Value : Type} (generic : Generic source target Value)
    (call : QueryImpl (Call Value) (OracleComp target.oracles)) (budget : Budget)
    (adversary : source.Player) : target.Player := fun input =>
  simulateQ (⟨fun
    | .inl asked => liftM (target.oracles.query asked)
    | .inr given => call given⟩ :
      QueryImpl (target.oracles + Call Value) (OracleComp target.oracles))
    (generic.composed budget adversary input)

/-- An entry of the registry: a generic part at every pair of faces where it applies, with its
counts, which are those of each generic part that it gives, and whether it applies at every
extractor's face, with the law that it then gives a part there. -/
structure GenericPart where
  runs : Budget → Nat
  calls : Budget → Nat
  generic : {Value : Type} → (source target : Face) → Option (Generic source target Value)
  counted : ∀ {Value : Type} (source target : Face) (built : Generic source target Value),
    generic source target = some built → built.runs = runs ∧ built.calls = calls
  /-- The part applies at every face of an extractor. -/
  extracts : Bool
  extracts_applies : extracts = true → ∀ {Value : Type} (source : Face) {Index : Type}
    (oracles : OracleSpec.{0, 0} Index) (classes : List (Quod.Datum.Key × (Index → Bool))),
    (generic (Value := Value) source (Face.extracting oracles Value classes)).isSome = true

/-- A computation that asks no query of a predicate that holds nowhere. -/
private theorem isQueryBoundP_nowhere {Index α : Type} {spec : OracleSpec.{0, 0} Index}
    (computation : OracleComp spec α) :
    IsQueryBoundP computation (fun _ => False) 0 := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact isQueryBoundP_pure _ value 0
  | query_bind asked next rest =>
    exact (isQueryBoundP_query_bind_iff _ asked next 0).mpr ⟨.inl not_false, by simpa using rest⟩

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
  calls_within := fun _ input adversary _ => by
    unfold composedRun
    rw [simulateQ_bind, simulateQ_spec_query]
    refine isQueryBoundP_bind_zero _ _ ?_ fun _ => ?_
    · exact (isQueryBoundP_nowhere (adversary input)).simulateQ_run_StateT_of_step
        (fun _ _ => by simp) ()
    · simp

/-- The code part called once on the target's input, with no run of the adversary: its state
has no value, so it has no run to make. -/
def Generic.straightLine (source : Face) {Index : Type} (oracles : OracleSpec.{0, 0} Index)
    (Value : Type) (classes : List (Quod.Datum.Key × (Index → Bool))) :
    Generic source ⟨Index, oracles, List Value, Option Value, classes⟩ Value where
  State := Empty
  answer := ⟨fun _ => StateT.mk fun held => held.elim⟩
  main := fun _ input =>
    liftM (((oracles + Call Value) + Runs source Empty).query (.inl (.inr input)))
  runs := fun _ => 0
  calls := fun _ => 1
  runs_within := fun _ _ => by
    rw [isQueryBoundP_query_iff]
    simp
  calls_within := fun _ input _ _ => by
    unfold composedRun
    rw [simulateQ_spec_query]
    change IsQueryBoundP (liftM ((oracles + Call Value).query (.inr input))) _ _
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
/-- The entry `identity`: from a face to the same face. It applies at no face of an extractor
by its mark: a face of a game and a face of an extractor are equal only by chance. -/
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
  extracts := false
  extracts_applies := fun marked => absurd marked Bool.false_ne_true

open Classical in
/-- The entry `straightLine`: to a face that is given values and gives a value or none. It is
marked: it applies at every such face. -/
noncomputable def GenericPart.straightLine : GenericPart where
  runs := fun _ => 0
  calls := fun _ => 1
  generic := fun {Value} source target =>
    if shaped : Face.extracting target.oracles Value target.classes = target then
      some (cast (congrArg (Generic source · Value) shaped)
        (Generic.straightLine source target.oracles Value target.classes))
    else none
  counted := fun {Value} source target built found => by
    by_cases shaped : Face.extracting target.oracles Value target.classes = target
    · rw [dite_eq_left_of_eq_true (eq_true shaped), Option.some.injEq] at found
      subst found
      exact Generic.cast_counts shaped _
    · simp [shaped] at found
  extracts := true
  extracts_applies := fun _ {Value} _ _ oracles classes => by
    rw [dite_eq_left rfl]
    rfl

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
