module

public import Zkc.Core.World.Restricted

@[expose] public section

/-!
Runs as paths.

A run is a path of a process (`Process.Path`) with a condition on its steps and a reading of
them. For each relation of runs this module gives the condition and the reading, and the
equivalence:

- a run of a protocol against a source (`GRun.iff_path`): every step that the world gives is
  the source's answer, the events are the steps, and the path returns or stops;
- a run of a role alone (`Alone.iff_path`): a coin or a request is the source's answer, a
  beginning is answered `0`, no step is a message that the role gets, the record is the
  steps, and the path returns, stops, or ends at a message that nothing gives;
- a legal prefix of such a run (`AlonePrefix.iff_path`): the same path, wherever it ends;
- a run of a role that is given its messages (`Served.iff_path`): a returning path whose
  gets may be any value, with the role's gives and gets as its items.

A run of a protocol that stops naming a role restricts to such a path of the role's
projection that ends in the stop (`Proj.restricted_stopped`).

So what is proved of a path (a path of a sequence, `Process.Path.bind`; a path under a
channel, `Channel.run_returned`, `Channel.run_stopped`) is proved of each run, and a statement
about runs can be made on paths. The relations keep their inductive definitions, which the
proofs by cases on a run use.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V}

/-! ## A run of a protocol -/

/-- What a step of a protocol's run is answered by: what the world gives is the source's
(`Source.Gives`, of the step's effect and its reply). -/
def GRun.Answered (source : Source M) (step : Process.Step (GSig M)) : Prop :=
  Source.Gives M source step.1 step.2

/-- The event of a step of a protocol. -/
def Event.ofStep : Process.Step (GSig M) → Event M
  | ⟨.flow kind giver getters at_ τ x, _⟩ => .flow kind giver getters at_ τ x
  | ⟨.given kind owner hearers at_ _ _ τ, v⟩ => .given kind owner hearers at_ τ v

/-- How a path of a protocol ends, where it ends as a run does. -/
def GEnd.ofPath {A : Type} : PathEnd (GSig M) (List Role × Stop) A → Option (GEnd A)
  | .returned a => some (.returned a)
  | .stopped (who, why) => some (.stopped who why)
  | .asks _ => none

/-- **A run of a protocol against a source is a path of it** whose steps are answered by the
source, whose events are its steps, and which returns or stops. -/
theorem GRun.iff_path {source : Source M} {A : Type} {p : Protocol M A}
    {events : List (Event M)} {e : GEnd A} :
    GRun M source p events e ↔
      ∃ steps pe, Process.Path p steps pe ∧ (∀ step ∈ steps, GRun.Answered source step) ∧
        events = steps.map Event.ofStep ∧ GEnd.ofPath pe = some e := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨[], _, .done, fun _ mem => (List.not_mem_nil mem).elim, rfl, rfl⟩
    | halt => exact ⟨[], _, .halt, fun _ mem => (List.not_mem_nil mem).elim, rfl, rfl⟩
    | flow _ ih =>
        obtain ⟨steps, pe, path, answered, rfl, ended⟩ := ih
        exact ⟨_ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨trivial, answered⟩, rfl,
          ended⟩
    | given from_ _ ih =>
        obtain ⟨steps, pe, path, answered, rfl, ended⟩ := ih
        exact ⟨_ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨from_, answered⟩, rfl,
          ended⟩
  · rintro ⟨steps, pe, path, answered, rfl, ended⟩
    induction path with
    | done => cases ended; exact .done
    | @halt why => obtain ⟨who, why⟩ := why; cases ended; exact .halt
    | asks => cases ended
    | @step op k reply rest _ _ ih =>
        have tail := ih (fun step mem => answered step (List.mem_cons_of_mem _ mem)) ended
        have here := answered ⟨op, reply⟩ List.mem_cons_self
        cases op with
        | flow => exact .flow tail
        | given => exact .given here tail

/-! ## A run of a role alone -/

/-- What a step of a role alone is answered by: a coin or a request by the source, a beginning
by `0`; nothing gives it a message. -/
def Alone.Answered (source : Source M) : Process.Step (RSig M) → Prop
  | ⟨.own _ _ at_ _ _ τ, v⟩ => source at_ τ = some v
  | ⟨.hear _ _ at_ τ, v⟩ => source at_ τ = some v
  | ⟨.begin _, n⟩ => n = 0
  | ⟨.get .., _⟩ => False
  | _ => True

/-- What a role did at a step. -/
def Happened.ofStep (r : Role) : Process.Step (RSig M) → Happened M
  | ⟨.give kind getters at_ τ x, _⟩ => .gave r kind getters at_ τ x
  | ⟨.get kind giver at_ τ, x⟩ => .got r kind giver at_ τ x
  | ⟨.own kind _ at_ _ _ τ, v⟩ => .owned r kind at_ τ v
  | ⟨.hear kind owner at_ τ, v⟩ => .heard r kind owner at_ τ v
  | ⟨.begin at_, _⟩ => .began r at_
  | ⟨.settle at_, _⟩ => .settled r at_

/-- How a path of a role alone ends, where it ends as a run alone does: an effect that is not
answered is a message that nothing gives. -/
def Ending.ofPath {H B : Type} : PathEnd (RSig M) H B → Option (Ending B H)
  | .returned b => some (.returned b)
  | .stopped why => some (.stopped why)
  | .asks (.get _ _ at_ _) => some (.blocked at_)
  | .asks _ => none

/-- **A run of a role alone is a path of its process** whose steps are answered as
`Alone.Answered` says, whose record is its steps, and which returns, stops, or ends at a
message that nothing gives. -/
theorem Alone.iff_path {source : Source M} {r : Role} {H B : Type} {p : Process (RSig M) H B}
    {record : List (Happened M)} {e : Ending B H} :
    Alone M source r p record e ↔
      ∃ steps pe, Process.Path p steps pe ∧ (∀ step ∈ steps, Alone.Answered source step) ∧
        record = steps.map (Happened.ofStep r) ∧ Ending.ofPath pe = some e := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨[], _, .done, fun _ mem => (List.not_mem_nil mem).elim, rfl, rfl⟩
    | halt => exact ⟨[], _, .halt, fun _ mem => (List.not_mem_nil mem).elim, rfl, rfl⟩
    | waits => exact ⟨[], _, .asks, fun _ mem => (List.not_mem_nil mem).elim, rfl, rfl⟩
    | give _ ih =>
        obtain ⟨steps, pe, path, answered, rfl, ended⟩ := ih
        exact ⟨_ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨trivial, answered⟩, rfl, ended⟩
    | own from_ _ ih =>
        obtain ⟨steps, pe, path, answered, rfl, ended⟩ := ih
        exact ⟨_ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨from_, answered⟩, rfl, ended⟩
    | hear from_ _ ih =>
        obtain ⟨steps, pe, path, answered, rfl, ended⟩ := ih
        exact ⟨_ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨from_, answered⟩, rfl, ended⟩
    | «begin» _ ih =>
        obtain ⟨steps, pe, path, answered, rfl, ended⟩ := ih
        exact ⟨⟨_, 0⟩ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨rfl, answered⟩, rfl, ended⟩
    | settle _ ih =>
        obtain ⟨steps, pe, path, answered, rfl, ended⟩ := ih
        exact ⟨_ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨trivial, answered⟩, rfl, ended⟩
  · rintro ⟨steps, pe, path, answered, rfl, ended⟩
    induction path with
    | done => cases ended; exact .done
    | halt => cases ended; exact .halt
    | @asks op k =>
        cases op with
        | get => cases ended; exact .waits
        | _ => cases ended
    | @step op k reply rest _ _ ih =>
        have tail := ih (fun step mem => answered step (List.mem_cons_of_mem _ mem)) ended
        have here := answered ⟨op, reply⟩ List.mem_cons_self
        cases op with
        | give => exact .give tail
        | get => exact here.elim
        | own => exact .own here tail
        | hear => exact .hear here tail
        | «begin» => cases here; exact .begin tail
        | settle => exact .settle tail

/-- **A legal prefix of a run alone is such a path, wherever it ends.** -/
theorem AlonePrefix.iff_path {source : Source M} {r : Role} {H B : Type}
    {p : Process (RSig M) H B} {record : List (Happened M)} :
    AlonePrefix M source r p record ↔
      ∃ steps pe, Process.Path p steps pe ∧ (∀ step ∈ steps, Alone.Answered source step) ∧
        record = steps.map (Happened.ofStep r) := by
  constructor
  · intro h
    induction h with
    | @start p =>
        cases p with
        | done => exact ⟨[], _, .done, fun _ mem => (List.not_mem_nil mem).elim, rfl⟩
        | halt => exact ⟨[], _, .halt, fun _ mem => (List.not_mem_nil mem).elim, rfl⟩
        | call => exact ⟨[], _, .asks, fun _ mem => (List.not_mem_nil mem).elim, rfl⟩
    | give _ ih =>
        obtain ⟨steps, pe, path, answered, rfl⟩ := ih
        exact ⟨_ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨trivial, answered⟩, rfl⟩
    | own from_ _ ih =>
        obtain ⟨steps, pe, path, answered, rfl⟩ := ih
        exact ⟨_ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨from_, answered⟩, rfl⟩
    | hear from_ _ ih =>
        obtain ⟨steps, pe, path, answered, rfl⟩ := ih
        exact ⟨_ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨from_, answered⟩, rfl⟩
    | «begin» _ ih =>
        obtain ⟨steps, pe, path, answered, rfl⟩ := ih
        exact ⟨⟨_, 0⟩ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨rfl, answered⟩, rfl⟩
    | settle _ ih =>
        obtain ⟨steps, pe, path, answered, rfl⟩ := ih
        exact ⟨_ :: steps, pe, .step path, List.forall_mem_cons.mpr ⟨trivial, answered⟩, rfl⟩
  · rintro ⟨steps, pe, path, answered, rfl⟩
    induction path with
    | done => exact .start
    | halt => exact .start
    | asks => exact .start
    | @step op k reply rest _ _ ih =>
        have tail := ih (fun step mem => answered step (List.mem_cons_of_mem _ mem))
        have here := answered ⟨op, reply⟩ List.mem_cons_self
        cases op with
        | give => exact .give tail
        | get => exact here.elim
        | own => exact .own here tail
        | hear => exact .hear here tail
        | «begin» => cases here; exact .begin tail
        | settle => exact .settle tail

/-! ## A run of a role that is given its messages -/

/-- What a step of such a run is answered by: a coin or a request by the source, a beginning
by `0`; a message that the role gets may be any value. -/
def Served.Answered (source : Source M) : Process.Step (RSig M) → Prop
  | ⟨.own _ _ at_ _ _ τ, v⟩ => source at_ τ = some v
  | ⟨.hear _ _ at_ τ, v⟩ => source at_ τ = some v
  | ⟨.begin _, n⟩ => n = 0
  | _ => True

/-- A role's part of a flow at a step: what it gave or got there. -/
def Item.ofStep : Process.Step (RSig M) → Option (Item M)
  | ⟨.give _ getters at_ τ x, _⟩ => some (.gave getters at_ τ x)
  | ⟨.get _ giver at_ τ, x⟩ => some (.got giver at_ τ x)
  | _ => none

/-- **A run of a role that is given its messages is a returning path of its process** whose
steps are answered as `Served.Answered` says, and its items are the steps' gives and gets. So
what is proved of a path, a path under a channel among it (`Channel.run_returned`), is proved
of such a run. -/
theorem Served.iff_path {source : Source M} {H B : Type} {q : Process (RSig M) H B}
    {items : List (Item M)} {b : B} :
    Served source q items b ↔
      ∃ steps, Process.Path q steps (.returned b) ∧ (∀ step ∈ steps, Served.Answered source step) ∧
        steps.filterMap Item.ofStep = items := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨[], .done, fun _ mem => (List.not_mem_nil mem).elim, rfl⟩
    | give _ ih =>
        obtain ⟨steps, path, answered, same⟩ := ih
        exact ⟨_ :: steps, .step path, List.forall_mem_cons.mpr ⟨trivial, answered⟩,
          congrArg (List.cons _) same⟩
    | get _ ih =>
        obtain ⟨steps, path, answered, same⟩ := ih
        exact ⟨_ :: steps, .step path, List.forall_mem_cons.mpr ⟨trivial, answered⟩,
          congrArg (List.cons _) same⟩
    | own from_ _ ih =>
        obtain ⟨steps, path, answered, same⟩ := ih
        exact ⟨_ :: steps, .step path, List.forall_mem_cons.mpr ⟨from_, answered⟩, same⟩
    | hear from_ _ ih =>
        obtain ⟨steps, path, answered, same⟩ := ih
        exact ⟨_ :: steps, .step path, List.forall_mem_cons.mpr ⟨from_, answered⟩, same⟩
    | «begin» _ ih =>
        obtain ⟨steps, path, answered, same⟩ := ih
        exact ⟨⟨_, 0⟩ :: steps, .step path, List.forall_mem_cons.mpr ⟨rfl, answered⟩, same⟩
    | settle _ ih =>
        obtain ⟨steps, path, answered, same⟩ := ih
        exact ⟨_ :: steps, .step path, List.forall_mem_cons.mpr ⟨trivial, answered⟩, same⟩
  · rintro ⟨steps, path, answered, rfl⟩
    generalize ended : (PathEnd.returned b : PathEnd (RSig M) H B) = end_ at path
    induction path with
    | done => cases ended; exact .done
    | halt => cases ended
    | asks => cases ended
    | @step op k reply rest _ _ ih =>
        have tail := ih (fun step mem => answered step (List.mem_cons_of_mem _ mem)) ended
        have here := answered ⟨op, reply⟩ List.mem_cons_self
        cases op with
        | give => exact .give tail
        | get => exact .get tail
        | own => exact .own here tail
        | hear => exact .hear here tail
        | «begin» => cases here; exact .begin tail
        | settle => exact .settle tail

/-! ## A run that stops, restricted to a role that the stop names -/

/-- **A role that a stop names stops with it, having done its part of the run.** Where a
role's process is a projection of a protocol and a run of the protocol stops naming the role,
the role's process has a path to that stop whose steps are answered as those of a run that is
given its messages, and whose gives and gets are the role's part of the run's flows. Beside
`Proj.restricted`, which is of a run that returns; on a path, so that a channel below the role
(a transport's writer) is read along it (`Channel.run_stopped`). -/
theorem Proj.restricted_stopped {source : Source M} {r : Role} {A B : Type}
    {post : A → B → Prop} {p : Protocol M A} {q : Program M B} (h : Proj M r post p q) :
    ∀ {events : List (Event M)} {who : List Role} {why : Stop},
      GRun M source p events (.stopped who why) → r ∈ who →
      ∃ steps, Process.Path q steps (.stopped why) ∧
        (∀ step ∈ steps, Served.Answered source step) ∧
        steps.filterMap Item.ofStep = Event.partOf r events := by
  induction h with
  | done _ => intro events who why run; cases run
  | stopsHere _ =>
      intro events who why run named
      cases run
      exact ⟨[], .halt, fun _ mem => (List.not_mem_nil mem).elim, rfl⟩
  | stopsElsewhere other =>
      intro events who why run named
      cases run
      exact absurd named other
  | gave _ _ ih =>
      intro events who why run named
      cases run with
      | flow rest =>
          obtain ⟨steps, path, answered, same⟩ := ih rest named
          refine ⟨_ :: steps, .step path, List.forall_mem_cons.mpr ⟨trivial, answered⟩, ?_⟩
          simp only [Event.partOf, ite_true, List.filterMap_cons, Item.ofStep]
          exact congrArg (List.cons _) same
  | got giverNe mem _ ih =>
      intro events who why run named
      cases run with
      | flow rest =>
          obtain ⟨steps, path, answered, same⟩ := ih rest named
          refine ⟨⟨_, _⟩ :: steps, .step path, List.forall_mem_cons.mpr ⟨trivial, answered⟩, ?_⟩
          simp only [Event.partOf, giverNe, mem, ite_true, ite_false, List.filterMap_cons,
            Item.ofStep]
          exact congrArg (List.cons _) same
  | passed giverNe notMem _ ih =>
      intro events who why run named
      cases run with
      | flow rest =>
          obtain ⟨steps, path, answered, same⟩ := ih rest named
          refine ⟨steps, path, answered, ?_⟩
          simp only [Event.partOf, notMem, giverNe, ite_false]
          exact same
  | owned _ ih =>
      intro events who why run named
      cases run with
      | given from_ rest =>
          obtain ⟨steps, path, answered, same⟩ := ih _ rest named
          exact ⟨⟨_, _⟩ :: steps, .step path, List.forall_mem_cons.mpr ⟨from_, answered⟩, same⟩
  | heard _ _ _ ih =>
      intro events who why run named
      cases run with
      | given from_ rest =>
          obtain ⟨steps, path, answered, same⟩ := ih _ rest named
          exact ⟨⟨_, _⟩ :: steps, .step path, List.forall_mem_cons.mpr ⟨from_, answered⟩, same⟩
  | unheard _ _ _ ih =>
      intro events who why run named
      cases run with
      | given from_ rest =>
          obtain ⟨steps, path, answered, same⟩ := ih _ rest named
          exact ⟨steps, path, answered, same⟩
  | begins _ ih =>
      intro events who why run named
      obtain ⟨steps, path, answered, same⟩ := ih run named
      exact ⟨⟨_, 0⟩ :: steps, .step path, List.forall_mem_cons.mpr ⟨rfl, answered⟩, same⟩
  | settles _ ih =>
      intro events who why run named
      obtain ⟨steps, path, answered, same⟩ := ih run named
      exact ⟨⟨_, ()⟩ :: steps, .step path, List.forall_mem_cons.mpr ⟨trivial, answered⟩, same⟩

/-! ## A run from the paths -/

/-- **A run from an automaton on every path of a source's replies.** A protocol that follows
an automaton on every path whose replies are a source's, where the source has an answer at
every given value that the automaton allows, has a run against the source: it returns with
the result's condition, or stops with the stop's, at the state that the run's events reach. -/
theorem GRun.of_follows {source : Source M} {A Q : Type} {allowed : Q → GOp M → Prop}
    {step : Q → Event M → Q} {onDone : Q → A → Prop} {onHalt : Q → List Role × Stop → Prop}
    (answered : ∀ q kind owner hearers at_ ins (payload : HList M.Val ins) τ,
      allowed q (.given kind owner hearers at_ ins payload τ) → (source at_ τ).isSome = true) :
    ∀ (p : Protocol M A) (q : Q),
      Process.Follows (Source.Gives M source) allowed
        (fun q op reply => step q (Event.ofStep ⟨op, reply⟩)) onDone onHalt q p →
      ∃ events,
        (∃ a, GRun M source p events (.returned a) ∧ onDone (events.foldl step q) a) ∨
          ∃ who why, GRun M source p events (.stopped who why) ∧
            onHalt (events.foldl step q) (who, why)
  | .done a, _, result => ⟨[], .inl ⟨a, .done, result⟩⟩
  | .halt (who, why), _, stopped => ⟨[], .inr ⟨who, why, .halt, stopped⟩⟩
  | .call (.flow kind giver getters at_ τ x) k, _, follows => by
      obtain ⟨events, ends⟩ := GRun.of_follows answered (k ()) _ (follows.2 () trivial)
      refine ⟨.flow kind giver getters at_ τ x :: events, ?_⟩
      rcases ends with ⟨a, run, done⟩ | ⟨who, why, run, halted⟩
      · exact .inl ⟨a, .flow run, done⟩
      · exact .inr ⟨who, why, .flow run, halted⟩
  | .call (.given kind owner hearers at_ ins payload τ) k, q, follows => by
      have has := answered q kind owner hearers at_ ins payload τ follows.1
      cases given : source at_ τ with
      | none => rw [given] at has; cases has
      | some v =>
          obtain ⟨events, ends⟩ := GRun.of_follows answered (k v) _ (follows.2 v given)
          refine ⟨.given kind owner hearers at_ τ v :: events, ?_⟩
          rcases ends with ⟨a, run, done⟩ | ⟨who, why, run, halted⟩
          · exact .inl ⟨a, .given given run, done⟩
          · exact .inr ⟨who, why, .given given run, halted⟩

end

end Zkc.Core
