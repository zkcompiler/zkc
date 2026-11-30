module

public import Zkc.Core.Process.Paths
public import Zkc.Core.Projection.Proj
public import Zkc.Core.World.Runs

@[expose] public section

/-!
A role's run is its part of the protocol's run.

`Served source q items b`: the role's process `q`, alone against the source and given the
messages that `items` says it gets, returns `b`, and what it gives and gets is `items`, in the
order in which it does them. One induction on `Proj` shows that every run of a protocol that
returns restricts, for every role, to such a run of the role's projection: its items are its
part of the run's flows, in order (`Proj.restricted`). Nothing here names a channel or a scheme.
It is not a run of the role alone (`Alone`), where nothing gives a message: a line that carries
the messages (a layout) is what turns the one into the other, and no such line is on channels
yet. Where the role gets no message the two are one (`Served.alone`). Such a run is a returning
path of the role's process whose steps are answered by the source, a beginning by `0`, and
whose gives and gets are its items (`Served.iff_path`), so what is proved of a path, a path
under a channel among it, is proved of it.

An item keeps the occurrence of its flow and to whom a value was given, so that a line below
can tell a message from a value that the role gave to nobody, and can treat a message by its
occurrence; it keeps the order of gives and gets together, so that a line that reads one proof
for both can follow it.
-/

namespace Zkc.Core

variable {V : Vocabulary} {M : Model V}

/-- A role's part of a flow: it gave a value to some roles, or it got one from a role. -/
inductive Item (M : Model V) where
  | gave (getters : List Role) (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ)
  | got (giver : Role) (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ)

/-- Whether an item is a give. -/
def Item.isGave : Item M → Bool
  | .gave .. => true
  | .got .. => false

/-- A role's part of a run's flows, in order. -/
def Event.partOf (r : Role) : List (Event M) → List (Item M)
  | [] => []
  | .flow _ giver getters at_ τ x :: rest =>
      if giver = r then .gave getters at_ τ x :: Event.partOf r rest
      else if r ∈ getters then .got giver at_ τ x :: Event.partOf r rest
      else Event.partOf r rest
  | .given .. :: rest => Event.partOf r rest

/-- The run of one role that is given its messages: it returns `b`, and gave and got `items`,
in order. -/
inductive Served (source : Source M) {H B : Type} :
    Process (RSig M) H B → List (Item M) → B → Prop where
  | done {b} : Served source (.done b) [] b
  | give {kind getters at_ τ x} {k : Unit → Process (RSig M) H B} {items b} :
      Served source (k ()) items b →
      Served source (.call (.give kind getters at_ τ x) k) (.gave getters at_ τ x :: items) b
  | get {kind giver at_ τ x} {k : M.Val τ → Process (RSig M) H B} {items b} :
      Served source (k x) items b →
      Served source (.call (.get kind giver at_ τ) k) (.got giver at_ τ x :: items) b
  | own {kind hearers at_ ins payload τ v} {k : M.Val τ → Process (RSig M) H B} {items b} :
      source at_ τ = some v → Served source (k v) items b →
      Served source (.call (.own kind hearers at_ ins payload τ) k) items b
  | hear {kind owner at_ τ v} {k : M.Val τ → Process (RSig M) H B} {items b} :
      source at_ τ = some v → Served source (k v) items b →
      Served source (.call (.hear kind owner at_ τ) k) items b
  | begin {at_} {k : Nat → Process (RSig M) H B} {items b} :
      Served source (k 0) items b →
      Served source (.call (.begin at_) k) items b
  | settle {at_} {k : Unit → Process (RSig M) H B} {items b} :
      Served source (k ()) items b →
      Served source (.call (.settle at_) k) items b

/-- **A role's run is its part of the protocol's run.** -/
theorem Proj.restricted {source : Source M} {r : Role} {A B : Type} {post : A → B → Prop}
    {p : Protocol M A} {q : Program M B} (h : Proj M r post p q) :
    ∀ {events : List (Event M)} {a : A}, GRun M source p events (.returned a) →
      ∃ b, Served source q (Event.partOf r events) b ∧ post a b := by
  induction h with
  | done hp => intro events a run; cases run; exact ⟨_, .done, hp⟩
  | stopsHere _ => intro events a run; cases run
  | stopsElsewhere _ => intro events a run; cases run
  | gave notGetter _ ih =>
      intro events a run
      cases run with
      | flow rest =>
          obtain ⟨b, served, hp⟩ := ih rest
          refine ⟨b, ?_, hp⟩
          simp only [Event.partOf, ite_true]
          exact .give served
  | got giverNe mem _ ih =>
      intro events a run
      cases run with
      | flow rest =>
          obtain ⟨b, served, hp⟩ := ih rest
          refine ⟨b, ?_, hp⟩
          simp only [Event.partOf, giverNe, mem, ite_true, ite_false]
          exact .get served
  | passed giverNe notMem _ ih =>
      intro events a run
      cases run with
      | flow rest =>
          obtain ⟨b, served, hp⟩ := ih rest
          refine ⟨b, ?_, hp⟩
          simp only [Event.partOf, notMem, giverNe, ite_false]
          exact served
  | owned _ ih =>
      intro events a run
      cases run with
      | given from_ rest =>
          obtain ⟨b, served, hp⟩ := ih _ rest
          exact ⟨b, .own from_ served, hp⟩
  | heard _ _ _ ih =>
      intro events a run
      cases run with
      | given from_ rest =>
          obtain ⟨b, served, hp⟩ := ih _ rest
          exact ⟨b, .hear from_ served, hp⟩
  | unheard _ _ _ ih =>
      intro events a run
      cases run with
      | given from_ rest =>
          obtain ⟨b, served, hp⟩ := ih _ rest
          exact ⟨b, served, hp⟩
  | begins _ ih =>
      intro events a run
      obtain ⟨b, served, hp⟩ := ih run
      exact ⟨b, .begin served, hp⟩
  | settles _ ih =>
      intro events a run
      obtain ⟨b, served, hp⟩ := ih run
      exact ⟨b, .settle served, hp⟩

/-! ## Beside the other relations of runs -/

/-- **A role that is given its messages and gets none is a role alone**: its run alone against
the source returns the same. -/
theorem Served.alone {source : Source M} {r : Role} {H B : Type} {q : Process (RSig M) H B}
    {items : List (Item M)} {b : B} (h : Served source q items b)
    (noGet : ∀ item ∈ items, item.isGave = true) :
    ∃ record, Alone M source r q record (.returned b) := by
  induction h with
  | done => exact ⟨[], .done⟩
  | give _ ih =>
      obtain ⟨record, alone⟩ := ih fun item mem => noGet item (List.mem_cons_of_mem _ mem)
      exact ⟨_, .give alone⟩
  | get _ _ => exact nomatch noGet _ List.mem_cons_self
  | own from_ _ ih =>
      obtain ⟨record, alone⟩ := ih noGet
      exact ⟨_, .own from_ alone⟩
  | hear from_ _ ih =>
      obtain ⟨record, alone⟩ := ih noGet
      exact ⟨_, .hear from_ alone⟩
  | «begin» _ ih =>
      obtain ⟨record, alone⟩ := ih noGet
      exact ⟨_, .begin alone⟩
  | settle _ ih =>
      obtain ⟨record, alone⟩ := ih noGet
      exact ⟨_, .settle alone⟩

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

end Zkc.Core
