module

public import Zkc.Core.Scheme.Line.TransportRuns
public import Zkc.Core.World.RunsAsPaths

@[expose] public section

/-!
The two roles of one run, each alone under the transport.

A run of a protocol has one list of events. Its wire as a role has it
(`Transport.wireOf prover verifier teller`) is a function of that list: the messages of the
prover to the verifier, and what `teller` told. The prover's wire is the one at the prover,
the verifier's the one at the verifier; they have the same messages, and each has its own
tells.

Each role's process is a projection of the protocol's (`Proj`), so its run is its part of
that run (`Proj.restricted`, `Proj.restricted_stopped`), and the wire of its steps is the
run's wire as it has it: the wire of its gives or of its gets (`Transport.wireOfWriter_items`,
`Transport.wireOfReader_items`), which is the run's (`Transport.wireOfGave_partOf`,
`Transport.wireOfGot_partOf`). Then, for every transport:

- the prover under the writer, alone, returns what the run returns for it with what the fold
  over its wire holds, where it gets no message in the run and the fold is defined
  (`Transport.prover_returns`); on a run that stops naming it, it stops with that stop
  (`Transport.prover_stops`);
- the verifier under the reader, alone, returns what the run returns for it, where every
  message that it gets in the run is the prover's and the transport reads its wire
  (`Transport.verifier_returns`).

Nothing here names a record, a line or a layout. What a scheme's lines and its record give is
the hypotheses: who gets a message in a run, that the fold is defined, and, through
`Transport.Carries`, that the transport reads the verifier's wire from what the prover's
wrote.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V} {W R : Type}

/-! ## The wire of a run -/

/-- **The wire of a run's events as `teller` has it**: the messages of the prover to the
verifier, and what `teller` told, a message to nobody at an occurrence that a line added. -/
def Transport.wireOf (prover verifier teller : Role) : List (Event M) → Transport.Wire M
  | [] => []
  | .flow _ giver getters at_ τ x :: rest =>
      if giver = prover ∧ verifier ∈ getters then
        .message at_ τ x :: Transport.wireOf prover verifier teller rest
      else if giver = teller ∧ getters = [] ∧ at_.addedByLine = true then
        .told at_ τ x :: Transport.wireOf prover verifier teller rest
      else Transport.wireOf prover verifier teller rest
  | .given .. :: rest => Transport.wireOf prover verifier teller rest

/-- The wire of a run's events is the wire of its first event, then the wire of the rest. -/
theorem Transport.wireOf_cons (prover verifier teller : Role) (e : Event M)
    (rest : List (Event M)) :
    Transport.wireOf prover verifier teller (e :: rest) =
      Transport.wireOf prover verifier teller [e] ++
        Transport.wireOf prover verifier teller rest := by
  cases e with
  | flow kind giver getters at_ τ x =>
      simp only [Transport.wireOf]
      split
      · rfl
      · split <;> rfl
  | given => rfl

/-- **The wire that the events of a run reach, one event after another, is the wire of the
events.** -/
theorem Transport.wireOf_foldl (prover verifier teller : Role) :
    ∀ (events : List (Event M)) (wire : Transport.Wire M),
      events.foldl (fun wire e => wire ++ Transport.wireOf prover verifier teller [e]) wire =
        wire ++ Transport.wireOf prover verifier teller events
  | [], wire => (List.append_nil wire).symm
  | e :: rest, wire => by
      rw [List.foldl_cons, Transport.wireOf_foldl prover verifier teller rest,
        Transport.wireOf_cons prover verifier teller e rest, List.append_assoc]

/-- The wire of what a role gave: its messages to the verifier, and what it told. -/
def Transport.wireOfGave (verifier : Role) : List (Item M) → Transport.Wire M
  | [] => []
  | .gave getters at_ τ x :: rest =>
      if verifier ∈ getters then .message at_ τ x :: Transport.wireOfGave verifier rest
      else if getters = [] ∧ at_.addedByLine = true then
        .told at_ τ x :: Transport.wireOfGave verifier rest
      else Transport.wireOfGave verifier rest
  | .got .. :: rest => Transport.wireOfGave verifier rest

/-- The wire of what a role got from the prover, and of what it told. -/
def Transport.wireOfGot (prover : Role) : List (Item M) → Transport.Wire M
  | [] => []
  | .got giver at_ τ x :: rest =>
      if giver = prover then .message at_ τ x :: Transport.wireOfGot prover rest
      else Transport.wireOfGot prover rest
  | .gave getters at_ τ x :: rest =>
      if getters = [] ∧ at_.addedByLine = true then
        .told at_ τ x :: Transport.wireOfGot prover rest
      else Transport.wireOfGot prover rest

/-- The wire of the prover's steps is the wire of its gives. -/
theorem Transport.wireOfWriter_items (verifier : Role) :
    ∀ steps : List (Process.Step (RSig M)),
      Transport.wireOfWriter verifier steps =
        Transport.wireOfGave verifier (steps.filterMap Item.ofStep)
  | [] => rfl
  | ⟨.give _ getters at_ τ x, _⟩ :: rest => by
      simp only [Transport.wireOfWriter, List.filterMap_cons, Item.ofStep, Transport.wireOfGave,
        Transport.wireOfWriter_items verifier rest]
  | ⟨.get .., _⟩ :: rest => by
      simp only [Transport.wireOfWriter, List.filterMap_cons, Item.ofStep, Transport.wireOfGave,
        Transport.wireOfWriter_items verifier rest]
  | ⟨.own .., _⟩ :: rest => Transport.wireOfWriter_items verifier rest
  | ⟨.hear .., _⟩ :: rest => Transport.wireOfWriter_items verifier rest
  | ⟨.begin _, _⟩ :: rest => Transport.wireOfWriter_items verifier rest
  | ⟨.settle _, _⟩ :: rest => Transport.wireOfWriter_items verifier rest

/-- The wire of the verifier's steps is the wire of its gets and its tells. -/
theorem Transport.wireOfReader_items (prover : Role) :
    ∀ steps : List (Process.Step (RSig M)),
      Transport.wireOfReader prover steps =
        Transport.wireOfGot prover (steps.filterMap Item.ofStep)
  | [] => rfl
  | ⟨.give _ getters at_ τ x, _⟩ :: rest => by
      simp only [Transport.wireOfReader, List.filterMap_cons, Item.ofStep, Transport.wireOfGot,
        Transport.wireOfReader_items prover rest]
  | ⟨.get .., _⟩ :: rest => by
      simp only [Transport.wireOfReader, List.filterMap_cons, Item.ofStep, Transport.wireOfGot,
        Transport.wireOfReader_items prover rest]
  | ⟨.own .., _⟩ :: rest => Transport.wireOfReader_items prover rest
  | ⟨.hear .., _⟩ :: rest => Transport.wireOfReader_items prover rest
  | ⟨.begin _, _⟩ :: rest => Transport.wireOfReader_items prover rest
  | ⟨.settle _, _⟩ :: rest => Transport.wireOfReader_items prover rest

/-- **The prover's gives in a run have the run's wire as the prover has it.** -/
theorem Transport.wireOfGave_partOf (prover verifier : Role) :
    ∀ events : List (Event M),
      Transport.wireOfGave verifier (Event.partOf prover events) =
        Transport.wireOf prover verifier prover events
  | [] => rfl
  | .given .. :: rest => Transport.wireOfGave_partOf prover verifier rest
  | .flow _ giver getters at_ τ x :: rest => by
      have tail := Transport.wireOfGave_partOf prover verifier rest
      simp only [Event.partOf, Transport.wireOf]
      by_cases mine : giver = prover
      · simp only [mine, true_and, ite_true, Transport.wireOfGave, tail]
      · simp only [mine, false_and, ite_false]
        split
        · exact tail
        · exact tail

/-- **The verifier's gets and tells in a run have the run's wire as the verifier has it.** -/
theorem Transport.wireOfGot_partOf {prover verifier : Role} (apart : prover ≠ verifier) :
    ∀ events : List (Event M),
      Transport.wireOfGot prover (Event.partOf verifier events) =
        Transport.wireOf prover verifier verifier events
  | [] => rfl
  | .given .. :: rest => Transport.wireOfGot_partOf apart rest
  | .flow _ giver getters at_ τ x :: rest => by
      have tail := Transport.wireOfGot_partOf apart rest
      simp only [Event.partOf, Transport.wireOf]
      by_cases mine : giver = verifier
      · have other : ¬(giver = prover ∧ verifier ∈ getters) := fun both =>
          apart (both.1.symm.trans mine)
        simp only [mine, true_and, ite_true, Transport.wireOfGot, tail]
        rw [ite_eq_right (fun both : verifier = prover ∧ verifier ∈ getters =>
          apart both.1.symm)]
      · simp only [mine, false_and, ite_false]
        by_cases gets : verifier ∈ getters
        · simp only [gets, and_true, ite_true, Transport.wireOfGot, tail]
        · simp only [gets, and_false, ite_false, tail]

/-! ## What is asked below the transport -/

/-- Below the writer, the steps of a role that is given its messages and gets none are those
of a role alone. -/
theorem Transport.belowWriter_alone (source : Source M) (verifier : Role) :
    ∀ steps : List (Process.Step (RSig M)),
      (∀ step ∈ steps, Served.Answered source step) →
      (∀ item ∈ steps.filterMap Item.ofStep, item.isGave = true) →
      ∀ step ∈ Transport.belowWriter verifier steps, Alone.Answered source step
  | [], _, _ => fun _ inside => (List.not_mem_nil inside).elim
  | ⟨op, reply⟩ :: rest, answered, gives => by
      have tail := Transport.belowWriter_alone source verifier rest
        (fun step inside => answered step (List.mem_cons_of_mem _ inside))
      have here := answered ⟨op, reply⟩ List.mem_cons_self
      cases op with
      | give kind getters at_ τ x =>
          have more := tail fun item inside => gives item (by
            simp only [List.filterMap_cons, Item.ofStep]
            exact List.mem_cons_of_mem _ inside)
          simp only [Transport.belowWriter]
          split
          · exact more
          · split
            · exact more
            · exact List.forall_mem_cons.mpr ⟨trivial, more⟩
      | get kind giver at_ τ =>
          exact absurd (gives (.got giver at_ τ reply) (by
            simp only [List.filterMap_cons, Item.ofStep]
            exact List.mem_cons_self)) (by simp [Item.isGave])
      | own kind hearers at_ ins payload τ =>
          exact List.forall_mem_cons.mpr ⟨here, tail gives⟩
      | hear kind owner at_ τ => exact List.forall_mem_cons.mpr ⟨here, tail gives⟩
      | «begin» at_ => exact List.forall_mem_cons.mpr ⟨here, tail gives⟩
      | settle at_ => exact List.forall_mem_cons.mpr ⟨trivial, tail gives⟩

/-- Below the reader, the steps of a role that is given its messages, each of them the
prover's, are those of a role alone. -/
theorem Transport.belowReader_alone (source : Source M) (prover : Role) :
    ∀ steps : List (Process.Step (RSig M)),
      (∀ step ∈ steps, Served.Answered source step) →
      (∀ giver at_ τ x, Item.got giver at_ τ x ∈ steps.filterMap Item.ofStep → giver = prover) →
      ∀ step ∈ Transport.belowReader prover steps, Alone.Answered source step
  | [], _, _ => fun _ inside => (List.not_mem_nil inside).elim
  | ⟨op, reply⟩ :: rest, answered, gets => by
      have tail := Transport.belowReader_alone source prover rest
        (fun step inside => answered step (List.mem_cons_of_mem _ inside))
      have here := answered ⟨op, reply⟩ List.mem_cons_self
      cases op with
      | give kind getters at_ τ x =>
          have more := tail fun giver at' τ' x' inside => gets giver at' τ' x' (by
            simp only [List.filterMap_cons, Item.ofStep]
            exact List.mem_cons_of_mem _ inside)
          simp only [Transport.belowReader]
          split
          · exact more
          · exact List.forall_mem_cons.mpr ⟨trivial, more⟩
      | get kind giver at_ τ =>
          have more := tail fun giver' at' τ' x' inside => gets giver' at' τ' x' (by
            simp only [List.filterMap_cons, Item.ofStep]
            exact List.mem_cons_of_mem _ inside)
          have fromProver : giver = prover := gets giver at_ τ reply (by
            simp only [List.filterMap_cons, Item.ofStep]
            exact List.mem_cons_self)
          simp only [Transport.belowReader, fromProver, ite_true]
          exact more
      | own kind hearers at_ ins payload τ =>
          exact List.forall_mem_cons.mpr ⟨here, tail gets⟩
      | hear kind owner at_ τ => exact List.forall_mem_cons.mpr ⟨here, tail gets⟩
      | «begin» at_ => exact List.forall_mem_cons.mpr ⟨here, tail gets⟩
      | settle at_ => exact List.forall_mem_cons.mpr ⟨trivial, tail gets⟩

/-! ## Each role alone -/

/-- **The prover under the writer, alone, on a run that returns.** Where the prover's process
is a projection of the protocol, the prover gets no message in the run, and the fold over the
run's wire as the prover has it is defined: the prover under the writer, alone against the
source, returns what the projection relates to the run's result, with what the fold holds. -/
theorem Transport.prover_returns (T : Transport M W R) {prover verifier : Role}
    {source : Source M} {A B : Type} {post : A → B → Prop} {p : Protocol M A}
    {q : Program M B} (projects : Proj M prover post p q) {events : List (Event M)} {a : A}
    (run : GRun M source p events (.returned a))
    (noGet : ∀ item ∈ Event.partOf prover events, item.isGave = true) {start last : W}
    (fold : T.writes start (Transport.wireOf prover verifier prover events) = .ok last) :
    ∃ b record, post a b ∧
      Alone M source prover ((T.writer verifier).run q start) record (.returned (b, last)) := by
  obtain ⟨b, served, related⟩ := projects.restricted run
  obtain ⟨steps, path, answered, items⟩ := Served.iff_path.mp served
  have wire : Transport.wireOfWriter verifier steps =
      Transport.wireOf prover verifier prover events := by
    rw [Transport.wireOfWriter_items, items, Transport.wireOfGave_partOf]
  have below := T.writer_returns verifier path (wire ▸ fold)
  exact ⟨b, _, related, Alone.iff_path.mpr ⟨_, _, below,
    Transport.belowWriter_alone source verifier steps answered (items ▸ noGet), rfl, rfl⟩⟩

/-- **The prover under the writer, alone, on a run that stops naming it**: it stops with that
stop, where it gets no message in the run and the fold over the run's wire is defined. -/
theorem Transport.prover_stops (T : Transport M W R) {prover verifier : Role}
    {source : Source M} {A B : Type} {post : A → B → Prop} {p : Protocol M A}
    {q : Program M B} (projects : Proj M prover post p q) {events : List (Event M)}
    {who : List Role} {why : Stop} (run : GRun M source p events (.stopped who why))
    (named : prover ∈ who)
    (noGet : ∀ item ∈ Event.partOf prover events, item.isGave = true) {start last : W}
    (fold : T.writes start (Transport.wireOf prover verifier prover events) = .ok last) :
    ∃ record,
      Alone M source prover ((T.writer verifier).run q start) record (.stopped why) := by
  obtain ⟨steps, path, answered, items⟩ := projects.restricted_stopped run named
  have wire : Transport.wireOfWriter verifier steps =
      Transport.wireOf prover verifier prover events := by
    rw [Transport.wireOfWriter_items, items, Transport.wireOfGave_partOf]
  have below := T.writer_stopped verifier path (wire ▸ fold)
  exact ⟨_, Alone.iff_path.mpr ⟨_, _, below,
    Transport.belowWriter_alone source verifier steps answered (items ▸ noGet), rfl, rfl⟩⟩

/-- **The verifier under the reader, alone, on a run that returns.** Where the verifier's
process is a projection of the protocol, every message that the verifier gets in the run is
the prover's, and the transport reads the run's wire as the verifier has it: the verifier
under the reader, alone against the source, returns what the projection relates to the run's
result, with what the reader holds at the end. -/
theorem Transport.verifier_returns (T : Transport M W R) {prover verifier : Role}
    (apart : prover ≠ verifier) {source : Source M} {A B : Type} {post : A → B → Prop}
    {p : Protocol M A} {q : Program M B} (projects : Proj M verifier post p q)
    {events : List (Event M)} {a : A} (run : GRun M source p events (.returned a))
    (fromProver : ∀ giver at_ τ x,
      Item.got giver at_ τ x ∈ Event.partOf verifier events → giver = prover)
    {opened last : R}
    (reads : T.Reads opened (Transport.wireOf prover verifier verifier events) last) :
    ∃ b record, post a b ∧
      Alone M source verifier ((T.reader prover).run q opened) record
        (.returned (b, last)) := by
  obtain ⟨b, served, related⟩ := projects.restricted run
  obtain ⟨steps, path, answered, items⟩ := Served.iff_path.mp served
  have wire : Transport.wireOfReader prover steps =
      Transport.wireOf prover verifier verifier events := by
    rw [Transport.wireOfReader_items, items, Transport.wireOfGot_partOf apart]
  have below := T.reader_returns prover path (wire ▸ reads)
  exact ⟨b, _, related, Alone.iff_path.mpr ⟨_, _, below,
    Transport.belowReader_alone source prover steps answered (items ▸ fromProver), rfl, rfl⟩⟩

end

end Zkc.Core
