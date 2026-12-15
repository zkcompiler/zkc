module

public import Demonstrandum.Theory.Oracle.Salt

/-!
# The interaction at the labels that a deployment serves

A provider serves a kind of oracle message at some of its labels: a provider of vectors
serves the labels of its kind whose static values the kind admits, and no provider serves a
label of a kind that the vocabulary does not declare, whose payloads are none. The interaction
that a deployment compiles is the interaction at names at the labels that it serves
(`NamedInteraction.served`): a handle is heard at a served label as the handle at that label,
and a query at a label that is not served is a refusal. Its labels are a type of their own, so
the provider is one at those labels and nothing is asked of it elsewhere.

Where the interaction rejects every handle at a label that is not served
(`Hearing.ServesOnly`), restricting it loses nothing: its hearing is the restricted one with a
handle at a label that is not served read as a rejection (`NamedInteraction.served_hearing`).
A hearing process that rejects a set of messages at every node (`Hearing.Refuses`) keeps
rejecting it through a bind, a map of its transcript and a reading of other values. The hearing
of a description rejects a handle at a label that the vocabulary does not admit
(`Demonstrandum.Source.publicHearing_servesOnly`), so a deployment that serves every admitted
label of each declared kind compiles the description's own interaction.

The ideal interaction of the restriction, at salted payloads of the served labels, accepts
where the interaction's own ideal interaction accepts at the handles carried to their labels by
a map of salted payloads whose payloads read alike (`NamedInteraction.accepts_ideal_served`).
So a game of the restriction is carried onto a game of the interaction with no hypothesis on
its hearing (`Demonstrandum.Provider.servedRoute`, in `Demonstrandum.Theory.Provider.Ideal`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-! ## A hearing process that rejects a set of messages -/

section Refuses

variable {Message Other CoinType Transcript Later : Type} {Coin : CoinType → Type}
  (refused : Message → Prop)

/-- A hearing process that rejects every message of a set, at every node. -/
def Hearing.Refuses : Hearing Message CoinType Coin Transcript → Prop
  | .done _ => True
  | .reject => True
  | .hear next => ∀ message,
    (refused message → next message = .reject) ∧ (next message).Refuses
  | .coin _ next => ∀ value, (next value).Refuses

variable {refused}

/-- A hearing process that rejects a set of messages rejects any fewer of them. -/
theorem Hearing.Refuses.mono {fewer : Message → Prop} (within : ∀ message, fewer message →
    refused message) : {hearing : Hearing Message CoinType Coin Transcript} →
    hearing.Refuses refused → hearing.Refuses fewer
  | .done _, _ => trivial
  | .reject, _ => trivial
  | .hear _, rejects => fun message =>
    ⟨fun one => (rejects message).1 (within message one),
      Hearing.Refuses.mono within (rejects message).2⟩
  | .coin _ _, rejects => fun value => Hearing.Refuses.mono within (rejects value)

/-- Changing the transcript keeps the messages rejected. -/
theorem Hearing.refuses_map (change : Transcript → Later) :
    {hearing : Hearing Message CoinType Coin Transcript} → hearing.Refuses refused →
    (hearing.map change).Refuses refused
  | .done _, _ => trivial
  | .reject, _ => trivial
  | .hear next, rejects => fun message =>
    ⟨fun one => by simp only [Hearing.map, (rejects message).1 one],
      Hearing.refuses_map change (rejects message).2⟩
  | .coin _ next, rejects => fun value => Hearing.refuses_map change (rejects value)

/-- A hearing process and then others, each rejecting a set of messages, rejects it. -/
theorem Hearing.refuses_bind {after : Transcript → Hearing Message CoinType Coin Later}
    (later : ∀ transcript, (after transcript).Refuses refused) :
    {hearing : Hearing Message CoinType Coin Transcript} → hearing.Refuses refused →
    (hearing.bind after).Refuses refused
  | .done transcript, _ => later transcript
  | .reject, _ => trivial
  | .hear next, rejects => fun message =>
    ⟨fun one => by simp only [Hearing.bind, (rejects message).1 one],
      Hearing.refuses_bind later (rejects message).2⟩
  | .coin _ next, rejects => fun value => Hearing.refuses_bind later (rejects value)

/-- Hearing other values, each read as a value or rejected, rejects every other value that is
read as a value rejected. -/
theorem Hearing.refuses_reading {read : Other → Option Message} {rejected : Other → Prop}
    (carried : ∀ other, rejected other → ∀ message, read other = some message →
      refused message) :
    {hearing : Hearing Message CoinType Coin Transcript} → hearing.Refuses refused →
    (hearing.reading read).Refuses rejected
  | .done _, _ => trivial
  | .reject, _ => trivial
  | .hear next, rejects => by
    simp only [Hearing.reading, Hearing.Refuses]
    intro other
    refine ⟨fun one => ?_, ?_⟩
    · cases found : read other with
      | none => rfl
      | some message =>
        simp only [(rejects message).1 (carried other one message found)]
        rfl
    · cases read other with
      | none => trivial
      | some message => exact Hearing.refuses_reading carried (rejects message).2
  | .coin _ next, rejects => fun value => Hearing.refuses_reading carried (rejects value)

end Refuses

section Served

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply : Label → Type}
  {Claim View Output : Type} (serves : Label → Prop)

/-- The labels that are served. -/
abbrev Served : Type := {label : Label // serves label}

/-- What is heard at a served label, heard at the label. -/
def Heard.ofServed {Handle : Label → Type} :
    Heard Plain (Served serves) (fun label => Handle label.1) → Heard Plain Label Handle
  | .plain value => .plain value
  | .oracle label handle => .oracle label.1 handle

/-- What is heard at a label, heard at the served label; nothing for a handle at a label that
is not served. -/
def Heard.toServed [DecidablePred serves] {Handle : Label → Type} :
    Heard Plain Label Handle → Option (Heard Plain (Served serves) fun label => Handle label.1)
  | .plain value => some (.plain value)
  | .oracle label handle =>
    if served : serves label then some (.oracle ⟨label, served⟩ handle) else none

/-- Handles at served labels, at their labels. -/
def Handles.ofServed {Handle : Label → Type} (table : Handles (Served serves) fun label =>
    Handle label.1) : Handles Label Handle :=
  table.map fun entry => ⟨entry.1.1, entry.2⟩

/-- The queries at the served labels. -/
abbrev ServedQueries (Position Reply : Label → Type) :=
  Queries (Served serves) (Name (Served serves)) (fun label => Position label.1)
    (fun label => Reply label.1)

/-- A query at a label asked at the served label; a refusal at a label that is not served. -/
def servedQueries [DecidablePred serves] : QueryImpl (Queries Label (Name Label) Position Reply)
    (OptionT (OracleComp (ServedQueries serves Position Reply))) :=
  ⟨fun asked =>
    if served : serves asked.1 then
      OptionT.lift (liftM ((ServedQueries serves Position Reply).query
        ⟨⟨asked.1, served⟩, asked.2.1, asked.2.2⟩))
    else failure⟩

/-- **The interaction at the served labels.** It hears a handle at a served label as the
interaction hears the handle at that label, and its decision asks a query at a label at the
served label, and refuses a query at a label that is not served. -/
def NamedInteraction.served [DecidablePred serves]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output) :
    NamedInteraction Plain (Served serves) CoinType Coin (fun label => Position label.1)
      (fun label => Reply label.1) Claim View Output where
  hearing := fun claim =>
    (names.hearing claim).reading fun heard => some (Heard.ofServed serves heard)
  decision := fun claim view => decideWith (servedQueries serves) (names.decision claim view)

/-- The interaction at the served labels that says only whether it accepts is the restriction
of the interaction that says only whether it accepts. -/
theorem NamedInteraction.served_acceptance [DecidablePred serves]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output) :
    (names.served serves).acceptance = names.acceptance.served serves := by
  simp only [NamedInteraction.served, NamedInteraction.acceptance, AskingInteraction.mk.injEq,
    true_and]
  funext claim view
  apply OptionT.ext
  simp only [decideWith, OptionT.run_map, OptionT.run_mk, simulateQ_map, Functor.map_map]
  congr 1
  funext found
  rcases found with _ | _ | _ <;> rfl

/-- The interaction at the served labels hears at most as many values as the interaction. -/
theorem NamedInteraction.served_heardAtMost [DecidablePred serves]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (count : Nat) (heard : ∀ claim, (names.hearing claim).heardAtMost count) (claim : Claim) :
    ((names.served serves).hearing claim).heardAtMost count :=
  Hearing.heardAtMost_reading _ _ count (heard claim)

/-! ## Restricting loses nothing where the interaction serves only those labels -/

/-- A hearing process at names that rejects every handle at a label that is not served, at
every node. -/
abbrev Hearing.ServesOnly
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View) : Prop :=
  hearing.Refuses fun message => ∃ label name, message = .oracle label name ∧ ¬ serves label

/-- A hearing process at names that serves only some labels is, read at the served labels and
back, itself: a handle at a label that is not served is a rejection in both. -/
theorem Hearing.reading_served_of_servesOnly [DecidablePred serves] :
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View) →
    hearing.ServesOnly serves →
    (hearing.reading fun heard => some (Heard.ofServed serves heard)).reading
      (Heard.toServed serves) = hearing
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, only => by
    simp only [Hearing.reading]
    congr 1
    funext message
    rcases message with value | ⟨label, name⟩
    · exact Hearing.reading_served_of_servesOnly (next (.plain value)) (only _).2
    · by_cases served : serves label
      · simp only [Heard.toServed, served, dite_true]
        exact Hearing.reading_served_of_servesOnly (next (.oracle label name)) (only _).2
      · simp only [Heard.toServed, served, dite_false]
        exact ((only _).1 ⟨label, name, rfl, served⟩).symm
  | .coin type next, only => by
    simp only [Hearing.reading]
    congr 1
    funext value
    exact Hearing.reading_served_of_servesOnly (next value) (only value)

/-- **Restricting loses nothing.** Where the interaction rejects every handle at a label that
is not served, its hearing is the hearing of the interaction at the served labels, a handle at
a label that is not served read as a rejection. -/
theorem NamedInteraction.served_hearing [DecidablePred serves]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (claim : Claim) (only : (names.hearing claim).ServesOnly serves) :
    ((names.served serves).hearing claim).reading (Heard.toServed serves) = names.hearing claim :=
  Hearing.reading_served_of_servesOnly serves _ only

/-- A hearing process that serves only some labels serves only any more of them. -/
theorem Hearing.ServesOnly.mono {fewer : Label → Prop}
    (within : ∀ label, fewer label → serves label)
    {hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View}
    (only : hearing.ServesOnly fewer) : hearing.ServesOnly serves :=
  Hearing.Refuses.mono (fun _ ⟨label, name, heard, unserved⟩ =>
    ⟨label, name, heard, fun served => unserved (within label served)⟩) only

/-! ## The ideal interaction at the served labels -/

variable {Salt Payload : Served serves → Type} {Salt' Payload' : Label → Type}

/-- A heard value of a handle at a served label, at the label, is named as it is named at the
served label. -/
theorem Heard.named_ofServed {Handle : Label → Type}
    (message : Heard Plain (Served serves) fun label => Handle label.1) (name : Nat) :
    (Heard.ofServed serves message).named name =
      Heard.ofServed serves (Handle := Name Label) (message.named name) := by
  cases message <;> rfl

/-- The handles of a heard value at the label are its handles at the served label, at their
labels. -/
theorem Heard.handles_ofServed {Handle : Label → Type}
    (message : Heard Plain (Served serves) fun label => Handle label.1) :
    Heard.handles [Heard.ofServed serves message] =
      Handles.ofServed serves (Heard.handles [message]) := by
  cases message <;> rfl

/-- Handles at served labels in sequence, at their labels, are each part at their labels. -/
theorem Handles.ofServed_append {Handle : Label → Type}
    (table more : Handles (Served serves) fun label => Handle label.1) :
    Handles.ofServed serves (table ++ more) =
      Handles.ofServed serves table ++ Handles.ofServed serves more :=
  List.map_append

/-- Handles at served labels keep their number at their labels. -/
theorem Handles.length_ofServed {Handle : Label → Type}
    (table : Handles (Served serves) fun label => Handle label.1) :
    (Handles.ofServed serves table).length = table.length :=
  List.length_map _

/-- Two heard values at served labels heard alike at their labels are one. -/
theorem Heard.ofServed_injective {Handle : Label → Type} :
    Function.Injective (Heard.ofServed serves (Plain := Plain) (Handle := Handle)) := by
  rintro (first | ⟨⟨label, served⟩, first⟩) (second | ⟨⟨other, served'⟩, second⟩) same
  · cases same; rfl
  · cases same
  · cases same
  · simp only [Heard.ofServed, Heard.oracle.injEq] at same
    obtain ⟨rfl, same⟩ := same
    rw [eq_of_heq same]

/-- A query at a name, asked at the served label, then of the handle at that position, and
answered by reading the payload, has the answer that it has at the handles carried to their
labels by a map of salted payloads whose payloads read alike, a refusal at a label that is not
served counted as a rejection. -/
theorem reads_byPosition_served [DecidablePred serves] [DecidableEq Label]
    (read : (label : Served serves) → Payload label → Position label.1 → Reply label.1)
    (read' : (label : Label) → Payload' label → Position label → Reply label)
    (change : ∀ label, Salted Salt Payload label → Salted Salt' Payload' label.1)
    (commutes : ∀ label handle position,
      read' label.1 (change label handle).2 position = read label handle.2 position)
    (table : Handles (Served serves) (Salted Salt Payload))
    (asked : (label : Label) × Name Label label × Position label) :
    Option.join (simulateQ (reads read) (simulateQ (byPosition (Reply := fun label => Reply label.1)
        table) ((servedQueries serves (Position := Position) (Reply := Reply)) asked).run).run) =
      simulateQ (reads read')
        (byPosition (Reply := Reply) (Handles.ofServed serves (Handles.mapHandle change table))
          asked).run := by
  obtain ⟨label, name, position⟩ := asked
  simp only [Handles.ofServed, Handles.mapHandle, List.map_map]
  rcases found : table[name]? with _ | ⟨⟨other, served'⟩, handle⟩
  · by_cases served : serves label
    · simp [servedQueries, served, byPosition, found, OptionT.lift, failure, OptionT.fail]
      rfl
    · simp [servedQueries, served, byPosition, found, failure, OptionT.fail]
      rfl
  · by_cases same : other = label
    · subst same
      simp [servedQueries, served', byPosition, found, OptionT.lift, reads]
      exact congrArg some (commutes _ _ _).symm
    · by_cases served : serves label
      · have apart : (⟨other, served'⟩ : Served serves) ≠ ⟨label, served⟩ :=
          fun equal => same (congrArg Subtype.val equal)
        simp [servedQueries, served, byPosition, found, OptionT.lift, failure, OptionT.fail, same,
          apart]
        rfl
      · simp [servedQueries, served, byPosition, found, failure, OptionT.fail, same]
        rfl

/-- A process that asks names, with its queries asked at the served labels, then of the handles
at their positions, and answered by reading the payloads, gives what it gives at the handles
carried to their labels by a map of salted payloads whose payloads read alike, a refusal at a
label that is not served counted as a rejection. -/
theorem simulateQ_reads_byPosition_served [DecidablePred serves] [DecidableEq Label]
    (read : (label : Served serves) → Payload label → Position label.1 → Reply label.1)
    (read' : (label : Label) → Payload' label → Position label → Reply label)
    (change : ∀ label, Salted Salt Payload label → Salted Salt' Payload' label.1)
    (commutes : ∀ label handle position,
      read' label.1 (change label handle).2 position = read label handle.2 position)
    (table : Handles (Served serves) (Salted Salt Payload)) {Result : Type}
    (computation : OracleComp (Queries Label (Name Label) Position Reply) Result) :
    Option.join (simulateQ (reads read) (simulateQ (byPosition (Reply := fun label => Reply label.1)
        table) (simulateQ (servedQueries serves (Position := Position) (Reply := Reply))
          computation).run).run) =
      simulateQ (reads read')
        (simulateQ (byPosition (Handles.ofServed serves (Handles.mapHandle change table)))
          computation).run := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind asked continuation same =>
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM]
    have query := reads_byPosition_served serves read read' change commutes table asked
    generalize simulateQ (reads read) (simulateQ (byPosition table)
      ((servedQueries serves) asked).run).run = first at query ⊢
    generalize simulateQ (reads read') ((byPosition (Handles.ofServed serves
      (Handles.mapHandle change table))) asked).run = second at query ⊢
    subst query
    rcases first with _ | _ | reply
    · rfl
    · rfl
    · exact same reply

/-- **The ideal interaction at the served labels.** It accepts an output where the
interaction's own ideal interaction accepts it at the handles carried to their labels by a map
of salted payloads whose payloads read alike. -/
theorem NamedInteraction.accepts_ideal_served [DecidablePred serves] [DecidableEq Label]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (read : (label : Served serves) → Payload label → Position label.1 → Reply label.1)
    (read' : (label : Label) → Payload' label → Position label → Reply label)
    (change : ∀ label, Salted Salt Payload label → Salted Salt' Payload' label.1)
    (commutes : ∀ label handle position,
      read' label.1 (change label handle).2 position = read label handle.2 position)
    (claim : Claim) (view : View) (table : Handles (Served serves) (Salted Salt Payload))
    (output : Output) :
    (names.ideal Salt' read').accepts claim
        (view, Handles.ofServed serves (Handles.mapHandle change table)) output ↔
      ((names.served serves).ideal Salt read).accepts claim (view, table) output := by
  simp only [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over,
    NamedInteraction.served, decideWith, OptionT.run_mk, simulateQ_map]
  rw [← simulateQ_reads_byPosition_served serves read read' change commutes, OptionT.run_map,
    simulateQ_map]
  rcases simulateQ (reads read) (simulateQ (byPosition table)
    (simulateQ (servedQueries serves) (names.decision claim view).run).run).run with
    _ | _ | _ | _ <;> rfl

end Served

end

end Demonstrandum
