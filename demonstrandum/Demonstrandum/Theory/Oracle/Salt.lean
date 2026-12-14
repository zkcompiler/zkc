module

public import Demonstrandum.Theory.Oracle

/-!
# The salt of a payload

A lemma about a protocol with oracle messages is stated at payloads, with no salt. A game
hears a payload beside a salt, which the decision does not read. The round-by-round record
of the lemma is one at every salt: its predicate, its backward maps and its error read a
path with the salts left out.

Neither the hearing process nor the decision reads a salt. The hearing process at salted
payloads, after a path, stands where the one with no salt stands after the path with the
salts left out, and the two keep the same handles but for their salts; so a block draws the
same coins at both, and an end is accepted at both or at neither.

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

public section

section Comap

variable {Message Other CoinType : Type} {Coin : CoinType → Type}
  {Claim Output Witness OutputWitness Candidate : Type}

/-- The backward maps at other heard values take a candidate back along a segment as the
maps take it back along the segment with what is heard through the function. -/
theorem Backward.along_comap (change : Other → Message)
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (claim : Claim) (before segment : Path Other CoinType Coin) (candidate : Candidate) :
    (back.comap change).along claim before segment candidate =
      back.along claim (before.map (Path.Step.map change)) (segment.map (Path.Step.map change))
        candidate := by
  induction segment generalizing before with
  | nil => rfl
  | cons step rest taken =>
    simp only [Backward.along, taken, List.map_cons, List.map_append, List.map_nil]
    rfl

end Comap

section Positioned

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {View : Type}
  {Handle : Label → Type}

/-- A hearing process at names, positioned at any representation of handles, stands at a coin
where it does. -/
theorem Hearing.atCoin_positioned (table : Handles Label Handle)
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View) :
    (hearing.positioned table).atCoin = hearing.atCoin := by
  cases hearing <;> rfl

/-- A positioned hearing process that has ended is positioned from one that has ended, and its
transcript keeps the handles that it was positioned with. -/
theorem Hearing.eq_done_of_positioned {table : Handles Label Handle}
    {hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View}
    {transcript : View × Handles Label Handle}
    (ended : hearing.positioned table = .done transcript) :
    ∃ view, hearing = .done view ∧ transcript = (view, table) := by
  cases hearing with
  | done view => exact ⟨view, rfl, (Hearing.done.inj ended).symm⟩
  | reject | hear _ | coin _ _ => cases ended

end Positioned

section Unsalted

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply : Label → Type}
  {View : Type} {Salt Payload : Label → Type}

/-- Handles in sequence through a map of handles are each part through the map. -/
theorem Handles.mapHandle_append {Handle Other : Label → Type}
    (change : ∀ label, Handle label → Other label) (table more : Handles Label Handle) :
    Handles.mapHandle change (table ++ more) =
      Handles.mapHandle change table ++ Handles.mapHandle change more :=
  List.map_append

/-- A map of handles keeps the number of handles. -/
theorem Handles.length_mapHandle {Handle Other : Label → Type}
    (change : ∀ label, Handle label → Other label) (table : Handles Label Handle) :
    (Handles.mapHandle change table).length = table.length :=
  List.length_map _

/-- A heard value through a map of handles is given the name that it is given before. -/
theorem Heard.named_mapHandle {Handle Other : Label → Type}
    (change : ∀ label, Handle label → Other label) (message : Heard Plain Label Handle)
    (name : Nat) : (Heard.mapHandle change message).named name = message.named name := by
  cases message <;> rfl

/-- The handle of a heard value through a map of handles is its handle through the map. -/
theorem Heard.handles_mapHandle {Handle Other : Label → Type}
    (change : ∀ label, Handle label → Other label) (message : Heard Plain Label Handle) :
    Heard.handles [Heard.mapHandle change message] =
      Handles.mapHandle change (Heard.handles [message]) := by
  cases message <;> rfl

/-- A map of handles that is one-to-one at each label is one-to-one on heard values. -/
theorem Heard.mapHandle_injective {Handle Other : Label → Type}
    {change : ∀ label, Handle label → Other label}
    (injective : ∀ label, Function.Injective (change label)) :
    Function.Injective (Heard.mapHandle (Plain := Plain) change) := by
  rintro (first | ⟨label, first⟩) (second | ⟨other, second⟩) same
  · cases same; rfl
  · cases same
  · cases same
  · simp only [Heard.mapHandle, Heard.oracle.injEq] at same
    obtain ⟨rfl, same⟩ := same
    rw [injective label (eq_of_heq same)]

/-- Leaving the salts out of handles in sequence leaves them out of each part. -/
theorem Handles.unsalted_append (table more : Handles Label (Salted Salt Payload)) :
    Handles.unsalted (table ++ more) = Handles.unsalted table ++ Handles.unsalted more :=
  Handles.mapHandle_append _ table more

/-- Leaving the salts out keeps the number of handles. -/
theorem Handles.length_unsalted (table : Handles Label (Salted Salt Payload)) :
    (Handles.unsalted table).length = table.length :=
  Handles.length_mapHandle _ table

/-- A heard value with no salt is given the name that it is given with its salt. -/
theorem Heard.named_unsalted (message : Heard Plain Label (Salted Salt Payload)) (name : Nat) :
    (Heard.unsalted message).named name = message.named name :=
  Heard.named_mapHandle _ message name

/-- The handle of a heard value with no salt is its handle with no salt. -/
theorem Heard.handles_unsalted (message : Heard Plain Label (Salted Salt Payload)) :
    Heard.handles [Heard.unsalted message] = Handles.unsalted (Heard.handles [message]) :=
  Heard.handles_mapHandle _ message

/-- A hearing process at names positioned at salted payloads, after a path, is positioned at
some handles; positioned at the handles with no salt, it is, after the path with no salt,
positioned at those handles with no salt. -/
theorem Hearing.advance_positioned_unsalted [DecidableEq CoinType] :
    (path : Path (Heard Plain Label (Salted Salt Payload)) CoinType Coin) →
    (table : Handles Label (Salted Salt Payload)) →
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View) →
    (after : Hearing (Heard Plain Label (Salted Salt Payload)) CoinType Coin
      (View × Handles Label (Salted Salt Payload))) →
    (hearing.positioned table).advance path = some after →
    ∃ (inner : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
      (later : Handles Label (Salted Salt Payload)), after = inner.positioned later ∧
      (hearing.positioned (Handles.unsalted table)).advance
        (path.map (Path.Step.map Heard.unsalted)) = some (inner.positioned (Handles.unsalted later))
  | [], table, hearing, after, advanced => by
    simp only [Hearing.advance, Option.some.injEq] at advanced
    exact ⟨hearing, table, advanced.symm, by simp [Hearing.advance]⟩
  | .heard message :: rest, table, .hear next, after, advanced => by
    obtain ⟨inner, later, equal, unsalted⟩ :=
      Hearing.advance_positioned_unsalted rest (table ++ Heard.handles [message])
        (next (message.named table.length)) after advanced
    refine ⟨inner, later, equal, ?_⟩
    show (Hearing.positioned (Handles.unsalted table ++ Heard.handles [Heard.unsalted message])
      (next ((Heard.unsalted message).named (Handles.unsalted table).length))).advance
        (rest.map (Path.Step.map Heard.unsalted)) = _
    rwa [Heard.handles_unsalted, Heard.named_unsalted, Handles.length_unsalted,
      ← Handles.unsalted_append]
  | .coin said value :: rest, table, .coin type next, after, advanced => by
    by_cases same : said = type
    · subst same
      obtain ⟨inner, later, equal, unsalted⟩ :=
        Hearing.advance_positioned_unsalted rest table (next value) after
          (by simpa [Hearing.positioned, Hearing.advance] using advanced)
      exact ⟨inner, later, equal,
        by simpa [Hearing.positioned, Hearing.advance, Path.Step.map] using unsalted⟩
    · simp [Hearing.positioned, Hearing.advance, same] at advanced
  | .heard _ :: _, _, .done _, _, advanced => by cases advanced
  | .heard _ :: _, _, .reject, _, advanced => by cases advanced
  | .heard _ :: _, _, .coin _ _, _, advanced => by cases advanced
  | .coin _ _ :: _, _, .done _, _, advanced => by cases advanced
  | .coin _ _ :: _, _, .reject, _, advanced => by cases advanced
  | .coin _ _ :: _, _, .hear _, _, advanced => by cases advanced

/-- The coins of a block of a hearing process at names positioned at the handles with no salt
are those of the block positioned at the salted handles, with the salts left out of the path:
a block draws no salt. -/
theorem Hearing.block_positioned_unsalted [∀ type, SampleableType (Coin type)]
    (table : Handles Label (Salted Salt Payload)) :
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View) →
    Prod.fst <$> (hearing.positioned (Handles.unsalted table)).block =
      (fun drawn => drawn.1.map (Path.Step.map Heard.unsalted)) <$> (hearing.positioned table).block
  | .done _ => by simp [Hearing.positioned, Hearing.block]
  | .reject => by simp [Hearing.positioned, Hearing.block]
  | .hear _ => by simp [Hearing.positioned, Hearing.block]
  | .coin type next => by
    simp only [Hearing.positioned, Hearing.block, map_bind]
    refine bind_congr fun value => ?_
    have inner := congrArg ((fun rest => Path.Step.coin type value :: rest) <$> ·)
      (Hearing.block_positioned_unsalted table (next value))
    simpa [Path.Step.map, Functor.map_map, bind_pure_comp] using inner

/-- An event of the coins of a block, read with the salts left out, has the chance at the
salted handles that it has at the handles with no salt. -/
theorem Hearing.prEvent_block_positioned_unsalted [∀ type, SampleableType (Coin type)]
    (table : Handles Label (Salted Salt Payload))
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
    (event : Path (Heard Plain Label (Salted (fun _ => Unit) Payload)) CoinType Coin → Prop) :
    Pr{let drawn ← (hearing.positioned table).block}[
        event (drawn.1.map (Path.Step.map Heard.unsalted))] =
      Pr{let drawn ← (hearing.positioned (Handles.unsalted table)).block}[event drawn.1] := by
  have mapped := congrArg (event <$> ·) (Hearing.block_positioned_unsalted table hearing)
  simp only [Functor.map_map] at mapped
  rw [mapped]

variable [DecidableEq Label]

/-- A query at a name, asked of the handle at that position and answered by reading the
payload, has the same answer at handles through a map of salted payloads whose payloads read
as the payloads before it. -/
theorem reads_byPosition_mapHandle {Salt' Payload' : Label → Type}
    (read : (label : Label) → Payload label → Position label → Reply label)
    (read' : (label : Label) → Payload' label → Position label → Reply label)
    (change : ∀ label, Salted Salt Payload label → Salted Salt' Payload' label)
    (commutes : ∀ label handle position,
      read' label (change label handle).2 position = read label handle.2 position)
    (table : Handles Label (Salted Salt Payload))
    (asked : (label : Label) × Name Label label × Position label) :
    simulateQ (reads read') (byPosition (Reply := Reply) (Handles.mapHandle change table) asked).run =
      simulateQ (reads read) (byPosition (Reply := Reply) table asked).run := by
  obtain ⟨label, name, position⟩ := asked
  simp only [byPosition, Handles.mapHandle, List.getElem?_map]
  rcases table[name]? with _ | ⟨other, handle⟩
  · rfl
  · by_cases same : other = label
    · subst same
      simp [reads, commutes]
    · simp [same]

/-- A process that asks names, with its queries asked of the handles at their positions and
answered by reading the payloads, gives the same at handles through a map of salted payloads
whose payloads read as the payloads before it. -/
theorem simulateQ_reads_byPosition_mapHandle {Salt' Payload' : Label → Type}
    (read : (label : Label) → Payload label → Position label → Reply label)
    (read' : (label : Label) → Payload' label → Position label → Reply label)
    (change : ∀ label, Salted Salt Payload label → Salted Salt' Payload' label)
    (commutes : ∀ label handle position,
      read' label (change label handle).2 position = read label handle.2 position)
    (table : Handles Label (Salted Salt Payload)) {Result : Type}
    (computation : OracleComp (Queries Label (Name Label) Position Reply) Result) :
    simulateQ (reads read') (simulateQ (byPosition (Handles.mapHandle change table))
        computation).run =
      simulateQ (reads read) (simulateQ (byPosition table) computation).run := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind asked continuation same =>
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM,
      reads_byPosition_mapHandle read read' change commutes table asked]
    refine bind_congr fun found => ?_
    cases found with
    | none => rfl
    | some reply => exact same reply

/-- The ideal interaction at handles through a map of salted payloads, whose payloads read as
the payloads before it, accepts an output where the ideal interaction accepts it at the handles
before the map. -/
theorem NamedInteraction.accepts_ideal_mapHandle {Claim Output : Type} {Salt' Payload' : Label → Type}
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (read' : (label : Label) → Payload' label → Position label → Reply label)
    (change : ∀ label, Salted Salt Payload label → Salted Salt' Payload' label)
    (commutes : ∀ label handle position,
      read' label (change label handle).2 position = read label handle.2 position)
    (claim : Claim) (view : View) (table : Handles Label (Salted Salt Payload)) (output : Output) :
    (names.ideal Salt' read').accepts claim (view, Handles.mapHandle change table) output ↔
      (names.ideal Salt read).accepts claim (view, table) output := by
  simp only [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over,
    decideWith, OptionT.run_mk, simulateQ_map]
  rw [simulateQ_reads_byPosition_mapHandle read read' change commutes]

/-- A process that asks names, with its queries asked of the handles at their positions and
answered by reading the payloads, gives at the salted handles what it gives at the handles
with no salt: no answer reads a salt. -/
theorem simulateQ_reads_byPosition_unsalted
    (read : (label : Label) → Payload label → Position label → Reply label)
    (table : Handles Label (Salted Salt Payload)) {Result : Type}
    (computation : OracleComp (Queries Label (Name Label) Position Reply) Result) :
    simulateQ (reads read) (simulateQ (byPosition table) computation).run =
      simulateQ (reads read) (simulateQ (byPosition (Handles.unsalted table)) computation).run :=
  (simulateQ_reads_byPosition_mapHandle read read (Salt := Salt) (Salt' := fun _ => Unit)
    (fun _ handle => ((), handle.2)) (fun _ _ _ => rfl) table computation).symm

/-- The ideal interaction at salted payloads accepts an output where the one with no salt
accepts it at the handles with no salt. -/
theorem NamedInteraction.accepts_ideal_unsalted {Claim Output : Type}
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (read : (label : Label) → Payload label → Position label → Reply label) (claim : Claim)
    (view : View) (table : Handles Label (Salted Salt Payload)) (output : Output) :
    (names.ideal Salt read).accepts claim (view, table) output ↔
      (names.ideal (fun _ => Unit) read).accepts claim (view, Handles.unsalted table) output :=
  (names.accepts_ideal_mapHandle read read (Salt := Salt) (Salt' := fun _ => Unit) (fun _ handle => ((), handle.2))
    (fun _ _ _ => rfl) claim view table output).symm

end Unsalted

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply Payload : Label → Type}
  {Claim View Output Witness OutputWitness Candidate : Type}
  [DecidableEq Label] [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]

/-- A round-by-round record of the ideal interaction with no salt is one at every salt, with
the backward maps and the error at the path without its salts. Its predicate is the one of
the record at the path without its salts. -/
@[expose] def RoundByRound.salted
    {names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output}
    {read : (label : Label) → Payload label → Position label → Reply label}
    {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
    {back : Backward (Heard Plain Label (Salted (fun _ => Unit) Payload)) CoinType Coin Claim Output
      Witness OutputWitness Candidate}
    {error : Claim → Path (Heard Plain Label (Salted (fun _ => Unit) Payload)) CoinType Coin →
      ENNReal}
    (sound : RoundByRound (names.ideal (fun _ => Unit) read) relationIn relationOut back error)
    (Salt : Label → Type) :
    RoundByRound (names.ideal Salt read) relationIn relationOut (back.comap Heard.unsalted)
      fun claim path => error claim (path.map (Path.Step.map Heard.unsalted)) where
  holds := fun claim path candidate =>
    sound.holds claim (path.map (Path.Step.map Heard.unsalted)) candidate
  start := sound.start
  heard := fun claim path message candidate held => by
    rw [List.map_append] at held
    exact sound.heard claim _ (Heard.unsalted message) candidate held
  finish := fun claim path transcript output witness advanced accepted related => by
    obtain ⟨inner, later, ended, unsalted⟩ :=
      Hearing.advance_positioned_unsalted path [] (names.hearing claim) _ advanced
    obtain ⟨view, rfl, rfl⟩ := Hearing.eq_done_of_positioned ended.symm
    exact sound.finish claim _ (view, Handles.unsalted later) output witness unsalted
      ((NamedInteraction.accepts_ideal_unsalted names read claim view later output).mp accepted)
      related
  bound := fun claim path hearing advanced atCoin => by
    obtain ⟨inner, later, rfl, unsalted⟩ :=
      Hearing.advance_positioned_unsalted path [] (names.hearing claim) _ advanced
    rw [Hearing.atCoin_positioned] at atCoin
    have bounded := sound.bound claim _ _ unsalted (by rwa [Hearing.atCoin_positioned])
    simp only [List.map_append, Backward.along_comap]
    rw [Hearing.prEvent_block_positioned_unsalted later inner fun drawn =>
      ∃ candidate, sound.holds claim (path.map (Path.Step.map Heard.unsalted) ++ drawn) candidate ∧
        ¬ ∃ before, back.along claim (path.map (Path.Step.map Heard.unsalted)) drawn candidate =
          some before ∧ sound.holds claim (path.map (Path.Step.map Heard.unsalted)) before]
    exact bounded

end

end Demonstrandum
