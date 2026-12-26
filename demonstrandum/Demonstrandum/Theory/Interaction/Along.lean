module

public import Demonstrandum.Theory.Commitment.Referee
public import Demonstrandum.Theory.Oracle.Salt
public import Demonstrandum.Theory.Speaking

/-!
# Hearings that hear alike through a map

Two hearing processes that hear alike through a map of heard values (`Hearing.Along`) draw the same
coins at a block and replay the values heard through the map as they replay the values themselves
(`replay_along`), and they end together along a path through the map (`Hearing.Along.advance_done`).
A hearing process at names positioned at handles and at the handles through a map hear alike
(`Hearing.along_positioned`), and so do a process and the process with its transcript through a
function (`Hearing.along_map`), so the replay of the second is the replay of the first with its
transcript through the function (`replay_map`).

The handles that a hearing at names, positioned at handles, ends with are those that it started with
and then those heard along the path (`Hearing.positioned_handles`). The completeness of an
interaction compiled at rules (`Demonstrandum.Theory.Opening.Completeness`) stands on this and on
`Hearing.Along.advance_done`.

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-! ## Hearing processes that hear alike through a map -/

section Along

variable {Message Other CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}

/-- Two hearing processes that hear alike through a map of heard values: they end together,
the second with the first's transcript carried, reject together, hear together, the second
after a value through the map standing where the first stands after the value, and draw the
same coins together. -/
inductive Hearing.Along (change : Message → Other) (carry : Transcript → Later) :
    Hearing Message CoinType Coin Transcript → Hearing Other CoinType Coin Later → Prop
  | done (transcript : Transcript) :
    Hearing.Along change carry (.done transcript) (.done (carry transcript))
  | reject : Hearing.Along change carry .reject .reject
  | hear {next : Message → Hearing Message CoinType Coin Transcript}
      {after : Other → Hearing Other CoinType Coin Later} :
    (∀ message, Hearing.Along change carry (next message) (after (change message))) →
    Hearing.Along change carry (.hear next) (.hear after)
  | coin (type : CoinType) {next : Coin type → Hearing Message CoinType Coin Transcript}
      {after : Coin type → Hearing Other CoinType Coin Later} :
    (∀ value, Hearing.Along change carry (next value) (after value)) →
    Hearing.Along change carry (.coin type next) (.coin type after)

/-- Two hearing processes that hear alike draw the same coins of a block from a seed, and stand
where they hear alike after it. -/
theorem Hearing.blockFrom_along {Seed : Type}
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    {change : Message → Other} {carry : Transcript → Later}
    {hearing : Hearing Message CoinType Coin Transcript} {other : Hearing Other CoinType Coin Later}
    (along : Hearing.Along change carry hearing other) (index : Nat) (seed : Seed) :
    Option.Rel (fun drawn drawn' => drawn'.1 = drawn.1.map (Path.Step.map change) ∧
        Hearing.Along change carry drawn.2 drawn'.2)
      (Hearing.blockFrom draw index hearing seed) (Hearing.blockFrom draw index other seed) := by
  induction along generalizing index with
  | done transcript => exact .some ⟨rfl, .done transcript⟩
  | reject => exact .some ⟨rfl, .reject⟩
  | hear alike => exact .some ⟨rfl, .hear alike⟩
  | coin type alike inner =>
    simp only [Hearing.blockFrom]
    cases draw index type seed with
    | none => exact .none
    | some value =>
      dsimp only
      have related := inner value (index + 1)
      revert related
      generalize Hearing.blockFrom draw (index + 1) _ seed = found
      generalize Hearing.blockFrom draw (index + 1) _ seed = found'
      intro related
      cases related with
      | none => exact .none
      | some related => exact .some ⟨by rw [related.1]; rfl, related.2⟩

/-- **The replay of values heard through a map.** Along two hearing processes that hear alike,
the replay of values through the map, with cells at the values heard, is the replay of the
values with cells at the values through the map, its path and transcript carried. -/
theorem replay_along {m : Type → Type} [Monad m] [LawfulMonad m] {Seed : Type}
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Other → m Seed)
    {change : Message → Other} {carry : Transcript → Later} :
    (rest : List Message) → {hearing : Hearing Message CoinType Coin Transcript} →
    {other : Hearing Other CoinType Coin Later} → Hearing.Along change carry hearing other →
    (before : List Message) →
    replay draw cell other (before.map change) (rest.map change) =
      (Option.map fun found => (found.1.map (Path.Step.map change), carry found.2)) <$>
        replay draw (fun heard => cell (heard.map change)) hearing before rest
  | [], hearing, other, along, before => by
    rw [List.map_nil, replay.eq_1, replay.eq_1]
    cases along with
    | done transcript => simp [settle]
    | reject => simp [settle]
    | hear => simp [settle]
    | coin type alike =>
      simp only [settle, bind_map_left, map_bind]
      refine bind_congr fun seed => ?_
      have related := Hearing.blockFrom_along draw (.coin type alike) 0 seed
      revert related
      generalize Hearing.blockFrom draw 0 (.coin type _) seed = found
      generalize Hearing.blockFrom draw 0 (.coin type _) seed = found'
      intro related
      cases related with
      | none => simp
      | some related =>
        rename_i drawn drawn'
        obtain ⟨coins, after⟩ := drawn
        obtain ⟨coins', after'⟩ := drawn'
        obtain ⟨paths, inner⟩ := related
        dsimp only at paths inner
        subst paths
        cases inner <;> simp
  | message :: rest, hearing, other, along, before => by
    rw [List.map_cons, replay.eq_2, replay.eq_2]
    have heard : ∀ (coins : Path Message CoinType Coin)
        {next : Message → Hearing Message CoinType Coin Transcript}
        {after : Other → Hearing Other CoinType Coin Later},
        (∀ message, Hearing.Along change carry (next message) (after (change message))) →
        (do
          let tail ← replay draw cell (after (change message))
            (before.map change ++ [change message]) (rest.map change)
          pure (tail.map fun (path, transcript) =>
            (coins.map (Path.Step.map change) ++ .heard (change message) :: path, transcript)) :
          m (Option (Path Other CoinType Coin × Later))) =
        (Option.map fun found => (found.1.map (Path.Step.map change), carry found.2)) <$>
          (do
            let tail ← replay draw (fun heard => cell (heard.map change)) (next message)
              (before ++ [message]) rest
            pure (tail.map fun (path, transcript) => (coins ++ .heard message :: path, transcript)) :
            m (Option (Path Message CoinType Coin × Transcript))) := by
      intro coins next after alike
      rw [← List.map_singleton (f := change), ← List.map_append,
        replay_along draw cell rest (alike message) (before ++ [message])]
      simp only [map_bind, bind_map_left, map_pure]
      refine bind_congr fun found => ?_
      rcases found with _ | ⟨path, transcript⟩ <;> simp [Path.Step.map]
    cases along with
    | done transcript => simp [settle]
    | reject => simp [settle]
    | hear alike =>
      simp only [settle, pure_bind]
      exact heard [] alike
    | coin type alike =>
      simp only [settle, bind_map_left, map_bind]
      refine bind_congr fun seed => ?_
      have related := Hearing.blockFrom_along draw (.coin type alike) 0 seed
      revert related
      generalize Hearing.blockFrom draw 0 (.coin type _) seed = found
      generalize Hearing.blockFrom draw 0 (.coin type _) seed = found'
      intro related
      cases related with
      | none => simp
      | some related =>
        rename_i drawn drawn'
        obtain ⟨coins, after⟩ := drawn
        obtain ⟨coins', after'⟩ := drawn'
        obtain ⟨paths, inner⟩ := related
        dsimp only at paths inner
        subst paths
        cases inner with
        | hear alike' => exact heard coins alike'
        | _ => simp

end Along

/-! ## Positioned hearing at handles through a map -/

section Positioned

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {View : Type}
  {Handle Other : Label → Type}

/-- A hearing process at names positioned at handles and positioned at the handles through a
map hear alike through the map, and the transcript of the second keeps the handles through
the map. -/
theorem Hearing.along_positioned (change : ∀ label, Handle label → Other label) :
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View) →
    (table : Handles Label Handle) →
    Hearing.Along (Heard.mapHandle change)
      (fun transcript => (transcript.1, Handles.mapHandle change transcript.2))
      (hearing.positioned table) (hearing.positioned (Handles.mapHandle change table))
  | .done view, table => .done (view, table)
  | .reject, _ => .reject
  | .hear next, table => .hear fun message => by
    have inner := Hearing.along_positioned change (next (message.named table.length))
      (table ++ Heard.handles [message])
    rw [Handles.mapHandle_append, ← Heard.handles_mapHandle] at inner
    rwa [Heard.named_mapHandle, Handles.length_mapHandle]
  | .coin type next, table => .coin type fun value =>
    Hearing.along_positioned change (next value) table

end Positioned

/-! ## A process with its transcript through a map -/

section Mapped

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}

/-- A process and the process with its transcript through a function hear alike, through no
map of heard values. -/
theorem Hearing.along_map (through : Transcript → Later) :
    ∀ hearing : Hearing Message CoinType Coin Transcript,
      Hearing.Along id through hearing (hearing.map through)
  | .done transcript => .done transcript
  | .reject => .reject
  | .hear next => .hear fun message => Hearing.along_map through (next message)
  | .coin type next => .coin type fun value => Hearing.along_map through (next value)

/-- The replay of a process with its transcript through a function is the replay of the
process, its transcript through the function. -/
theorem replay_map {m : Type → Type} [Monad m] [LawfulMonad m] {Seed : Type}
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)
    (through : Transcript → Later) (hearing : Hearing Message CoinType Coin Transcript)
    (before rest : List Message) :
    replay draw cell (hearing.map through) before rest =
      Option.map (fun found => (found.1, through found.2)) <$>
        replay draw cell hearing before rest := by
  have along := replay_along draw cell rest (Hearing.along_map through hearing) before
  simp only [List.map_id_fun, id_eq] at along
  rw [along]
  congr 1
  funext found
  rcases found with _ | ⟨path, transcript⟩
  · rfl
  · simp only [Option.map_some]
    rw [Path.map_eq_self id path fun _ _ => rfl]

end Mapped

section Carried

variable {CoinType : Type} {Coin : CoinType → Type}

/-- A hearing process with its transcript through a map hears alike as the process, where the
carried transcript is read through the map. -/
theorem Hearing.Along.map_left {Message Other Transcript Mid Later : Type}
    {change : Message → Other} {carry : Transcript → Later} {carry' : Mid → Later}
    (through : Transcript → Mid)
    (same : ∀ transcript, carry' (through transcript) = carry transcript)
    {hearing : Hearing Message CoinType Coin Transcript} {other : Hearing Other CoinType Coin Later}
    (along : Hearing.Along change carry hearing other) :
    Hearing.Along change carry' (hearing.map through) other := by
  induction along with
  | done transcript => rw [← same]; exact .done _
  | reject => exact .reject
  | hear _ inner => exact .hear inner
  | coin type _ inner => exact .coin type inner

end Carried

/-! ## Hearings followed to their ends along a path -/

section Ends

variable {Message Other CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}
  [DecidableEq CoinType]

/-- **Two hearings that hear alike end together** along a path through the map. -/
theorem Hearing.Along.advance_done {change : Message → Other} {carry : Transcript → Later} :
    ∀ (path : Path Message CoinType Coin) {hearing : Hearing Message CoinType Coin Transcript}
      {other : Hearing Other CoinType Coin Later}, Hearing.Along change carry hearing other →
      ∀ transcript, hearing.advance path = some (.done transcript) →
        other.advance (Path.mapHeard change path) = some (.done (carry transcript))
  | [], _, _, along, transcript, reached => by
    simp only [Hearing.advance, Option.some.injEq] at reached
    subst reached
    cases along
    rfl
  | step :: rest, _, _, along, transcript, reached => by
    cases along with
    | done => simp [Hearing.advance] at reached
    | reject => simp [Hearing.advance] at reached
    | hear alike =>
      cases step with
      | heard message =>
        simp only [Hearing.advance] at reached
        exact Hearing.Along.advance_done rest (alike message) transcript reached
      | coin type value => simp [Hearing.advance] at reached
    | coin type alike =>
      cases step with
      | heard message => simp [Hearing.advance] at reached
      | coin said value =>
        simp only [Hearing.advance] at reached
        by_cases same : said = type
        · subst same
          simp only [dite_true] at reached
          have inner := Hearing.Along.advance_done rest (alike value) transcript reached
          simpa [Path.mapHeard, Path.Step.map, Hearing.advance] using inner
        · simp [same] at reached

variable {Plain Label : Type} {Handle : Label → Type} {View : Type}

/-- The handles that a hearing at names positioned at handles ends with are those it started
with and then those heard along the path. -/
theorem Hearing.positioned_handles :
    ∀ (path : Path (Heard Plain Label Handle) CoinType Coin)
      (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
      (table : Handles Label Handle) (transcript : View × Handles Label Handle),
      (hearing.positioned table).advance path = some (.done transcript) →
        transcript.2 = table ++ Heard.handles (Path.messages path)
  | [], hearing, table, transcript, reached => by
    cases hearing <;> simp [Hearing.positioned, Hearing.advance] at reached
    subst reached
    simp [Path.messages, Heard.handles]
  | step :: rest, hearing, table, transcript, reached => by
    cases hearing with
    | done view => simp [Hearing.positioned, Hearing.advance] at reached
    | reject => simp [Hearing.positioned, Hearing.advance] at reached
    | hear next =>
      cases step with
      | heard message =>
        simp only [Hearing.positioned, Hearing.advance] at reached
        have inner := Hearing.positioned_handles rest _ _ transcript reached
        rw [inner, List.append_assoc]
        cases message <;> simp [Path.messages, Heard.handles]
      | coin type value => simp [Hearing.positioned, Hearing.advance] at reached
    | coin type next =>
      cases step with
      | heard message => simp [Hearing.positioned, Hearing.advance] at reached
      | coin said value =>
        simp only [Hearing.positioned, Hearing.advance] at reached
        by_cases same : said = type
        · subst same
          simp only [dite_true] at reached
          have inner := Hearing.positioned_handles rest _ _ transcript reached
          simpa [Path.messages] using inner
        · simp [same] at reached

end Ends

end

end Demonstrandum
