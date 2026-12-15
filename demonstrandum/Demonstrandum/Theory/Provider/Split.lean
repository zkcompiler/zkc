module

public import Demonstrandum.Theory.Commitment.Replay

/-!
# Heard values split at the end of a hearing process

A process followed by another is walked along heard values to the end of the first
(`splitAtEnd`): the transcript of the first, the values up to its end and the values after it.
Where the second never stands at a coin (`Hearing.atCoin`), the coins of the first's last block
are the whole block, so the replay of the two in sequence is the walk of the first and then the
replay of the second, from the values up to the end, on the values after it
(`replay_bind_split`). The walk of a positioned process splits the heard values: the values up
to the end are those before and some heard values, the rest of the heard values come after
them, and the handles of the transcript are the ones before and the ones of those heard values
(`splitAtEnd_positioned_filter`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

section Split

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Later Seed : Type}
  {m : Type → Type} [Monad m]

/-- Where heard values run a hearing process to its end, with the coins of each block drawn
from the seed that `cell` gives at the values heard before the block: the transcript, the
values up to the end and the values after it. None where the values leave the process, a draw
gives nothing, or the values end before the process. `before` are the values heard so far. -/
def splitAtEnd (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) :
    Hearing Message CoinType Coin Transcript → (before rest : List Message) →
      m (Option (Transcript × List Message × List Message))
  | hearing, before, [] => do
    match ← settle draw cell hearing before with
    | some (_, .done transcript) => pure (some (transcript, before, []))
    | _ => pure none
  | hearing, before, message :: rest => do
    match ← settle draw cell hearing before with
    | some (_, .done transcript) => pure (some (transcript, before, message :: rest))
    | some (_, .hear next) => splitAtEnd draw cell (next message) (before ++ [message]) rest
    | _ => pure none

/-- The rest of a replay of a process followed by another, after the walk of the first: the
replay of the second from the values up to the end, on the values after it, with its path
forgotten. -/
def replayAfterSplit (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) (after : Transcript → Hearing Message CoinType Coin Later) :
    Option (Transcript × List Message × List Message) → m (Option Later)
  | none => pure none
  | some (transcript, before, rest) =>
    Option.map Prod.snd <$> replay draw cell (after transcript) before rest

/-- What a walk of a positioned process gives: the values up to the end are those before and
some heard values, after which the rest of the heard values come, and the handles of the
transcript are the ones before and the ones of those heard values. -/
abbrev SplitPositioned {Plain Label : Type} {Handle : Label → Type} {View : Type}
    (table : Handles Label Handle) (before heard : List (Heard Plain Label Handle))
    (found : (View × Handles Label Handle) × List (Heard Plain Label Handle) ×
      List (Heard Plain Label Handle)) : Prop :=
  found.2.1 = before ++ found.2.1.drop before.length ∧
    found.2.1.drop before.length ++ found.2.2 = heard ∧
    found.1.2 = table ++ Heard.handles (found.2.1.drop before.length)

end Split

end

public section

section Bind

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Later Seed : Type}
  {m : Type → Type} [Monad m] [LawfulMonad m]
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)
  (after : Transcript → Hearing Message CoinType Coin Later)

/-- **The replay of a process followed by another is the walk of the first and then the replay
of the second.** Where the second never stands at a coin, the replay of the two in sequence,
with its path forgotten, walks the first along the heard values to its end and replays the
second on the values after it. -/
theorem replay_bind_split (noCoin : ∀ transcript, (after transcript).atCoin = false) :
    ∀ (hearing : Hearing Message CoinType Coin Transcript) (before heard : List Message),
      Option.map Prod.snd <$> replay draw cell (hearing.bind after) before heard =
        splitAtEnd draw cell hearing before heard >>= replayAfterSplit draw cell after
  | hearing, before, [] => by
    cases hearing with
    | coin type next =>
      have bound : (Hearing.coin type next).bind after =
          .coin type fun value => (next value).bind after := rfl
      rw [replay.eq_1, splitAtEnd.eq_1, bound]
      simp only [settle, bind_map_left, map_bind, bind_assoc]
      refine bind_congr fun seed => ?_
      rw [← bound, Hearing.blockFrom_bind draw after noCoin]
      rcases Hearing.blockFrom draw 0 (Hearing.coin type next) seed with _ | ⟨coins, reached⟩
      · simp [replayAfterSplit]
      · cases reached with
        | done transcript =>
          have notCoin := noCoin transcript
          simp only [Option.map_some, Hearing.bind, pure_bind, replayAfterSplit, replay.eq_1]
          rw [settle_eq]
          simp only [notCoin, Bool.false_eq_true, ↓reduceIte]
          rcases after transcript with _ | _ | _ | _ <;> simp
        | _ => simp [Hearing.bind, replayAfterSplit]
    | done transcript =>
      simp [splitAtEnd, settle, Hearing.bind, replayAfterSplit]
    | reject => simp [replay, splitAtEnd, settle, Hearing.bind, replayAfterSplit]
    | hear next => simp [replay, splitAtEnd, settle, Hearing.bind, replayAfterSplit]
  | hearing, before, message :: rest => by
    have heard : ∀ (coins : Path Message CoinType Coin)
        (next : Message → Hearing Message CoinType Coin Transcript),
        (Option.map Prod.snd <$> (do
          let tail ← replay draw cell ((next message).bind after) (before ++ [message]) rest
          pure (tail.map fun (path, transcript) => (coins ++ .heard message :: path,
            transcript)))) =
          splitAtEnd draw cell (next message) (before ++ [message]) rest >>=
            replayAfterSplit draw cell after := by
      intro coins next
      rw [← replay_bind_split noCoin (next message) (before ++ [message]) rest]
      simp only [bind_pure_comp, Functor.map_map]
      congr 1
      funext tail
      rcases tail with _ | ⟨path, transcript⟩ <;> rfl
    cases hearing with
    | coin type next =>
      have bound : (Hearing.coin type next).bind after =
          .coin type fun value => (next value).bind after := rfl
      rw [replay.eq_2, splitAtEnd.eq_2, bound]
      simp only [settle, bind_map_left, map_bind, bind_assoc]
      refine bind_congr fun seed => ?_
      rw [← bound, Hearing.blockFrom_bind draw after noCoin]
      rcases Hearing.blockFrom draw 0 (Hearing.coin type next) seed with _ | ⟨coins, reached⟩
      · simp [replayAfterSplit]
      · cases reached with
        | done transcript =>
          have notCoin := noCoin transcript
          simp only [Option.map_some, Hearing.bind, pure_bind, replayAfterSplit, replay.eq_2]
          rw [settle_eq]
          simp only [notCoin, Bool.false_eq_true, ↓reduceIte]
          rcases found : after transcript with _ | _ | next' | _
          · simp
          · simp
          · simp only [map_bind]
            refine bind_congr fun tail => ?_
            rcases tail with _ | ⟨path, later⟩ <;> simp
          · simp
        | hear next' =>
          simp only [Option.map_some, Hearing.bind]
          exact heard coins next'
        | _ => simp [Hearing.bind, replayAfterSplit]
    | done transcript =>
      simp only [Hearing.bind, splitAtEnd, settle, pure_bind, replayAfterSplit]
    | reject => simp [replay, splitAtEnd, settle, Hearing.bind, replayAfterSplit]
    | hear next =>
      simp only [replay.eq_2, splitAtEnd.eq_2, Hearing.bind, settle, pure_bind]
      exact heard [] next

end Bind

section Positioned

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {View Seed : Type}
  {Handle : Label → Type} (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
  [DecidableEq Plain] [DecidableEq Label] [∀ label, DecidableEq (Handle label)]
  {m : Type → Type} [Monad m] [LawfulMonad m] (cell : List (Heard Plain Label Handle) → m Seed)

/-- What a walk of a positioned process gives is split as the heard values are
(`SplitPositioned`). -/
theorem splitAtEnd_positioned_filter :
    ∀ (heard : List (Heard Plain Label Handle))
      (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
      (table : Handles Label Handle) (before : List (Heard Plain Label Handle)),
      splitAtEnd draw cell (hearing.positioned table) before heard =
        Option.filter (fun found => decide (SplitPositioned table before heard found)) <$>
          splitAtEnd draw cell (hearing.positioned table) before heard
  | [], hearing, table, before => by
    rw [splitAtEnd.eq_1, settle_eq]
    split
    · simp only [map_bind]
      refine bind_congr fun seed => ?_
      rw [Hearing.blockFrom_positioned]
      rcases Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | _ | _⟩
      · simp
      · simp [Hearing.positioned, Option.filter, SplitPositioned, Heard.handles]
      all_goals simp [Hearing.positioned]
    · cases hearing with
      | done view =>
        simp [Hearing.positioned, Option.filter, SplitPositioned, Heard.handles]
      | coin type next => simp [Hearing.positioned, Hearing.atCoin] at *
      | _ => simp [Hearing.positioned]
  | message :: rest, hearing, table, before => by
    have tailStep : ∀ (next : Heard Plain Label (Name Label) → Hearing (Heard Plain Label
        (Name Label)) CoinType Coin View),
        splitAtEnd draw cell ((next (Heard.named table.length message)).positioned
          (table ++ Heard.handles [message])) (before ++ [message]) rest =
        Option.filter (fun found => decide (SplitPositioned table before (message :: rest)
          found)) <$> splitAtEnd draw cell ((next (Heard.named table.length message)).positioned
            (table ++ Heard.handles [message])) (before ++ [message]) rest := by
      intro next
      rw [splitAtEnd_positioned_filter rest]
      simp only [Functor.map_map]
      congr 1
      funext found
      rcases found with _ | found
      · rfl
      · by_cases holds : SplitPositioned (table ++ Heard.handles [message]) (before ++ [message])
            rest found
        · obtain ⟨prefixed, heardRest, handlesRest⟩ := holds
          have dropped : found.2.1.drop before.length =
              message :: found.2.1.drop (before ++ [message]).length := by
            conv_lhs => rw [prefixed]
            simp
          have outer : SplitPositioned table before (message :: rest) found := by
            refine ⟨?_, ?_, ?_⟩
            · rw [dropped]
              conv_lhs => rw [prefixed]
              simp
            · rw [dropped, List.cons_append, heardRest]
            · rw [dropped, handlesRest, List.append_assoc]
              congr 1
              cases message <;> rfl
          have inner : SplitPositioned (table ++ Heard.handles [message]) (before ++ [message])
              rest found := ⟨prefixed, heardRest, handlesRest⟩
          simp only [Option.filter_some, decide_eq_true inner,
            decide_eq_true outer, ↓reduceIte]
        · simp [Option.filter, holds]
    rw [splitAtEnd.eq_2, settle_eq]
    split
    · simp only [map_bind]
      refine bind_congr fun seed => ?_
      rw [Hearing.blockFrom_positioned]
      rcases Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | next | _⟩
      · simp
      · simp [Hearing.positioned, Option.filter, SplitPositioned, Heard.handles]
      · simp [Hearing.positioned]
      · exact tailStep next
      · simp [Hearing.positioned]
    · cases hearing with
      | done view =>
        simp [Hearing.positioned, Option.filter, SplitPositioned, Heard.handles]
      | hear next => exact tailStep next
      | coin type next => simp [Hearing.positioned, Hearing.atCoin] at *
      | _ => simp [Hearing.positioned]

end Positioned

end

end Demonstrandum
