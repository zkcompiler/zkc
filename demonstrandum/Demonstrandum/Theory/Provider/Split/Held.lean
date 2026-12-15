module

public import Demonstrandum.Theory.Provider.Split

/-!
# The walk and the replay at a table that holds cells

A walk over seeds that a table holds is the walk over more seeds held (`splitAtEnd_held_mono`),
and a walk to the end along some values is the walk along those values followed by any others
(`splitAtEnd_held_extend`). A walk with the cells drawn as they are first asked, at a table that
holds every cell that the walk reads, is the walk over the held cells
(`splitAtEnd_run_of_held`); from a table that holds no cell of the claim it is the walk over the
cells it leaves, and every cell that it adds is at the claim and at values up to the end of a
walk along some of the heard values (`splitAtEnd_member`).

The replay of a process read through a partial map of heard values, at values that do not all
read, gives nothing (`replay_reading_unread`), and the replay after some first values is the
replay from no values with the cells after them (`replay_after_first`). Two tables that hold
one seed at the keys of each nonempty list of values through two maps (`HeldAlike`) give one
replay of a process that hears before it draws a coin, from either table, in distribution
(`replay_heldAlike`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

public section

section Held

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed : Type}
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type))

/-- A walk over seeds that are held, with more seeds held: the same walk. -/
theorem splitAtEnd_held_mono (cells larger : List Message → Option Seed)
    (grown : ∀ before seed, cells before = some seed → larger before = some seed) :
    ∀ (rest : List Message) (hearing : Hearing Message CoinType Coin Transcript)
      (before : List Message) (found : Option (Transcript × List Message × List Message)),
      splitAtEnd draw cells hearing before rest = some found →
        splitAtEnd draw larger hearing before rest = some found
  | [], hearing, before, found, held => by
    rw [splitAtEnd.eq_1, settle_eq] at held ⊢
    by_cases coin : hearing.atCoin
    · simp only [coin, ↓reduceIte] at held ⊢
      rcases cell : cells before with _ | seed
      · simp [cell] at held
      · simp only [cell, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at held
        simpa only [grown before seed cell, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some] using held
    · simp only [coin, Bool.false_eq_true, ↓reduceIte] at held ⊢
      exact held
  | message :: rest, hearing, before, found, held => by
    rw [splitAtEnd.eq_2, settle_eq] at held ⊢
    by_cases coin : hearing.atCoin
    · simp only [coin, ↓reduceIte] at held ⊢
      rcases cell : cells before with _ | seed
      · simp [cell] at held
      · simp only [cell, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at held
        simp only [grown before seed cell, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some]
        rcases block : Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | next | _⟩ <;>
          simp only [block] at held ⊢
        · exact held
        · exact held
        · exact held
        · exact splitAtEnd_held_mono cells larger grown rest (next message) (before ++ [message])
            found held
        · exact held
    · simp only [coin, Bool.false_eq_true, ↓reduceIte] at held ⊢
      cases hearing with
      | hear next =>
        exact splitAtEnd_held_mono cells larger grown rest (next message) (before ++ [message])
          found held
      | _ => exact held

/-- **A walk to the end, with other values after it.** A walk over held seeds that reaches the
end of the process has heard the values up to the end, after which the rest came; along those
values followed by any others, it reaches the same end with the others after it. -/
theorem splitAtEnd_held_extend (cells : List Message → Option Seed) :
    ∀ (rest : List Message) (hearing : Hearing Message CoinType Coin Transcript)
      (before : List Message) (found : Transcript × List Message × List Message),
      splitAtEnd draw cells hearing before rest = some (some found) →
      ∃ consumed, found.2.1 = before ++ consumed ∧ rest = consumed ++ found.2.2 ∧
        ∀ later, splitAtEnd draw cells hearing before (consumed ++ later) =
          some (some (found.1, found.2.1, later))
  | [], hearing, before, found, held => by
    rw [splitAtEnd.eq_1, settle_eq] at held
    by_cases coin : hearing.atCoin
    · simp only [coin, ↓reduceIte] at held
      rcases cell : cells before with _ | seed
      · simp [cell] at held
      · simp only [cell, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at held
        rcases block : Hearing.blockFrom draw 0 hearing seed with
          _ | ⟨coins, transcript | _ | _ | _⟩ <;> simp only [block, reduceCtorEq,
            Option.some.injEq] at held
        subst held
        refine ⟨[], by simp, by simp, fun later => ?_⟩
        cases later <;>
          simp [splitAtEnd, settle_eq, coin, cell, block]
    · simp only [coin, Bool.false_eq_true, ↓reduceIte] at held
      cases hearing with
      | done transcript =>
        simp only [Option.pure_def, Option.some.injEq] at held
        subst held
        refine ⟨[], by simp, by simp, fun later => ?_⟩
        cases later <;> simp [splitAtEnd, settle]
      | _ => simp at held
  | message :: rest, hearing, before, found, held => by
    rw [splitAtEnd.eq_2, settle_eq] at held
    by_cases coin : hearing.atCoin
    · simp only [coin, ↓reduceIte] at held
      rcases cell : cells before with _ | seed
      · simp [cell] at held
      · simp only [cell, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at held
        rcases block : Hearing.blockFrom draw 0 hearing seed with
          _ | ⟨coins, transcript | _ | next | _⟩ <;> simp only [block, reduceCtorEq,
            Option.some.injEq] at held
        · subst held
          refine ⟨[], by simp, by simp, fun later => ?_⟩
          cases later <;>
            simp [splitAtEnd, settle_eq, coin, cell, block]
        · obtain ⟨consumed, ending, split, extended⟩ :=
            splitAtEnd_held_extend cells rest (next message) (before ++ [message]) found held
          refine ⟨message :: consumed, by simp [ending], by simp [split], fun later => ?_⟩
          rw [List.cons_append, splitAtEnd.eq_2, settle_eq]
          simp [coin, cell, block, extended later]
    · simp only [coin, Bool.false_eq_true, ↓reduceIte] at held
      cases hearing with
      | done transcript =>
        simp only [Option.pure_def, Option.some.injEq] at held
        subst held
        refine ⟨[], by simp, by simp, fun later => ?_⟩
        cases later <;> simp [splitAtEnd, settle]
      | hear next =>
        obtain ⟨consumed, ending, split, extended⟩ :=
          splitAtEnd_held_extend cells rest (next message) (before ++ [message]) found held
        refine ⟨message :: consumed, by simp [ending], by simp [split], fun later => ?_⟩
        rw [List.cons_append, splitAtEnd.eq_2, settle_eq]
        simpa [Hearing.atCoin] using extended later
      | coin => simp [Hearing.atCoin] at coin
      | reject => simp at held

end Held

section Replayed

variable {Message Other CoinType : Type} {Coin : CoinType → Type} {Transcript Seed : Type}
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type))

/-- A process that reads other values stands, after a block, at a process that reads them. -/
theorem Hearing.blockFrom_reading (read : Other → Option Message) :
    ∀ (hearing : Hearing Message CoinType Coin Transcript) (index : Nat) (seed : Seed)
      (found : Path Other CoinType Coin × Hearing Other CoinType Coin Transcript),
      Hearing.blockFrom draw index (hearing.reading read) seed = some found →
        ∃ inner : Hearing Message CoinType Coin Transcript, found.2 = inner.reading read
  | .coin type next, index, seed, found, drawn => by
    simp only [Hearing.reading, Hearing.blockFrom] at drawn
    rcases drawnValue : draw index type seed with _ | value
    · simp [drawnValue] at drawn
    · simp only [drawnValue] at drawn
      rcases inner : Hearing.blockFrom draw (index + 1) ((next value).reading read) seed with
        _ | ⟨rest, after⟩
      · simp [inner] at drawn
      · simp only [inner, Option.some.injEq] at drawn
        subst drawn
        exact Hearing.blockFrom_reading read (next value) (index + 1) seed (rest, after) inner
  | .done transcript, index, seed, found, drawn => ⟨.done transcript, by
    rw [show Hearing.blockFrom draw index ((Hearing.done transcript).reading read) seed =
      some ([], (Hearing.done transcript).reading read) from rfl] at drawn
    cases drawn; rfl⟩
  | .reject, index, seed, found, drawn => ⟨.reject, by
    rw [show Hearing.blockFrom draw index ((Hearing.reject : Hearing Message CoinType Coin
      Transcript).reading read) seed = some ([], (Hearing.reject : Hearing Message CoinType Coin
        Transcript).reading read) from rfl] at drawn
    cases drawn; rfl⟩
  | .hear next, index, seed, found, drawn => by
    simp only [Hearing.reading, Hearing.blockFrom, Option.some.injEq] at drawn
    subst drawn
    exact ⟨.hear next, by simp only [Hearing.reading]⟩

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- A process that reads other values, replayed on values one of which does not read, gives
nothing, whatever it draws. -/
theorem replay_reading_unread (read : Other → Option Message) (cell : List Other → m Seed) :
    ∀ (rest : List Other) (hearing : Hearing Message CoinType Coin Transcript)
      (before : List Other), rest.mapM read = none →
      replay draw cell (hearing.reading read) before rest =
        (fun _ => none) <$> replay draw cell (hearing.reading read) before rest
  | [], _, _, unread => by simp at unread
  | value :: rest, hearing, before, unread => by
    have step : ∀ inner : Hearing Message CoinType Coin Transcript,
        ∀ coins : Path Other CoinType Coin,
        (match some (coins, inner.reading read) with
          | some (coins, .hear next) => do
            let tail ← replay draw cell (next value) (before ++ [value]) rest
            pure (tail.map fun (path, transcript) =>
              (coins ++ .heard value :: path, transcript))
          | _ => pure none : m (Option (Path Other CoinType Coin × Transcript))) =
        (fun _ => none) <$> (match some (coins, inner.reading read) with
          | some (coins, .hear next) => do
            let tail ← replay draw cell (next value) (before ++ [value]) rest
            pure (tail.map fun (path, transcript) =>
              (coins ++ .heard value :: path, transcript))
          | _ => pure none : m (Option (Path Other CoinType Coin × Transcript))) := by
      intro inner coins
      cases inner with
      | hear next =>
        simp only [Hearing.reading]
        rcases reads : read value with _ | message
        · simp [replay_reject]
        · have later : rest.mapM read = none := by
            rcases values : rest.mapM read with _ | values
            · rfl
            · rw [List.mapM_cons, reads, values] at unread
              simp at unread
          simp only [map_bind, map_pure]
          conv_lhs => rw [replay_reading_unread read cell rest (next message) (before ++ [value])
            later]
          simp
      | _ => simp [Hearing.reading]
    rw [replay.eq_2, settle_eq]
    by_cases coin : (hearing.reading read).atCoin
    · simp only [coin, ↓reduceIte, map_bind]
      refine bind_congr fun seed => ?_
      rcases drawn : Hearing.blockFrom draw 0 (hearing.reading read) seed with _ | found
      · simp
      · obtain ⟨inner, reached⟩ := Hearing.blockFrom_reading draw read hearing 0 seed found drawn
        obtain ⟨coins, after⟩ := found
        dsimp only at reached
        subst reached
        exact step inner coins
    · simp only [coin, Bool.false_eq_true, ↓reduceIte]
      exact step hearing []

/-- A replay after values heard first is the replay from no values, with cells at the values
heard first and those after them. -/
theorem replay_after_first (cell : List Message → m Seed) (first : List Message) :
    ∀ (rest : List Message) (hearing : Hearing Message CoinType Coin Transcript)
      (before : List Message),
      replay draw cell hearing (first ++ before) rest =
        replay draw (fun later => cell (first ++ later)) hearing before rest
  | [], hearing, before => by
    rw [replay.eq_1, replay.eq_1]
    cases hearing <;> rfl
  | message :: rest, hearing, before => by
    rw [replay.eq_2, replay.eq_2]
    have shifted := replay_after_first cell first rest
    cases hearing <;> simp [settle, shifted]

end Replayed

section Related

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed K K' : Type}
  [DecidableEq K] [DecidableEq K'] [SampleableType Seed]
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
  (left : List Message → K) (right : List Message → K')

/-- Two tables that hold one seed at the key of each nonempty list of values through two
maps. -/
@[expose] def HeldAlike (first : (Table K Seed).QueryCache)
    (second : (Table K' Seed).QueryCache) : Prop :=
  ∀ heard, heard ≠ [] → second (right heard) = first (left heard)

/-- A cell asked of two tables held alike, at the keys of one nonempty list of values, gives
one seed and keeps the tables held alike. -/
theorem randomOracle_heldAlike (leftInjective : Function.Injective left)
    (rightInjective : Function.Injective right) {first : (Table K Seed).QueryCache}
    {second : (Table K' Seed).QueryCache} (alike : HeldAlike left right first second)
    {heard : List Message} (nonempty : heard ≠ []) {α : Type}
    (continued : Seed × (Table K Seed).QueryCache → ProbComp α)
    (continued' : Seed × (Table K' Seed).QueryCache → ProbComp α)
    (same : ∀ seed first' second', HeldAlike left right first' second' →
      continued (seed, first') =ᵈ continued' (seed, second')) :
    (((Table K Seed).randomOracle (left heard)).run first >>= continued) =ᵈ
      (((Table K' Seed).randomOracle (right heard)).run second >>= continued') := by
  rcases held : first (left heard) with _ | seed
  · have held' : second (right heard) = none := by rw [alike heard nonempty, held]
    rw [randomOracle_run_fresh held, randomOracle_run_fresh held']
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun seed => same seed _ _ fun other nonempty' => ?_
    by_cases equal : other = heard
    · subst equal
      simp [QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ (fun same' => equal (rightInjective same')),
        QueryCache.cacheQuery_of_ne _ _ (fun same' => equal (leftInjective same'))]
      exact alike other nonempty'
  · have held' : second (right heard) = some seed := by rw [alike heard nonempty, held]
    rw [randomOracle_run_held held, randomOracle_run_held held']
    simp only [pure_bind]
    exact same seed first second alike

/-- **Replays over two tables held alike.** A process that hears before it draws a coin,
replayed on one list of values over two tables held alike, with cells at the keys of the
values heard so far through the two maps, gives one result in distribution. -/
theorem replay_heldAlike (leftInjective : Function.Injective left)
    (rightInjective : Function.Injective right) :
    ∀ (rest : List Message) (hearing : Hearing Message CoinType Coin Transcript)
      (before : List Message) (first : (Table K Seed).QueryCache)
      (second : (Table K' Seed).QueryCache), HeldAlike left right first second →
      (before ≠ [] ∨ hearing.HearsFirst) →
      (replay draw (fun heard => (Table K Seed).randomOracle (left heard)) hearing before
          rest).run' first =ᵈ
        (replay draw (fun heard => (Table K' Seed).randomOracle (right heard)) hearing before
          rest).run' second
  | [], hearing, before, first, second, alike, start => by
    rw [replay.eq_1, replay.eq_1, settle_eq, settle_eq]
    by_cases coin : hearing.atCoin
    · have nonempty : before ≠ [] := by
        rcases start with nonempty | hears
        · exact nonempty
        · cases hearing <;> simp_all [Hearing.atCoin, Hearing.HearsFirst]
      simp only [coin, ↓reduceIte, StateT.run'_eq, StateT.run_bind, map_bind]
      refine randomOracle_heldAlike left right leftInjective rightInjective alike nonempty _ _
        fun seed _ _ _ => ?_
      rcases Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | _ | _⟩ <;> simp
    · simp only [coin, Bool.false_eq_true, ↓reduceIte]
      cases hearing <;> simp
  | message :: rest, hearing, before, first, second, alike, start => by
    rw [replay.eq_2, replay.eq_2, settle_eq, settle_eq]
    by_cases coin : hearing.atCoin
    · have nonempty : before ≠ [] := by
        rcases start with nonempty | hears
        · exact nonempty
        · cases hearing <;> simp_all [Hearing.atCoin, Hearing.HearsFirst]
      simp only [coin, ↓reduceIte, StateT.run'_eq, StateT.run_bind, map_bind]
      refine randomOracle_heldAlike left right leftInjective rightInjective alike nonempty _ _
        fun seed first' second' alike' => ?_
      rcases Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | next | _⟩
      · simp
      · simp
      · simp
      · have inner := replay_heldAlike leftInjective rightInjective rest (next message)
          (before ++ [message]) first' second' alike' (Or.inl (by simp))
        simp only [StateT.run'_eq] at inner
        simp only [StateT.run_bind, StateT.run_pure, map_bind, map_pure]
        simpa only [Functor.map_map, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
          pure_bind] using
          inner.map (Option.map fun found => (coins ++ .heard message :: found.1, found.2))
      · simp
    · simp only [coin, Bool.false_eq_true, ↓reduceIte]
      cases hearing with
      | hear next =>
        simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
        have inner := replay_heldAlike leftInjective rightInjective rest (next message)
          (before ++ [message]) first second alike (Or.inl (by simp))
        simp only [StateT.run'_eq] at inner
        simpa only [Functor.map_map, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
          pure_bind] using
          inner.map (Option.map fun found => ([] ++ .heard message :: found.1, found.2))
      | _ => simp

end Related

section Cached

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Claim Seed : Type}
  [DecidableEq Claim] [DecidableEq Message] [SampleableType Seed]
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (claim : Claim)

/-- **A walk over the cells that a table holds is the walk drawing them.** Where every cell that
the walk of a process reads is held by a table, the walk with the cells drawn as they are first
asked, on that table or a larger one, gives the walk over the held cells and keeps the table. -/
theorem splitAtEnd_run_of_held :
    ∀ (rest : List Message) (hearing : Hearing Message CoinType Coin Transcript)
      (before : List Message) (table : (Cells Claim Message Seed).QueryCache)
      (found : Option (Transcript × List Message × List Message)),
      splitAtEnd (m := Option) draw (fun before => table (claim, before)) hearing before rest =
        some found →
      ∀ larger, table ≤ larger →
        (splitAtEnd draw (fun before => (Cells Claim Message Seed).randomOracle (claim, before))
          hearing before rest).run larger = pure (found, larger)
  | [], hearing, before, table, found, held, larger, grown => by
    rw [splitAtEnd.eq_1, settle_eq] at held ⊢
    by_cases coin : hearing.atCoin
    · simp only [coin, ↓reduceIte] at held ⊢
      rcases cell : table (claim, before) with _ | seed
      · simp [cell] at held
      · simp only [cell, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at held
        rw [StateT.run_bind, randomOracle_run_held (grown cell), pure_bind]
        rcases block : Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | _ | _⟩ <;>
          simp_all
    · simp only [coin, Bool.false_eq_true, ↓reduceIte] at held ⊢
      cases hearing <;> simp_all [Hearing.atCoin]
  | message :: rest, hearing, before, table, found, held, larger, grown => by
    rw [splitAtEnd.eq_2, settle_eq] at held ⊢
    by_cases coin : hearing.atCoin
    · simp only [coin, ↓reduceIte] at held ⊢
      rcases cell : table (claim, before) with _ | seed
      · simp [cell] at held
      · simp only [cell, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at held
        rw [StateT.run_bind, randomOracle_run_held (grown cell), pure_bind]
        rcases block : Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | next | _⟩
        · simp_all
        · simp_all
        · simp_all
        · simp only [block] at held ⊢
          exact splitAtEnd_run_of_held rest (next message) (before ++ [message]) table found held
            larger grown
        · simp_all
    · simp only [coin, Bool.false_eq_true, ↓reduceIte] at held ⊢
      cases hearing with
      | hear next =>
        simp only at held ⊢
        exact splitAtEnd_run_of_held rest (next message) (before ++ [message]) table found held
          larger grown
      | coin => simp [Hearing.atCoin] at coin
      | _ => simp_all

omit [DecidableEq Claim] [DecidableEq Message] [SampleableType Seed] in
/-- The walk over the cells that a table holds, at a cell that it holds where the process
stands at a coin, on no more values: the block drawn from the seed, which ends the walk where
it ends the process. Its values after the end are none. -/
theorem splitAtEnd_held_nil (table : (Cells Claim Message Seed).QueryCache)
    (hearing : Hearing Message CoinType Coin Transcript) (before : List Message) {seed : Seed}
    (held : table (claim, before) = some seed) (coin : hearing.atCoin = true) :
    ∃ found, splitAtEnd (m := Option) draw (fun before => table (claim, before)) hearing before
      [] = some found ∧ ∀ result, found = some result → result.2.2 = [] := by
  rw [splitAtEnd.eq_1, settle_eq]
  simp only [coin, ↓reduceIte, held, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rcases Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | _ | _⟩ <;> simp

/-- **What a walk that draws its cells leaves.** A walk of a process along heard values, with
the cells drawn as they are first asked, keeps what the table held; it is the walk over the
cells of the table that it left; and a cell that it drew is of the claim, at the values before
and some of the heard values, along which the walk over the cells of the table that it left
reaches no values after the end. -/
theorem splitAtEnd_member :
    ∀ (rest : List Message) (hearing : Hearing Message CoinType Coin Transcript)
      (before : List Message) (cache : (Cells Claim Message Seed).QueryCache)
      (walked : Option (Transcript × List Message × List Message) ×
        (Cells Claim Message Seed).QueryCache),
      walked ∈ support ((splitAtEnd draw (fun before =>
        (Cells Claim Message Seed).randomOracle (claim, before)) hearing before rest).run
          cache) →
      cache ≤ walked.2 ∧
        splitAtEnd (m := Option) draw (fun before => walked.2 (claim, before)) hearing before
          rest = some walked.1 ∧
        ∀ key, cache key = none → walked.2 key ≠ none → key.1 = claim ∧ ∃ consumed,
          key.2 = before ++ consumed ∧ ∃ found, splitAtEnd (m := Option) draw
            (fun before => walked.2 (claim, before)) hearing before consumed = some found ∧
            ∀ result, found = some result → result.2.2 = []
  | [], hearing, before, cache, walked, member => by
    rw [splitAtEnd.eq_1, settle_eq] at member ⊢
    by_cases coin : hearing.atCoin
    · simp only [coin, ↓reduceIte, StateT.run_bind, support_bind, Set.mem_iUnion] at member ⊢
      obtain ⟨⟨seed, drawn⟩, cellMember, member⟩ := member
      have grown := QueryImpl.withCaching_cache_le _ _ _ _ cellMember
      have cached := QueryImpl.withCaching_run_caches _ _ _ _ cellMember
      have others := randomOracle_run_other cellMember
      dsimp only at grown cached others member
      obtain ⟨result, final⟩ := walked
      have settled : final = drawn ∧ result = (match Hearing.blockFrom draw 0 hearing seed with
          | some (_, .done transcript) => some (transcript, before, [])
          | _ => none) := by
        revert member
        rcases Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | _ | _⟩ <;>
          simp [and_comm]
      obtain ⟨rfl, rfl⟩ := settled
      refine ⟨grown, ?_, fun key fresh present => ?_⟩
      · simp only [cached, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        rcases Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | _ | _⟩ <;> rfl
      · have here : key = (claim, before) := by
          by_contra apart
          exact present (by rw [others key apart, fresh])
        subst here
        exact ⟨rfl, [], by simp, splitAtEnd_held_nil draw claim final hearing before cached coin⟩
    · simp only [coin, Bool.false_eq_true, ↓reduceIte] at member ⊢
      obtain ⟨result, final⟩ := walked
      cases hearing with
      | coin => simp [Hearing.atCoin] at coin
      | done transcript =>
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at member
        obtain ⟨rfl, rfl⟩ := member
        exact ⟨le_rfl, rfl, fun key fresh present => absurd fresh present⟩
      | _ =>
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at member
        obtain ⟨rfl, rfl⟩ := member
        exact ⟨le_rfl, rfl, fun key fresh present => absurd fresh present⟩
  | message :: rest, hearing, before, cache, walked, member => by
    rw [splitAtEnd.eq_2, settle_eq] at member ⊢
    by_cases coin : hearing.atCoin
    · simp only [coin, ↓reduceIte, StateT.run_bind, support_bind, Set.mem_iUnion] at member ⊢
      obtain ⟨⟨seed, drawn⟩, cellMember, member⟩ := member
      have grown := QueryImpl.withCaching_cache_le _ _ _ _ cellMember
      have cached := QueryImpl.withCaching_run_caches _ _ _ _ cellMember
      have others := randomOracle_run_other cellMember
      dsimp only at grown cached others member
      have here : ∀ key, cache key = none → drawn key ≠ none → key = (claim, before) :=
        fun key fresh present => by
          by_contra apart
          exact present (by rw [others key apart, fresh])
      rcases block : Hearing.blockFrom draw 0 hearing seed with
        _ | ⟨coins, transcript | _ | next | ⟨type, next⟩⟩
      · simp only [block, StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        refine ⟨grown, by simp [cached, block], fun key fresh present => ?_⟩
        obtain rfl := here key fresh present
        exact ⟨rfl, [], by simp, splitAtEnd_held_nil draw claim drawn hearing before cached coin⟩
      · simp only [block, StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        refine ⟨grown, by simp [cached, block], fun key fresh present => ?_⟩
        obtain rfl := here key fresh present
        exact ⟨rfl, [], by simp, splitAtEnd_held_nil draw claim drawn hearing before cached coin⟩
      · simp only [block, StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        refine ⟨grown, by simp [cached, block], fun key fresh present => ?_⟩
        obtain rfl := here key fresh present
        exact ⟨rfl, [], by simp, splitAtEnd_held_nil draw claim drawn hearing before cached coin⟩
      · simp only [block] at member
        obtain ⟨inner, walk, drawnKeys⟩ := splitAtEnd_member rest (next message)
          (before ++ [message]) drawn walked member
        refine ⟨grown.trans inner, by simp [inner cached, block, walk], fun key fresh present => ?_⟩
        by_cases atDrawn : drawn key = none
        · obtain ⟨claimEq, consumed, keyEq, found, walkFound, ends⟩ :=
            drawnKeys key atDrawn present
          refine ⟨claimEq, message :: consumed, by simp [keyEq], found, ?_, ends⟩
          rw [splitAtEnd.eq_2, settle_eq]
          simp [coin, inner cached, block, walkFound]
        · obtain rfl := here key fresh atDrawn
          exact ⟨rfl, [], by simp, splitAtEnd_held_nil draw claim walked.2 hearing before
            (inner cached) coin⟩
      · simp only [block, StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        refine ⟨grown, by simp [cached, block], fun key fresh present => ?_⟩
        obtain rfl := here key fresh present
        exact ⟨rfl, [], by simp, splitAtEnd_held_nil draw claim drawn hearing before cached coin⟩
    · simp only [coin, Bool.false_eq_true, ↓reduceIte] at member ⊢
      cases hearing with
      | coin => simp [Hearing.atCoin] at coin
      | hear next =>
        simp only at member ⊢
        obtain ⟨inner, walk, drawnKeys⟩ := splitAtEnd_member rest (next message)
          (before ++ [message]) cache walked member
        refine ⟨inner, walk, fun key fresh present => ?_⟩
        obtain ⟨claimEq, consumed, keyEq, found, walkFound, ends⟩ := drawnKeys key fresh present
        refine ⟨claimEq, message :: consumed, by simp [keyEq], found, ?_, ends⟩
        rw [splitAtEnd.eq_2, settle_eq]
        simpa [Hearing.atCoin] using walkFound
      | done transcript =>
        obtain ⟨result, final⟩ := walked
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at member
        obtain ⟨rfl, rfl⟩ := member
        exact ⟨le_rfl, rfl, fun key fresh present => absurd fresh present⟩
      | reject =>
        obtain ⟨result, final⟩ := walked
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at member
        obtain ⟨rfl, rfl⟩ := member
        exact ⟨le_rfl, rfl, fun key fresh present => absurd fresh present⟩

end Cached

end

end Demonstrandum
