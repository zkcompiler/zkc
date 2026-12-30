module

public import Demonstrandum.Theory.Oracle
public import Demonstrandum.Theory.StateRestoration
import Demonstrandum.Theory.Interaction.Paths
import Demonstrandum.Theory.StateRestoration.Replay
import Demonstrandum.Theory.StateRestoration.TableWorld

/-!
# Heard values split at the end of a hearing process

A process followed by another is walked along heard values to the end of the first
(`splitAtEnd`): the transcript of the first, the values up to its end and the values after it.
Where the second never stands at a coin (`Hearing.atCoin`), the coins of the first's last block
are the whole block, so the replay of the two in sequence is the walk of the first and then the
replay of the second, from the values up to the end, on the values after it
(`replay_bind_split`). Along more values than the two in sequence can hear, the walk of the
first and the replay of the second give nothing, wherever the second stands first
(`splitAtEnd_bind_eq_none_of_heardAtMost`). The walk of a positioned process splits the heard
values: the values up to the end are those before and some heard values, the rest of the heard
values come after them, and the handles of the transcript are the ones before and the ones of those
heard values (`splitAtEnd_positioned_filter`).

A walk with the cells of a table keeps what the table held, and the replay of the process
along the values that the walk heard, on the table it left, gives the walk's transcript
(`replay_of_splitAtEnd`). The walks of a positioned process from two tables related through a
map of heard values (`CellsRelated`), along the values and along them through the map, give
one transcript in distribution (`splitAtEnd_coupled`).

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

/-- A map of monads moves through a walk: the walk whose cells are the images. -/
theorem splitAtEnd_mmap {Message CoinType : Type} {Coin : CoinType → Type}
    {Transcript Seed : Type} {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m]
    [LawfulMonad n] (F : m →ᵐ n) (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) :
    ∀ (hearing : Hearing Message CoinType Coin Transcript) (before rest : List Message),
      F (splitAtEnd draw cell hearing before rest) =
        splitAtEnd draw (fun before => F (cell before)) hearing before rest
  | hearing, before, [] => by
    simp only [splitAtEnd, MonadHom.mmap_bind, settle_mmap]
    refine bind_congr fun found => ?_
    split <;> exact MonadHom.mmap_pure _ _
  | hearing, before, message :: rest => by
    simp only [splitAtEnd, MonadHom.mmap_bind, settle_mmap]
    refine bind_congr fun found => ?_
    split
    · exact MonadHom.mmap_pure _ _
    · exact splitAtEnd_mmap F draw cell _ (before ++ [message]) rest
    · exact MonadHom.mmap_pure _ _

/-- The walk of a computation over oracles, simulated, is the walk whose cells are simulated. -/
theorem simulateQ_splitAtEnd {Message CoinType : Type} {Coin : CoinType → Type}
    {Transcript Seed ι : Type} {spec : OracleSpec ι} {r : Type → Type} [Monad r] [LawfulMonad r]
    (impl : QueryImpl spec r) (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → OracleComp spec Seed)
    (hearing : Hearing Message CoinType Coin Transcript) (before rest : List Message) :
    simulateQ impl (splitAtEnd draw cell hearing before rest) =
      splitAtEnd draw (fun before => simulateQ impl (cell before)) hearing before rest :=
  splitAtEnd_mmap (simulateQ' impl) draw cell hearing before rest

section Blocks

variable {Message Other CoinType : Type} {Coin : CoinType → Type} {Transcript Later Seed : Type}
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type))

/-- The coins of a path, at any type of heard values: a block draws no heard value. -/
@[expose] def Path.coins : Path Message CoinType Coin → Path Other CoinType Coin
  | [] => []
  | .heard _ :: rest => Path.coins rest
  | .coin type value :: rest => .coin type value :: Path.coins rest

/-- A block of a hearing process followed by one that never stands at a coin is the block of the
first, followed by the second. -/
theorem Hearing.blockFrom_bind (after : Transcript → Hearing Message CoinType Coin Later)
    (noCoin : ∀ transcript, (after transcript).atCoin = false) :
    ∀ (index : Nat) (hearing : Hearing Message CoinType Coin Transcript) (seed : Seed),
      Hearing.blockFrom draw index (hearing.bind after) seed =
        (Hearing.blockFrom draw index hearing seed).map fun drawn => (drawn.1, drawn.2.bind after)
  | index, .coin type next, seed => by
    simp only [Hearing.bind, Hearing.blockFrom]
    cases draw index type seed with
    | none => rfl
    | some value =>
      simp only
      rw [Hearing.blockFrom_bind after noCoin (index + 1) (next value) seed]
      cases Hearing.blockFrom draw (index + 1) (next value) seed <;> rfl
  | index, .done transcript, seed => by
    have notCoin := noCoin transcript
    simp only [Hearing.bind, Hearing.blockFrom, Option.map_some]
    cases found : after transcript with
    | coin _ _ => simp [found, Hearing.atCoin] at notCoin
    | done _ | reject | hear _ => rfl
  | index, .reject, seed => rfl
  | index, .hear next, seed => rfl

end Blocks

section Positioned

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {View Seed : Type}
  {Handle : Label → Type} (draw : Nat → (type : CoinType) → Seed → Option (Coin type))

/-- A block of a positioned hearing process is the block of the one at names, positioned. -/
theorem Hearing.blockFrom_positioned (table : Handles Label Handle) :
    ∀ (index : Nat) (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
      (seed : Seed),
      Hearing.blockFrom draw index (hearing.positioned table) seed =
        (Hearing.blockFrom draw index hearing seed).map fun drawn =>
          (Path.coins drawn.1, drawn.2.positioned table)
  | index, .coin type next, seed => by
    simp only [Hearing.positioned, Hearing.blockFrom]
    cases draw index type seed with
    | none => rfl
    | some value =>
      simp only
      rw [Hearing.blockFrom_positioned table (index + 1) (next value) seed]
      cases Hearing.blockFrom draw (index + 1) (next value) seed <;> rfl
  | index, .done _, seed => rfl
  | index, .reject, seed => rfl
  | index, .hear _, seed => rfl

end Positioned

/-- Two pure computations of one value are one in distribution. -/
theorem evalDistEq_pure {α : Type} {first second : α} (same : first = second) :
    (pure first : ProbComp α) =ᵈ (pure second : ProbComp α) :=
  same ▸ EvalDistEq.rfl

section Coupling

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {View Claim Seed : Type}
  {Com Salted : Label → Type}
  [DecidableEq Plain] [DecidableEq Label] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Salted label)] [DecidableEq Claim] [SampleableType Seed]
  (attach : Heard Plain Label Com → Heard Plain Label Salted)
  (messages : Nat) (claim : Claim)

/-- Two tables of cells that hold one seed at a key of heard values among the first
`messages` and at the key of those values through `attach`. -/
@[expose] def CellsRelated (committed : (Cells Claim (Heard Plain Label Com) Seed).QueryCache)
    (ideal : (Cells Claim (Heard Plain Label Salted) Seed).QueryCache) : Prop :=
  ∀ before : List (Heard Plain Label Com), before.length ≤ messages →
    ideal (claim, before.map attach) = committed (claim, before)

/-- A cell asked of two related tables at a key and at the key through `attach` gives one seed
and keeps the tables related. -/
theorem cells_coupled (injective : Function.Injective attach)
    {committed : (Cells Claim (Heard Plain Label Com) Seed).QueryCache}
    {ideal : (Cells Claim (Heard Plain Label Salted) Seed).QueryCache}
    (related : CellsRelated attach messages claim committed ideal)
    {before : List (Heard Plain Label Com)} (short : before.length ≤ messages) {α : Type}
    (left : Seed → (Cells Claim (Heard Plain Label Com) Seed).QueryCache → ProbComp α)
    (right : Seed → (Cells Claim (Heard Plain Label Salted) Seed).QueryCache → ProbComp α)
    (same : ∀ seed committed' ideal', CellsRelated attach messages claim committed' ideal' →
      left seed committed' =ᵈ right seed ideal') :
    (((Cells Claim (Heard Plain Label Com) Seed).randomOracle (claim, before)).run committed >>=
        fun drawn => left drawn.1 drawn.2) =ᵈ
      (((Cells Claim (Heard Plain Label Salted) Seed).randomOracle
        (claim, before.map attach)).run ideal >>= fun drawn => right drawn.1 drawn.2) := by
  rw [randomOracle.run_eq, randomOracle.run_eq]
  have held : ideal.toFn (claim, before.map attach) = committed.toFn (claim, before) :=
    related before short
  rw [held]
  rcases found : committed.toFn (claim, before) with _ | seed
  · simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun seed => same seed _ _ fun other short' => ?_
    by_cases equal : other = before
    · subst equal
      simp [QueryCache.cacheQuery_self]
    · have apart : (claim, other.map attach) ≠ (claim, before.map attach) := fun same' =>
        equal (List.map_injective_iff.mpr injective (Prod.ext_iff.mp same').2)
      have apart' : (claim, other) ≠ (claim, before) := fun same' =>
        equal (Prod.ext_iff.mp same').2
      rw [QueryCache.cacheQuery_of_ne _ _ apart, QueryCache.cacheQuery_of_ne _ _ apart']
      exact related other short'
  · simp only [pure_bind]
    exact same seed committed ideal related

end Coupling

section Cached

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Claim Seed : Type}
  [DecidableEq Claim] [DecidableEq Message] [SampleableType Seed]
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (claim : Claim)

/-- **The replay of a walk on the table it leaves.** A walk of a process along heard values to
its end, with the cells of a table, keeps what the table held; and the replay of the process
along the values that the walk heard, on the table that it left or a larger one, gives the
walk's transcript and keeps the table. -/
theorem replay_of_splitAtEnd :
    ∀ (rest : List Message) (hearing : Hearing Message CoinType Coin Transcript)
      (before : List Message) (cache : (Cells Claim Message Seed).QueryCache)
      (walked : Option (Transcript × List Message × List Message) ×
        (Cells Claim Message Seed).QueryCache),
      walked ∈ support ((splitAtEnd draw (fun before =>
        (Cells Claim Message Seed).randomOracle (claim, before)) hearing before rest).run
          cache) →
      cache ≤ walked.2 ∧ ∀ found, walked.1 = some found → ∃ consumed,
        found.2.1 = before ++ consumed ∧ ∀ larger, walked.2 ≤ larger → ∃ path,
          (replay draw (fun before => (Cells Claim Message Seed).randomOracle (claim, before))
            hearing before consumed).run larger = pure (some (path, found.1), larger)
  | [], hearing, before, cache, walked, member => by
    rw [splitAtEnd.eq_1, settle_eq] at member
    split at member
    · next coin =>
      simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at member
      obtain ⟨⟨seed, drawn⟩, cellMember, member⟩ := member
      have grown := QueryImpl.withCaching_cache_le _ _ _ _ cellMember
      have cached := QueryImpl.withCaching_run_caches _ _ _ _ cellMember
      rcases block : Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | _ | _⟩ <;>
        simp only [block, StateT.run_pure, support_pure, Set.mem_singleton_iff] at member <;>
        subst member
      all_goals refine ⟨grown, ?_⟩
      all_goals rintro found found_eq
      all_goals simp only [Option.some.injEq, reduceCtorEq] at found_eq
      subst found_eq
      refine ⟨[], by simp, fun larger larger_ge => ⟨coins, ?_⟩⟩
      rw [replay.eq_1, settle_eq]
      simp only [coin, ↓reduceIte]
      rw [StateT.run_bind,
        randomOracle_run_held (larger_ge cached)]
      simp [block]
    · next notCoin =>
      cases hearing with
      | done transcript =>
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        refine ⟨le_rfl, fun found found_eq => ?_⟩
        simp only [Option.some.injEq] at found_eq
        subst found_eq
        refine ⟨[], by simp, fun larger _ => ⟨[], ?_⟩⟩
        simp [replay, settle]
      | coin type next => simp [Hearing.atCoin] at notCoin
      | _ =>
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        exact ⟨le_rfl, fun found found_eq => by simp at found_eq⟩
  | message :: rest, hearing, before, cache, walked, member => by
    rw [splitAtEnd.eq_2, settle_eq] at member
    split at member
    · next coin =>
      simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at member
      obtain ⟨⟨seed, drawn⟩, cellMember, member⟩ := member
      have grown := QueryImpl.withCaching_cache_le _ _ _ _ cellMember
      have cached := QueryImpl.withCaching_run_caches _ _ _ _ cellMember
      rcases block : Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | next | _⟩
      · simp only [block, StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        exact ⟨grown, fun found found_eq => by simp at found_eq⟩
      · simp only [block, StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        refine ⟨grown, fun found found_eq => ?_⟩
        simp only [Option.some.injEq] at found_eq
        subst found_eq
        refine ⟨[], by simp, fun larger larger_ge => ⟨coins, ?_⟩⟩
        rw [replay.eq_1, settle_eq]
        simp only [coin, ↓reduceIte]
        rw [StateT.run_bind, randomOracle_run_held (larger_ge cached)]
        simp [block]
      · simp only [block, StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        exact ⟨grown, fun found found_eq => by simp at found_eq⟩
      · simp only [block] at member
        obtain ⟨inner, found⟩ := replay_of_splitAtEnd rest (next message) (before ++ [message])
          drawn walked member
        refine ⟨grown.trans inner, fun result result_eq => ?_⟩
        obtain ⟨consumed, prefixed, replayed⟩ := found result result_eq
        refine ⟨message :: consumed, by simp [prefixed], fun larger larger_ge => ?_⟩
        obtain ⟨path, tail⟩ := replayed larger larger_ge
        refine ⟨coins ++ .heard message :: path, ?_⟩
        rw [replay.eq_2, settle_eq]
        simp only [coin, ↓reduceIte]
        rw [StateT.run_bind, randomOracle_run_held (larger_ge (inner cached)), pure_bind]
        dsimp only
        rw [block, StateT.run_bind, tail]
        simp
      · simp only [block, StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        exact ⟨grown, fun found found_eq => by simp at found_eq⟩
    · next notCoin =>
      cases hearing with
      | done transcript =>
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        refine ⟨le_rfl, fun found found_eq => ?_⟩
        simp only [Option.some.injEq] at found_eq
        subst found_eq
        refine ⟨[], by simp, fun larger _ => ⟨[], ?_⟩⟩
        simp [replay, settle]
      | hear next =>
        obtain ⟨inner, found⟩ := replay_of_splitAtEnd rest (next message) (before ++ [message])
          cache walked member
        refine ⟨inner, fun result result_eq => ?_⟩
        obtain ⟨consumed, prefixed, replayed⟩ := found result result_eq
        refine ⟨message :: consumed, by simp [prefixed], fun larger larger_ge => ?_⟩
        obtain ⟨path, tail⟩ := replayed larger larger_ge
        refine ⟨[] ++ .heard message :: path, ?_⟩
        rw [replay.eq_2]
        simp only [settle, pure_bind]
        rw [StateT.run_bind, tail]
        simp
      | coin type next => simp [Hearing.atCoin] at notCoin
      | reject =>
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        exact ⟨le_rfl, fun found found_eq => by simp at found_eq⟩

end Cached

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

/-- A block of the first of two processes in sequence keeps a bound on what the two hear. -/
theorem Hearing.heardAtMost_bind_blockFrom (count : Nat) :
    ∀ (index : Nat) (hearing : Hearing Message CoinType Coin Transcript) (seed : Seed) coins
      reached, Hearing.blockFrom draw index hearing seed = some (coins, reached) →
      (hearing.bind after).heardAtMost count → (reached.bind after).heardAtMost count
  | index, .coin type next, seed, coins, reached, drawn, bounded => by
    simp only [Hearing.blockFrom] at drawn
    split at drawn
    · simp at drawn
    · rename_i value _
      split at drawn
      · simp at drawn
      · rename_i rest later found
        simp only [Option.some.injEq, Prod.mk.injEq] at drawn
        obtain ⟨_, rfl⟩ := drawn
        exact Hearing.heardAtMost_bind_blockFrom count (index + 1) (next value) seed rest later
          found (bounded value)
  | index, .done _, seed, coins, reached, drawn, bounded => by
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at drawn
    obtain ⟨_, rfl⟩ := drawn
    exact bounded
  | index, .reject, seed, coins, reached, drawn, bounded => by
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at drawn
    obtain ⟨_, rfl⟩ := drawn
    exact bounded
  | index, .hear _, seed, coins, reached, drawn, bounded => by
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at drawn
    obtain ⟨_, rfl⟩ := drawn
    exact bounded

/-- **Heard values more than two processes in sequence can hear.** The walk of the first and
then the replay of the second on the values after it give nothing, wherever the second stands
first. -/
theorem splitAtEnd_bind_eq_none_of_heardAtMost :
    ∀ (heard : List Message) (hearing : Hearing Message CoinType Coin Transcript)
      (before : List Message) (count : Nat), (hearing.bind after).heardAtMost count →
      count < heard.length →
      (splitAtEnd draw cell hearing before heard >>= replayAfterSplit draw cell after) =
        (fun _ => none) <$>
          (splitAtEnd draw cell hearing before heard >>= replayAfterSplit draw cell after)
  | [], _, _, _, _, long => absurd long (Nat.not_lt_zero _)
  | message :: rest, hearing, before, count, bounded, long => by
    have step : ∀ drawn : Option (Path Message CoinType Coin × Hearing Message CoinType Coin
        Transcript), (∀ coins reached, drawn = some (coins, reached) →
          (reached.bind after).heardAtMost count) →
        ((match drawn with
          | some (_, .done transcript) => pure (some (transcript, before, message :: rest))
          | some (_, .hear next) =>
            splitAtEnd draw cell (next message) (before ++ [message]) rest
          | _ => pure none : m (Option (Transcript × List Message × List Message))) >>=
            replayAfterSplit draw cell after) =
          (fun _ => none) <$> ((match drawn with
            | some (_, .done transcript) => pure (some (transcript, before, message :: rest))
            | some (_, .hear next) =>
              splitAtEnd draw cell (next message) (before ++ [message]) rest
            | _ => pure none : m (Option (Transcript × List Message × List Message))) >>=
              replayAfterSplit draw cell after) := by
      rintro (_ | ⟨coins, transcript | _ | next | ⟨type, next⟩⟩) bound
      · simp [replayAfterSplit]
      · have heardAfter : (after transcript).heardAtMost count := bound coins _ rfl
        simp only [pure_bind, replayAfterSplit]
        rw [replay_eq_none_of_heardAtMost draw cell (message :: rest) _ before count heardAfter
          long]
        simp
      · simp [replayAfterSplit]
      · cases count with
        | zero => exact absurd (bound coins _ rfl) id
        | succ count =>
          have shorter : count < rest.length := by simp at long; omega
          simp only
          exact splitAtEnd_bind_eq_none_of_heardAtMost rest (next message) (before ++ [message])
            count (bound coins _ rfl message) shorter
      · simp [replayAfterSplit]
    rw [splitAtEnd.eq_2, settle_eq]
    split
    · simp only [bind_assoc, map_bind]
      refine bind_congr fun seed => ?_
      rw [← map_bind]
      exact step _ fun coins reached drawn =>
        Hearing.heardAtMost_bind_blockFrom draw after count 0 hearing seed coins reached drawn
          bounded
    · exact step _ fun coins reached drawn => by
        simp only [Option.some.injEq, Prod.mk.injEq] at drawn
        obtain ⟨_, rfl⟩ := drawn
        exact bounded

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

section Coupled

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {View Claim Seed : Type}
  {Com Salted : Label → Type}
  [DecidableEq Plain] [DecidableEq Label] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Salted label)] [DecidableEq Claim] [SampleableType Seed]
  (attach : Heard Plain Label Com → Heard Plain Label Salted)
  (messages : Nat) (claim : Claim)
  (attachHandle : ((label : Label) × Com label) → ((label : Label) × Salted label))
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type))

/-- The block at which a positioned process stands, and the process positioned at the handles
through `attachHandle`, drawn from two related tables: one block of coins at one seed, with the
nodes after it again of one process at names. -/
theorem settle_positioned_coupled (injective : Function.Injective attach)
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
    (table : Handles Label Com)
    {committed : (Cells Claim (Heard Plain Label Com) Seed).QueryCache}
    {ideal : (Cells Claim (Heard Plain Label Salted) Seed).QueryCache}
    (related : CellsRelated attach messages claim committed ideal)
    {before : List (Heard Plain Label Com)} (short : before.length ≤ messages) {α β γ : Type}
    (left : Option (Path (Heard Plain Label Com) CoinType Coin ×
      Hearing (Heard Plain Label Com) CoinType Coin (View × Handles Label Com)) →
      StateT (Cells Claim (Heard Plain Label Com) Seed).QueryCache ProbComp α)
    (right : Option (Path (Heard Plain Label Salted) CoinType Coin ×
      Hearing (Heard Plain Label Salted) CoinType Coin (View × Handles Label Salted)) →
      StateT (Cells Claim (Heard Plain Label Salted) Seed).QueryCache ProbComp β)
    (leftMap : α → γ) (rightMap : β → γ)
    (same : ∀ (drawn : Option (Path (Heard Plain Label (Name Label)) CoinType Coin ×
        Hearing (Heard Plain Label (Name Label)) CoinType Coin View)) committed' ideal',
      CellsRelated attach messages claim committed' ideal' →
      (leftMap <$> (left (drawn.map fun block =>
          (Path.coins block.1, block.2.positioned table))).run' committed') =ᵈ
        (rightMap <$> (right (drawn.map fun block =>
          (Path.coins block.1, block.2.positioned (table.map attachHandle)))).run' ideal')) :
    (leftMap <$> (settle draw
        (fun before => (Cells Claim (Heard Plain Label Com) Seed).randomOracle (claim, before))
        (hearing.positioned table) before >>= left).run' committed) =ᵈ
      (rightMap <$> (settle draw
        (fun before => (Cells Claim (Heard Plain Label Salted) Seed).randomOracle (claim, before))
        (hearing.positioned (table.map attachHandle)) (before.map attach) >>= right).run'
          ideal) := by
  cases hearing with
  | coin type next =>
    simp only [Hearing.positioned, settle, StateT.run'_eq, StateT.run_bind, map_bind,
      bind_map_left]
    refine cells_coupled attach messages claim injective related short
      (fun seed c => leftMap <$> (fun x => x.1) <$> (left (Hearing.blockFrom draw 0
        (Hearing.coin type fun value => (next value).positioned table) seed)).run c)
      (fun seed i => rightMap <$> (fun x => x.1) <$> (right (Hearing.blockFrom draw 0
        (Hearing.coin type fun value => (next value).positioned (table.map attachHandle))
          seed)).run i) fun seed c i rel => ?_
    have blockLeft := Hearing.blockFrom_positioned draw table 0 (Hearing.coin type next) seed
    have blockRight := Hearing.blockFrom_positioned draw (table.map attachHandle) 0
      (Hearing.coin type next) seed
    simp only [Hearing.positioned] at blockLeft blockRight
    rw [blockLeft, blockRight]
    simpa only [StateT.run'_eq, Function.comp_def] using same _ c i rel
  | done view =>
    exact same (some ([], .done view)) committed ideal related
  | reject => exact same (some ([], .reject)) committed ideal related
  | hear next => exact same (some ([], .hear next)) committed ideal related

/-- **The walks of a positioned process from two related tables.** The walk of a positioned
process along heard values among the first `messages` and the walk of the process positioned
at the handles through `attachHandle`, along the values through `attach`, give in distribution
one transcript, values up to the end and values after it, through the two maps. -/
theorem splitAtEnd_coupled (injective : Function.Injective attach)
    (named : ∀ name message, (attach message).named name = message.named name)
    (handlesAttach : ∀ message,
      Heard.handles [attach message] = (Heard.handles [message]).map attachHandle) :
    ∀ (heard : List (Heard Plain Label Com))
      (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
      (table : Handles Label Com) (before : List (Heard Plain Label Com))
      (committed : (Cells Claim (Heard Plain Label Com) Seed).QueryCache)
      (ideal : (Cells Claim (Heard Plain Label Salted) Seed).QueryCache),
      before.length + heard.length ≤ messages →
      CellsRelated attach messages claim committed ideal →
      (Option.map (fun found : (View × Handles Label Com) × List (Heard Plain Label Com) ×
          List (Heard Plain Label Com) =>
          ((found.1.1, found.1.2.map attachHandle), found.2.1.map attach, found.2.2.map attach)) <$>
        (splitAtEnd draw
          (fun before => (Cells Claim (Heard Plain Label Com) Seed).randomOracle (claim, before))
          (hearing.positioned table) before heard).run' committed) =ᵈ
      (splitAtEnd draw
          (fun before => (Cells Claim (Heard Plain Label Salted) Seed).randomOracle (claim, before))
          (hearing.positioned (table.map attachHandle)) (before.map attach)
          (heard.map attach)).run' ideal
  | [], hearing, table, before, committed, ideal, short, related => by
    have shortBefore : before.length ≤ messages := by simpa using short
    rw [splitAtEnd.eq_1, List.map_nil, splitAtEnd.eq_1, ← id_map (StateT.run' _ ideal)]
    refine settle_positioned_coupled attach messages claim attachHandle draw injective hearing
      table related shortBefore _ _ _ _ fun drawn c i rel => ?_
    rcases drawn with _ | ⟨coins, after⟩
    · simp only [Option.map_none, StateT.run'_eq, StateT.run_pure, map_pure]
      exact evalDistEq_pure rfl
    · cases after <;>
        simp only [Option.map_some, Hearing.positioned, StateT.run'_eq, StateT.run_pure,
          map_pure] <;>
        exact evalDistEq_pure rfl
  | message :: rest, hearing, table, before, committed, ideal, short, related => by
    have shortBefore : before.length ≤ messages := by simp at short; omega
    rw [splitAtEnd.eq_2, List.map_cons, splitAtEnd.eq_2, ← id_map (StateT.run' _ ideal)]
    refine settle_positioned_coupled attach messages claim attachHandle draw injective hearing
      table related shortBefore _ _ _ _ fun drawn c i rel => ?_
    rcases drawn with _ | ⟨coins, after⟩
    · simp only [Option.map_none, StateT.run'_eq, StateT.run_pure, map_pure]
      exact evalDistEq_pure rfl
    · cases after with
      | hear next =>
        simp only [Option.map_some, Hearing.positioned, id_map]
        rw [named, List.length_map, handlesAttach, ← List.map_append,
          show before.map attach ++ [attach message] = (before ++ [message]).map attach by simp]
        exact splitAtEnd_coupled injective named handlesAttach rest
          (next (Heard.named table.length message)) (table ++ Heard.handles [message])
          (before ++ [message]) c i (by simp at short ⊢; omega) rel
      | _ =>
        simp only [Option.map_some, Hearing.positioned, StateT.run'_eq, StateT.run_pure,
          map_pure]
        exact evalDistEq_pure rfl

end Coupled

end

end Demonstrandum
