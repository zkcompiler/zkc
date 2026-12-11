module

public import Demonstrandum.Security.Spec.Oracle
public import Demonstrandum.Security.Spec.StateRestoration

/-!
# Replays of a compiled interaction

The referee of a game of state restoration replays the values that a player gives. The
replay commutes with a map of computations that keeps `pure` and `bind`, so the replay of a
game whose world has another state beside the table is the replay over the table alone.

A compiled interaction hears the values of the interaction at names and then the opening. Its
replay on heard values and the replay of the ideal interaction on the values without the
last, each value through a map that keeps the names and the handles, draw the same blocks at
the same seeds where the two tables hold one seed at corresponding keys: in distribution
they give one path, and the compiled one hears the opening after it. Heard values that a
process cannot hear, more than its bound, give nothing; and what a positioned process gives
hears the values replayed and keeps their handles.

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

section Morphism

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed : Type}
  {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (change : {α : Type} → m α → n α)
  (change_pure : ∀ {α : Type} (value : α), change (pure value) = pure value)
  (change_bind : ∀ {α β : Type} (first : m α) (rest : α → m β),
    change (first >>= rest) = change first >>= fun value => change (rest value))
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)

include change_pure change_bind in
/-- A map of computations that keeps `pure` and `bind` keeps a map of results. -/
theorem map_of_monad_map {α β : Type} (function : α → β) (computation : m α) :
    change (function <$> computation) = function <$> change computation := by
  rw [map_eq_bind_pure_comp, change_bind, map_eq_bind_pure_comp]
  exact bind_congr fun value => change_pure _

include change_pure change_bind in
/-- Settling a block with the cells of a map of computations is the map of settling it. -/
theorem settle_of_monad_map (hearing : Hearing Message CoinType Coin Transcript)
    (before : List Message) :
    settle draw (fun before => change (cell before)) hearing before =
      change (settle draw cell hearing before) := by
  cases hearing with
  | coin type next =>
    exact (map_of_monad_map change change_pure change_bind _ _).symm
  | done _ | reject | hear _ => exact (change_pure _).symm

include change_pure change_bind in
/-- Replaying with the cells of a map of computations is the map of replaying. -/
theorem replay_of_monad_map :
    ∀ (hearing : Hearing Message CoinType Coin Transcript) (before rest : List Message),
      replay draw (fun before => change (cell before)) hearing before rest =
        change (replay draw cell hearing before rest)
  | hearing, before, [] => by
    simp only [replay, settle_of_monad_map change change_pure change_bind, change_bind]
    refine bind_congr fun found => ?_
    split <;> exact (change_pure _).symm
  | hearing, before, message :: rest => by
    simp only [replay, settle_of_monad_map change change_pure change_bind, change_bind]
    refine bind_congr fun found => ?_
    split
    · rw [replay_of_monad_map _ (before ++ [message]) rest, change_bind]
      exact bind_congr fun tail => (change_pure _).symm
    · exact (change_pure _).symm

end Morphism

section Blocks

variable {Message Other CoinType : Type} {Coin : CoinType → Type} {Transcript Later Seed : Type}
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type))

/-- The coins of a path, at any type of heard values: a block draws no heard value. -/
def Path.coins : Path Message CoinType Coin → Path Other CoinType Coin
  | [] => []
  | .heard _ :: rest => Path.coins rest
  | .coin type value :: rest => .coin type value :: Path.coins rest

/-- The coins of a path hear nothing. -/
theorem Path.messages_coins : ∀ path : Path Message CoinType Coin,
    Path.messages (Path.coins path : Path Other CoinType Coin) = []
  | [] => rfl
  | .heard _ :: rest => Path.messages_coins rest
  | .coin _ _ :: rest => Path.messages_coins rest

/-- The coins of a path through a map of heard values are its coins. -/
theorem Path.map_coins {Third : Type} (change : Other → Third) :
    ∀ path : Path Message CoinType Coin,
      (Path.coins path : Path Other CoinType Coin).map (Step.map change) = Path.coins path
  | [] => rfl
  | .heard _ :: rest => Path.map_coins change rest
  | .coin _ _ :: rest => by
    simp only [Path.coins, List.map_cons, Step.map]
    rw [Path.map_coins change rest]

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

/-- The step of the compiled hearing process after the old one ends: the opening is heard, as a
plain value. -/
def hearsOpening {Com : Label → Type} {Transcript : Type} (transcript : Transcript) :
    Hearing (Heard Plain Label Com) CoinType Coin (Transcript × Plain) :=
  .hear fun
    | .plain last => .done (transcript, last)
    | .oracle _ _ => .reject

/-- A positioned hearing process followed by the opening has not ended. -/
theorem positioned_bind_hearsOpening_ne_done
    (table : Handles Label Handle)
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
    (transcript : (View × Handles Label Handle) × Plain) :
    (hearing.positioned table).bind hearsOpening ≠ .done transcript := by
  cases hearing <;> simp [Hearing.positioned, Hearing.bind, hearsOpening]


end Positioned

section Steps

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed : Type}
  {m : Type → Type} [Monad m] [LawfulMonad m]
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)

/-- A process that has ended, replayed on no more values, gives its transcript. -/
theorem replay_done_nil (transcript : Transcript) (before : List Message) :
    replay draw cell (.done transcript : Hearing Message CoinType Coin Transcript) before [] =
      pure (some ([], transcript)) := by
  simp [replay, settle]

/-- A process that has ended, replayed on more values, gives nothing. -/
theorem replay_done_cons (transcript : Transcript) (before : List Message) (message : Message)
    (rest : List Message) :
    replay draw cell (.done transcript : Hearing Message CoinType Coin Transcript) before
      (message :: rest) = pure none := by
  simp [replay, settle]

/-- A process that rejects gives nothing. -/
theorem replay_reject (before rest : List Message) :
    replay draw cell (.reject : Hearing Message CoinType Coin Transcript) before rest =
      pure none := by
  cases rest <;> simp [replay, settle]

/-- A block keeps a bound on what a process hears. -/
theorem Hearing.heardAtMost_blockFrom (count : Nat) :
    ∀ (index : Nat) (hearing : Hearing Message CoinType Coin Transcript) (seed : Seed) coins after,
      Hearing.blockFrom draw index hearing seed = some (coins, after) →
      hearing.heardAtMost count → after.heardAtMost count
  | index, .coin type next, seed, coins, after, drawn, bounded => by
    simp only [Hearing.blockFrom] at drawn
    split at drawn
    · simp at drawn
    · rename_i value _
      split at drawn
      · simp at drawn
      · rename_i rest later found
        simp only [Option.some.injEq, Prod.mk.injEq] at drawn
        obtain ⟨_, rfl⟩ := drawn
        exact Hearing.heardAtMost_blockFrom count (index + 1) (next value) seed rest later found
          (bounded value)
  | index, .done _, seed, coins, after, drawn, bounded => by
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at drawn
    obtain ⟨_, rfl⟩ := drawn
    exact bounded
  | index, .reject, seed, coins, after, drawn, bounded => by
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at drawn
    obtain ⟨_, rfl⟩ := drawn
    exact bounded
  | index, .hear _, seed, coins, after, drawn, bounded => by
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at drawn
    obtain ⟨_, rfl⟩ := drawn
    exact bounded

/-- Settling a process is drawing a seed and its block, where the process stands at a coin. -/
theorem settle_eq (hearing : Hearing Message CoinType Coin Transcript) (before : List Message)
    {α : Type} (continuation : Option (Path Message CoinType Coin ×
      Hearing Message CoinType Coin Transcript) → m α) :
    settle draw cell hearing before >>= continuation =
      if hearing.atCoin then cell before >>= fun seed =>
        continuation (Hearing.blockFrom draw 0 hearing seed)
      else continuation (some ([], hearing)) := by
  cases hearing <;> simp [settle, Hearing.atCoin]

/-- Heard values more than a process can hear are no full path of it: the replay gives
nothing. -/
theorem replay_eq_none_of_heardAtMost :
    ∀ (heard : List Message) (hearing : Hearing Message CoinType Coin Transcript)
      (before : List Message) (count : Nat), hearing.heardAtMost count → count < heard.length →
      replay draw cell hearing before heard =
        (fun _ => none) <$> replay draw cell hearing before heard
  | [], _, _, _, _, long => absurd long (Nat.not_lt_zero _)
  | message :: rest, hearing, before, count, bounded, long => by
    have step : ∀ drawn : Option (Path Message CoinType Coin × Hearing Message CoinType Coin
        Transcript), (∀ coins after, drawn = some (coins, after) → after.heardAtMost count) →
        (match drawn with
          | some (coins, .hear next) => do
            let tail ← replay draw cell (next message) (before ++ [message]) rest
            pure (tail.map fun (path, transcript) => (coins ++ .heard message :: path, transcript))
          | _ => pure none : m (Option (Path Message CoinType Coin × Transcript))) =
        (fun _ => none) <$> (match drawn with
          | some (coins, .hear next) => do
            let tail ← replay draw cell (next message) (before ++ [message]) rest
            pure (tail.map fun (path, transcript) => (coins ++ .heard message :: path, transcript))
          | _ => pure none : m (Option (Path Message CoinType Coin × Transcript))) := by
      rintro (_ | ⟨coins, _ | _ | next | ⟨type, next⟩⟩) bound
      · simp
      · simp
      · simp
      · cases count with
        | zero => exact absurd (bound coins _ rfl) id
        | succ count =>
          have shorter : count < rest.length := by simp at long; omega
          simp only
          rw [replay_eq_none_of_heardAtMost rest (next message) (before ++ [message]) count
            (bound coins _ rfl message) shorter]
          simp
      · simp
    rw [replay.eq_2, settle_eq]
    split
    · simp only [map_bind]
      refine bind_congr fun seed => step _ fun coins after drawn =>
        Hearing.heardAtMost_blockFrom draw count 0 hearing seed coins after drawn bounded
    · exact step _ fun coins after drawn => by
        simp only [Option.some.injEq, Prod.mk.injEq] at drawn
        obtain ⟨_, rfl⟩ := drawn
        exact bounded

end Steps

/-- Two pure computations of one value are one in distribution. -/
theorem evalDistEq_pure {α : Type} {first second : α} (same : first = second) :
    (pure first : ProbComp α) =ᵈ (pure second : ProbComp α) :=
  same ▸ EvalDistEq.rfl

/-- Two equal computations are one in distribution. -/
theorem evalDistEq_of_eq {α : Type} {first second : ProbComp α} (same : first = second) :
    first =ᵈ second :=
  same ▸ EvalDistEq.rfl

/-- The values heard along two paths, one after the other. -/
theorem Path.messages_append {Message CoinType : Type} {Coin : CoinType → Type} :
    ∀ first second : Path Message CoinType Coin,
      Path.messages (first ++ second) = Path.messages first ++ Path.messages second
  | [], _ => rfl
  | .heard message :: rest, second => by
    simp only [List.cons_append, Path.messages, Path.messages_append rest second]
  | .coin _ _ :: rest, second => by
    simp only [List.cons_append, Path.messages, Path.messages_append rest second]

section Replayed

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {View Seed : Type}
  {Handle : Label → Type} (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
  [DecidableEq Plain] [DecidableEq Label] [∀ label, DecidableEq (Handle label)]
  {m : Type → Type} [Monad m] [LawfulMonad m] (cell : List (Heard Plain Label Handle) → m Seed)

/-- What a replay of a positioned process gives hears the values replayed, and its handles
are the ones before and the ones heard. -/
theorem replay_positioned_filter :
    ∀ (heard : List (Heard Plain Label Handle))
      (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
      (table : Handles Label Handle) (before : List (Heard Plain Label Handle)),
      replay draw cell (hearing.positioned table) before heard =
        Option.filter (fun found => decide (Path.messages found.1 = heard ∧
          found.2.2 = table ++ Heard.handles heard)) <$>
          replay draw cell (hearing.positioned table) before heard
  | [], hearing, table, before => by
    rw [replay.eq_1, settle_eq]
    split
    · simp only [map_bind]
      refine bind_congr fun seed => ?_
      rw [Hearing.blockFrom_positioned]
      rcases Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | _ | _⟩
      · simp
      · simp [Hearing.positioned, Path.messages_coins, Heard.handles, Option.filter]
      all_goals simp [Hearing.positioned]
    · cases hearing with
      | done view => simp [Hearing.positioned, Path.messages, Heard.handles, Option.filter]
      | coin type next => simp [Hearing.positioned, Hearing.atCoin] at *
      | _ => simp [Hearing.positioned]
  | message :: rest, hearing, table, before => by
    have tailStep : ∀ (coins : Path (Heard Plain Label Handle) CoinType Coin)
        (next : Heard Plain Label (Name Label) → Hearing (Heard Plain Label (Name Label)) CoinType
          Coin View), Path.messages coins = [] →
        (do
          let tail ← replay draw cell ((next (Heard.named table.length message)).positioned
            (table ++ Heard.handles [message])) (before ++ [message]) rest
          pure (Option.map (fun x => (coins ++ Step.heard message :: x.1, x.2)) tail) :
            m (Option (Path (Heard Plain Label Handle) CoinType Coin ×
              (View × Handles Label Handle)))) =
        Option.filter (fun found => decide (Path.messages found.1 = message :: rest ∧
          found.2.2 = table ++ Heard.handles (message :: rest))) <$> (do
          let tail ← replay draw cell ((next (Heard.named table.length message)).positioned
            (table ++ Heard.handles [message])) (before ++ [message]) rest
          pure (Option.map (fun x => (coins ++ Step.heard message :: x.1, x.2)) tail)) := by
      intro coins next noHeard
      rw [replay_positioned_filter rest]
      simp only [map_bind, bind_map_left, map_pure]
      refine bind_congr fun found => ?_
      rcases found with _ | ⟨path, view, handles⟩
      · simp
      · by_cases holds : Path.messages path = rest ∧
            handles = table ++ (Heard.handles [message] ++ Heard.handles rest)
        · obtain ⟨rfl, rfl⟩ := holds
          have joined : Heard.handles (message :: Path.messages path) =
              Heard.handles [message] ++ Heard.handles (Path.messages path) := by
            cases message <;> rfl
          simp [Option.filter, Path.messages_append, noHeard, Path.messages, joined]
        · simp [Option.filter, holds]
    rw [replay.eq_2, settle_eq]
    split
    · simp only [map_bind]
      refine bind_congr fun seed => ?_
      rw [Hearing.blockFrom_positioned]
      rcases Hearing.blockFrom draw 0 hearing seed with _ | ⟨coins, _ | _ | next | _⟩
      · simp
      · simp [Hearing.positioned]
      · simp [Hearing.positioned]
      · exact tailStep (Path.coins coins) next (Path.messages_coins coins)
      · simp [Hearing.positioned]
    · cases hearing with
      | hear next => exact tailStep [] next rfl
      | coin type next => simp [Hearing.positioned, Hearing.atCoin] at *
      | _ => simp [Hearing.positioned]

end Replayed

section Coupling

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {View Claim Seed : Type}
  {Com Salted : Label → Type}
  [DecidableEq Plain] [DecidableEq Label] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Salted label)] [DecidableEq Claim] [SampleableType Seed]
  (attach : Heard Plain Label Com → Heard Plain Label Salted)
  (messages : Nat) (claim : Claim)

/-- Two tables of cells that hold one seed at a key of heard values among the first
`messages` and at the key of those values through `attach`. -/
def CellsRelated (committed : (Cells Claim (Heard Plain Label Com) Seed).QueryCache)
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

variable (attachHandle : ((label : Label) × Com label) → ((label : Label) × Salted label))
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type))

/-- The block at which a compiled node and the ideal node of one hearing process at names
stand, drawn from two related tables: one block of coins at one seed, with the nodes after it
again of one process at names. -/
theorem settle_coupled (injective : Function.Injective attach)
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
    (table : Handles Label Com)
    {committed : (Cells Claim (Heard Plain Label Com) Seed).QueryCache}
    {ideal : (Cells Claim (Heard Plain Label Salted) Seed).QueryCache}
    (related : CellsRelated attach messages claim committed ideal)
    {before : List (Heard Plain Label Com)} (short : before.length ≤ messages) {α β γ : Type}
    (left : Option (Path (Heard Plain Label Com) CoinType Coin ×
      Hearing (Heard Plain Label Com) CoinType Coin ((View × Handles Label Com) × Plain)) →
      StateT (Cells Claim (Heard Plain Label Com) Seed).QueryCache ProbComp α)
    (right : Option (Path (Heard Plain Label Salted) CoinType Coin ×
      Hearing (Heard Plain Label Salted) CoinType Coin (View × Handles Label Salted)) →
      StateT (Cells Claim (Heard Plain Label Salted) Seed).QueryCache ProbComp β)
    (leftMap : α → γ) (rightMap : β → γ)
    (same : ∀ (drawn : Option (Path (Heard Plain Label (Name Label)) CoinType Coin ×
        Hearing (Heard Plain Label (Name Label)) CoinType Coin View)) committed' ideal',
      CellsRelated attach messages claim committed' ideal' →
      (leftMap <$> (left (drawn.map fun block =>
          (Path.coins block.1, (block.2.positioned table).bind hearsOpening))).run' committed') =ᵈ
        (rightMap <$> (right (drawn.map fun block =>
          (Path.coins block.1, block.2.positioned (table.map attachHandle)))).run' ideal')) :
    (leftMap <$> (settle draw
        (fun before => (Cells Claim (Heard Plain Label Com) Seed).randomOracle (claim, before))
        ((hearing.positioned table).bind hearsOpening) before >>= left).run' committed) =ᵈ
      (rightMap <$> (settle draw
        (fun before => (Cells Claim (Heard Plain Label Salted) Seed).randomOracle (claim, before))
        (hearing.positioned (table.map attachHandle)) (before.map attach) >>= right).run'
          ideal) := by
  cases hearing with
  | coin type next =>
    simp only [Hearing.positioned, Hearing.bind, settle, StateT.run'_eq, StateT.run_bind,
      map_bind, bind_map_left]
    refine cells_coupled attach messages claim injective related short
      (fun seed c => leftMap <$> (fun x => x.1) <$> (left (Hearing.blockFrom draw 0
        (Hearing.coin type fun value => ((next value).positioned table).bind hearsOpening)
          seed)).run c)
      (fun seed i => rightMap <$> (fun x => x.1) <$> (right (Hearing.blockFrom draw 0
        (Hearing.coin type fun value => (next value).positioned (table.map attachHandle)) seed)).run
          i) fun seed c i rel => ?_
    have blockLeft := Hearing.blockFrom_bind draw (fun transcript : View × Handles Label Com =>
      hearsOpening (Plain := Plain) (Com := Com) (CoinType := CoinType) (Coin := Coin) transcript)
      (fun _ => rfl) 0 ((Hearing.coin type next).positioned table) seed
    rw [Hearing.blockFrom_positioned] at blockLeft
    have blockRight := Hearing.blockFrom_positioned draw (table.map attachHandle) 0
      (Hearing.coin type next) seed
    simp only [Hearing.positioned, Hearing.bind] at blockLeft blockRight
    rw [blockLeft, blockRight, Option.map_map]
    simpa only [StateT.run'_eq, Function.comp_def] using same _ c i rel
  | done view =>
    exact same (some ([], .done view)) committed ideal related
  | reject => exact same (some ([], .reject)) committed ideal related
  | hear next => exact same (some ([], .hear next)) committed ideal related

omit [DecidableEq Plain] [DecidableEq Label] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Salted label)] [DecidableEq Claim] [SampleableType Seed] in
/-- A compiled node replayed on no more heard values gives nothing, whatever it draws: the
opening is still to be heard. -/
theorem replay_nil_compiled {σ : Type}
    (cell : List (Heard Plain Label Com) → StateT σ ProbComp Seed)
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
    (table : Handles Label Com) (before : List (Heard Plain Label Com)) (state : σ) :
    (replay draw cell ((hearing.positioned table).bind hearsOpening) before []).run' state =ᵈ
      (pure none : ProbComp (Option (Path (Heard Plain Label Com) CoinType Coin ×
        ((View × Handles Label Com) × Plain)))) := by
  cases hearing with
  | coin type next =>
    simp only [replay, Hearing.positioned, Hearing.bind, settle, bind_map_left]
    have constant : ∀ continuation : Seed → StateT σ ProbComp (Option (Path (Heard Plain Label Com)
        CoinType Coin × ((View × Handles Label Com) × Plain))),
        continuation = (fun _ => pure none) →
        (cell before >>= continuation).run' state =ᵈ
          (pure none : ProbComp (Option (Path (Heard Plain Label Com) CoinType Coin ×
            ((View × Handles Label Com) × Plain)))) := by
      rintro continuation rfl
      simp only [StateT.run'_eq, StateT.run_bind, map_bind, StateT.run_pure, map_pure]
      exact EvalDistEq.bind_const _ _
    apply constant
    funext seed
    have block := Hearing.blockFrom_bind draw (fun transcript : View × Handles Label Com =>
      hearsOpening (Plain := Plain) (Com := Com) (CoinType := CoinType) (Coin := Coin)
        transcript) (fun _ => rfl) 0 ((Hearing.coin type next).positioned table) seed
    rw [Hearing.blockFrom_positioned] at block
    simp only [Hearing.positioned, Hearing.bind] at block
    rw [block]
    rcases Hearing.blockFrom draw 0 (Hearing.coin type next) seed with _ | ⟨coins, after⟩
    · rfl
    · have notDone := positioned_bind_hearsOpening_ne_done (CoinType := CoinType) (Coin := Coin)
        table after
      simp only [Option.map_some]
      split
      · rename_i transcript found
        simp only [Option.some.injEq, Prod.mk.injEq] at found
        exact absurd found.2 (notDone transcript)
      · rfl
  | done view =>
    simp only [replay, Hearing.positioned, Hearing.bind, settle, pure_bind, hearsOpening]
    rfl
  | reject => rfl
  | hear next => rfl

omit [DecidableEq Plain] [DecidableEq Label] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Salted label)] [DecidableEq Claim] [SampleableType Seed] in
/-- What a replay of the compiled interaction gives, at the other handles: the path, the
view, the handles heard and the opening. -/
def committedSummary
    (found : Path (Heard Plain Label Com) CoinType Coin × ((View × Handles Label Com) × Plain)) :
    Path (Heard Plain Label Salted) CoinType Coin × View × Handles Label Salted × Plain :=
  (found.1.map (Step.map attach), found.2.1.1, found.2.1.2.map attachHandle, found.2.2)

omit [DecidableEq Label] [∀ label, DecidableEq (Com label)] [DecidableEq Plain] in
/-- The opening that heard values end with: their last value, where it is plain. -/
def openingOf (heard : List (Heard Plain Label Com)) : Option Plain :=
  match heard.getLast? with
  | some (.plain value) => some value
  | _ => none

omit [DecidableEq Plain] [DecidableEq Label] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Salted label)] [DecidableEq Claim] [SampleableType Seed] in
/-- What a replay of the ideal interaction gives, with the opening that heard values end with
heard after the path: nothing where they end with no plain value. -/
def withOpening (heard : List (Heard Plain Label Com))
    (found :
      Option (Path (Heard Plain Label Salted) CoinType Coin × (View × Handles Label Salted))) :
    Option (Path (Heard Plain Label Salted) CoinType Coin × View × Handles Label Salted × Plain) :=
  (openingOf heard).bind fun value =>
    found.map fun found => (found.1 ++ [.heard (.plain value)], found.2.1, found.2.2, value)

/-- The replay of heard values on the compiled interaction and the replay of the values
without the last, through `attach`, on the ideal one, from related tables, give one path in
distribution: the compiled one ends with the opening heard. -/
theorem replay_coupled (injective : Function.Injective attach)
    (named : ∀ name message, (attach message).named name = message.named name)
    (handlesAttach : ∀ message,
      Heard.handles [attach message] = (Heard.handles [message]).map attachHandle)
    (plainAttach : ∀ value, attach (.plain value) = .plain value) :
    ∀ (heard : List (Heard Plain Label Com))
      (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
      (table : Handles Label Com) (before : List (Heard Plain Label Com))
      (committed : (Cells Claim (Heard Plain Label Com) Seed).QueryCache)
      (ideal : (Cells Claim (Heard Plain Label Salted) Seed).QueryCache),
      before.length + heard.length ≤ messages →
      CellsRelated attach messages claim committed ideal →
      (Option.map (committedSummary attach attachHandle) <$>
        (replay draw
          (fun before => (Cells Claim (Heard Plain Label Com) Seed).randomOracle (claim, before))
          ((hearing.positioned table).bind hearsOpening) before heard).run' committed) =ᵈ
      (withOpening heard <$>
        (replay draw
          (fun before => (Cells Claim (Heard Plain Label Salted) Seed).randomOracle (claim, before))
          (hearing.positioned (table.map attachHandle)) (before.map attach)
          (heard.dropLast.map attach)).run' ideal)
  | [], hearing, table, before, committed, ideal, _, _ => by
    refine ((replay_nil_compiled draw _ hearing table before committed).map _).trans ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.map_const _ none).symm
    simp
  | message :: rest, hearing, table, before, committed, ideal, short, related => by
    have shortBefore : before.length ≤ messages := by simp at short; omega
    rcases rest with _ | ⟨following, rest⟩
    · rw [replay.eq_2, List.dropLast_singleton, List.map_nil, replay.eq_1]
      refine settle_coupled attach messages claim attachHandle draw injective hearing table related
        shortBefore _ _ _ _ ?_
      intro drawn c i rel
      rcases drawn with _ | ⟨coins, after⟩
      · simp only [Option.map_none, StateT.run'_eq, StateT.run_pure, map_pure]
        simp [withOpening]
      · cases after with
        | done view =>
          cases message with
          | plain value =>
            simp only [Option.map_some, Hearing.positioned, Hearing.bind, hearsOpening,
              replay_done_nil, StateT.run'_eq, StateT.run_pure, pure_bind, map_pure]
            refine evalDistEq_pure ?_
            simp [committedSummary, withOpening, openingOf, Path.map_coins, plainAttach, Step.map]
          | oracle label handle =>
            simp only [Option.map_some, Hearing.positioned, Hearing.bind, hearsOpening,
              replay_reject, StateT.run'_eq, StateT.run_pure, pure_bind, map_pure]
            refine evalDistEq_pure ?_
            simp [withOpening, openingOf]
        | reject =>
          simp only [Option.map_some, Hearing.positioned, Hearing.bind, StateT.run'_eq,
            StateT.run_pure, map_pure]
          refine evalDistEq_pure ?_
          simp [withOpening]
        | hear next =>
          simp only [Option.map_some, Hearing.positioned, Hearing.bind, StateT.run'_eq,
            StateT.run_pure, map_pure, StateT.run_bind, map_bind]
          have nothing := (replay_nil_compiled draw
            (fun before => (Cells Claim (Heard Plain Label Com) Seed).randomOracle (claim, before))
            (next (Heard.named table.length message)) (table ++ Heard.handles [message])
            (before ++ [message]) c).map fun tail =>
              Option.map (committedSummary attach attachHandle)
                (Option.map (fun x => (Path.coins coins ++ Step.heard message :: x.1, x.2)) tail)
          rw [StateT.run'_eq, Functor.map_map, map_pure] at nothing
          refine EvalDistEq.trans ?_ (nothing.trans (evalDistEq_pure (by simp [withOpening])))
          rw [map_eq_bind_pure_comp]
          exact EvalDistEq.rfl
        | coin type next =>
          simp only [Option.map_some, Hearing.positioned, Hearing.bind, StateT.run'_eq,
            StateT.run_pure, map_pure]
          refine evalDistEq_pure ?_
          simp [withOpening]
    · rw [replay.eq_2, List.dropLast_cons_cons, List.map_cons, replay.eq_2]
      refine settle_coupled attach messages claim attachHandle draw injective hearing table related
        shortBefore _ _ _ _ ?_
      intro drawn c i rel
      rcases drawn with _ | ⟨coins, after⟩
      · simp only [Option.map_none, StateT.run'_eq, StateT.run_pure, map_pure]
        simp [withOpening]
      · cases after with
        | done view =>
          cases message with
          | plain value =>
            simp only [Option.map_some, Hearing.positioned, Hearing.bind, hearsOpening,
              replay_done_cons, StateT.run'_eq, StateT.run_pure, pure_bind, map_pure]
            refine evalDistEq_pure ?_
            simp [withOpening]
          | oracle label handle =>
            simp only [Option.map_some, Hearing.positioned, Hearing.bind, hearsOpening,
              replay_reject, StateT.run'_eq, StateT.run_pure, pure_bind, map_pure]
            refine evalDistEq_pure ?_
            simp [withOpening]
        | reject =>
          simp only [Option.map_some, Hearing.positioned, Hearing.bind, StateT.run'_eq,
            StateT.run_pure, map_pure]
          refine evalDistEq_pure ?_
          simp [withOpening]
        | hear next =>
          simp only [Option.map_some, Hearing.positioned, Hearing.bind, StateT.run'_eq,
            StateT.run_pure, map_pure, StateT.run_bind, map_bind]
          rw [named, List.length_map, handlesAttach, ← List.map_append,
            show before.map attach ++ [attach message] = (before ++ [message]).map attach by simp]
          have step := (replay_coupled injective named handlesAttach plainAttach (following :: rest)
            (next (Heard.named table.length message)) (table ++ Heard.handles [message])
            (before ++ [message]) c i (by simp at short ⊢; omega) rel).map
              (Option.map fun found : Path (Heard Plain Label Salted) CoinType Coin × View ×
                Handles Label Salted × Plain =>
                (Path.coins coins ++ Step.heard (attach message) :: found.1, found.2))
          simp only [StateT.run'_eq, Functor.map_map] at step
          rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp] at step
          refine EvalDistEq.trans ?_ (step.trans ?_)
          · refine evalDistEq_of_eq (bind_congr fun found => ?_)
            rcases found with ⟨_ | found, _⟩
            · rfl
            · simp [committedSummary, Path.map_coins, Step.map]
          · refine evalDistEq_of_eq (bind_congr fun found => ?_)
            rcases found with ⟨_ | found, _⟩
            · simp [withOpening]
            · simp [withOpening, openingOf]
        | coin type next =>
          simp only [Option.map_some, Hearing.positioned, Hearing.bind, StateT.run'_eq,
            StateT.run_pure, map_pure]
          refine evalDistEq_pure ?_
          simp [withOpening]

end Coupling

end

end Demonstrandum
