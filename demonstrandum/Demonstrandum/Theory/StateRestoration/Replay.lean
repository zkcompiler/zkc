module

public import Demonstrandum.Theory.StateRestoration
public import Demonstrandum.Theory.Interaction.Paths

/-!
# The replay of heard values

The laws of the objects of a game with a table that do not depend on how the table is drawn:
paths and the values heard along them, the hearing process after a path, the coins of a block
drawn from one seed, the backward maps along a segment, and the referee's replay.

A replay is written in any monad, so a map of monads moves through it: the replay of a
computation over the oracles of a game, simulated by a world, is the replay whose cells the
world answers. Where the seeds are given at once, a replay reads only the cells of values
heard before each block: the place it reaches after some heard values, before the block that
starts there, reads no cell of those values or of longer ones.

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed : Type}

@[expose] public section

/-- The place that a hearing process reaches after heard values replayed from seeds given at
once: the path and the process there; none where a draw gives nothing or the values are no
path of it. The coins of the block that starts there are not drawn. `before` are the values
heard so far and `rest` the ones to come. -/
def Hearing.reach (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (seeds : List Message → Seed) :
    Hearing Message CoinType Coin Transcript → (before rest : List Message) →
      Option (Path Message CoinType Coin × Hearing Message CoinType Coin Transcript)
  | hearing, _, [] => some ([], hearing)
  | hearing, before, message :: rest =>
    match (settle (m := Id) draw seeds hearing before).run with
    | some (coins, .hear next) =>
      (reach draw seeds (next message) (before ++ [message]) rest).map fun (path, after) =>
        (coins ++ .heard message :: path, after)
    | _ => none

end

public section

/-! ## Paths and the hearing process after them -/

/-- The hearing process after two paths in sequence. -/
theorem Hearing.advance_append [DecidableEq CoinType]
    (hearing : Hearing Message CoinType Coin Transcript)
    (first second : Path Message CoinType Coin) :
    hearing.advance (first ++ second) = (hearing.advance first).bind (·.advance second) := by
  induction first generalizing hearing with
  | nil => rw [List.nil_append, Hearing.advance.eq_1, Option.bind_some]
  | cons step rest holds =>
    cases hearing <;> cases step <;> simp only [List.cons_append, Hearing.advance, Option.bind]
    · exact holds _
    · split
      · exact holds _
      · rfl

/-! ## The coins of a block from one seed -/

/-- The process after the coins of a block stands at no coin. -/
theorem Hearing.atCoin_blockFrom (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    {index : Nat} {hearing : Hearing Message CoinType Coin Transcript} {seed : Seed}
    {coins : Path Message CoinType Coin} {after : Hearing Message CoinType Coin Transcript}
    (drawn : Hearing.blockFrom draw index hearing seed = some (coins, after)) :
    after.atCoin = false := by
  induction hearing generalizing index coins after with
  | done _ | reject | hear _ =>
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at drawn
    rw [← drawn.2]
    rfl
  | coin type next holds =>
    simp only [Hearing.blockFrom] at drawn
    split at drawn
    · exact absurd drawn (by simp)
    · split at drawn
      · exact absurd drawn (by simp)
      · simp only [Option.some.injEq, Prod.mk.injEq] at drawn
        rw [← drawn.2]
        exact holds _ (by assumption)

/-- The coins of a block are a path of the process to the process after them. -/
theorem Hearing.advance_blockFrom [DecidableEq CoinType]
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    {index : Nat} {hearing : Hearing Message CoinType Coin Transcript} {seed : Seed}
    {coins : Path Message CoinType Coin} {after : Hearing Message CoinType Coin Transcript}
    (drawn : Hearing.blockFrom draw index hearing seed = some (coins, after)) :
    hearing.advance coins = some after := by
  induction hearing generalizing index coins after with
  | done _ | reject | hear _ =>
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at drawn
    rw [← drawn.1, ← drawn.2]
    rfl
  | coin type next holds =>
    simp only [Hearing.blockFrom] at drawn
    split at drawn
    · exact absurd drawn (by simp)
    · split at drawn
      · exact absurd drawn (by simp)
      · simp only [Option.some.injEq, Prod.mk.injEq] at drawn
        rw [← drawn.1, ← drawn.2]
        simp only [Hearing.advance, ↓reduceDIte]
        exact holds _ (by assumption)

/-- The coins of a block hear nothing. -/
theorem Hearing.messages_blockFrom (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    {index : Nat} {hearing : Hearing Message CoinType Coin Transcript} {seed : Seed}
    {coins : Path Message CoinType Coin} {after : Hearing Message CoinType Coin Transcript}
    (drawn : Hearing.blockFrom draw index hearing seed = some (coins, after)) :
    Path.messages coins = [] := by
  induction hearing generalizing index coins after with
  | done _ | reject | hear _ =>
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at drawn
    rw [← drawn.1]
    rfl
  | coin type next holds =>
    simp only [Hearing.blockFrom] at drawn
    split at drawn
    · exact absurd drawn (by simp)
    · split at drawn
      · exact absurd drawn (by simp)
      · simp only [Option.some.injEq, Prod.mk.injEq] at drawn
        rw [← drawn.1, Path.messages_coin]
        exact holds _ (by assumption)

/-- The errors inside a block bound the errors after its coins. -/
theorem Hearing.errorsInside_blockFrom (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (keyed : List Message → ENNReal) (heard : List Message) (bound : ENNReal)
    {index : Nat} {hearing : Hearing Message CoinType Coin Transcript} {seed : Seed}
    {coins : Path Message CoinType Coin} {after : Hearing Message CoinType Coin Transcript}
    (inside : hearing.errorsInside keyed heard bound)
    (drawn : Hearing.blockFrom draw index hearing seed = some (coins, after)) :
    after.errorsInside keyed heard bound := by
  induction hearing generalizing index coins after with
  | done _ | reject | hear _ =>
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at drawn
    rw [← drawn.2]
    exact inside
  | coin type next holds =>
    simp only [Hearing.blockFrom] at drawn
    split at drawn
    · exact absurd drawn (by simp)
    · rename_i value _
      split at drawn
      · exact absurd drawn (by simp)
      · simp only [Option.some.injEq, Prod.mk.injEq] at drawn
        rw [← drawn.2]
        exact holds value (inside value) (by assumption)

/-! ## The backward maps along a segment -/

@[simp] theorem Backward.along_nil {Claim Output Witness OutputWitness Candidate : Type}
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (claim : Claim) (before : Path Message CoinType Coin) (candidate : Candidate) :
    back.along claim before [] candidate = some candidate := rfl

/-- A candidate after one step taken back across it. -/
@[simp] theorem Backward.along_singleton {Claim Output Witness OutputWitness Candidate : Type}
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (claim : Claim) (before : Path Message CoinType Coin) (step : Path.Step Message CoinType Coin)
    (candidate : Candidate) :
    back.along claim before [step] candidate = back.step claim before step candidate := rfl

/-- A candidate taken back along two segments in sequence: along the second, then the
first. -/
theorem Backward.along_append {Claim Output Witness OutputWitness Candidate : Type}
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (claim : Claim) (before first second : Path Message CoinType Coin) (candidate : Candidate) :
    back.along claim before (first ++ second) candidate =
      (back.along claim (before ++ first) second candidate).bind
        (back.along claim before first) := by
  induction first generalizing before with
  | nil =>
    simp only [List.nil_append, List.append_nil]
    cases back.along claim before second candidate <;> rfl
  | cons step rest holds =>
    simp only [List.cons_append, Backward.along, holds (before ++ [step]), List.append_assoc,
      List.nil_append, Option.bind_assoc]

/-! ## A replay through a map of monads -/

/-- A map of monads moves through the settling of a block. -/
theorem settle_mmap {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (F : m →ᵐ n) (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) (hearing : Hearing Message CoinType Coin Transcript)
    (before : List Message) :
    F (settle draw cell hearing before) =
      settle draw (fun before => F (cell before)) hearing before := by
  cases hearing <;> simp [settle]

/-- A map of monads moves through a replay: the replay whose cells are the images. -/
theorem replay_mmap {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (F : m →ᵐ n) (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → m Seed) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before rest : List Message) →
    F (replay draw cell hearing before rest) =
      replay draw (fun before => F (cell before)) hearing before rest
  | hearing, before, [] => by
    rw [replay.eq_1, replay.eq_1, MonadHom.mmap_bind, settle_mmap]
    congr 1; funext settled
    rcases settled with _ | ⟨coins, _ | _ | _ | _⟩ <;> simp
  | hearing, before, message :: rest => by
    rw [replay.eq_2, replay.eq_2, MonadHom.mmap_bind, settle_mmap]
    congr 1; funext settled
    rcases settled with _ | ⟨coins, _ | _ | _ | _⟩ <;> simp [replay_mmap F draw cell _ _ rest]

/-- The replay of a computation over oracles, simulated, is the replay whose cells are
simulated. -/
theorem simulateQ_replay {ι : Type} {spec : OracleSpec ι} {r : Type → Type} [Monad r]
    [LawfulMonad r] (impl : QueryImpl spec r)
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (cell : List Message → OracleComp spec Seed)
    (hearing : Hearing Message CoinType Coin Transcript) (before rest : List Message) :
    simulateQ impl (replay draw cell hearing before rest) =
      replay draw (fun before => simulateQ impl (cell before)) hearing before rest :=
  replay_mmap (simulateQ' impl) draw cell hearing before rest

/-- A replay asks its cells through a handler: it is the simulation, under the handler that
gives each cell, of the replay that asks a table of seeds keyed by the values heard before a
block. -/
theorem replay_eq_simulateQ {m : Type → Type} [Monad m] [LawfulMonad m] {Seed : Type}
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)
    (hearing : Hearing Message CoinType Coin Transcript) (before heard : List Message) :
    replay draw cell hearing before heard =
      simulateQ (⟨cell⟩ : QueryImpl (Table (List Message) Seed) m)
        (replay draw (fun before => (liftM ((Table (List Message) Seed).query before) :
          OracleComp (Table (List Message) Seed) Seed)) hearing before heard) := by
  simp [simulateQ_replay]

/-! ## Seeds given at once -/

/-- Settling a block from seeds given at once: the coins drawn from the seed of the values
heard so far at a block, and nothing drawn anywhere else. -/
theorem settle_id (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (seeds : List Message → Seed) (hearing : Hearing Message CoinType Coin Transcript)
    (before : List Message) :
    (settle (m := Id) draw seeds hearing before).run =
      if hearing.atCoin then Hearing.blockFrom draw 0 hearing (seeds before)
      else some ([], hearing) := by
  cases hearing <;> rfl

/-- What a settling from seeds given at once gives: a path of the process to a process at
no coin, which hears nothing. -/
theorem settle_id_spec [DecidableEq CoinType]
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (seeds : List Message → Seed) {hearing : Hearing Message CoinType Coin Transcript}
    {before : List Message} {coins : Path Message CoinType Coin}
    {after : Hearing Message CoinType Coin Transcript}
    (settled : (settle (m := Id) draw seeds hearing before).run = some (coins, after)) :
    hearing.advance coins = some after ∧ Path.messages coins = [] ∧ after.atCoin = false := by
  rw [settle_id] at settled
  split at settled
  · exact ⟨Hearing.advance_blockFrom draw settled, Hearing.messages_blockFrom draw settled,
      Hearing.atCoin_blockFrom draw settled⟩
  · rename_i notCoin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj settled)
    exact ⟨Hearing.advance.eq_1 _, rfl, by simpa using notCoin⟩

/-- The place reached after heard values is the process after a path that hears them. -/
theorem Hearing.reach_spec [DecidableEq CoinType]
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (seeds : List Message → Seed) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before rest : List Message) →
    {path : Path Message CoinType Coin} → {reached : Hearing Message CoinType Coin Transcript} →
    Hearing.reach draw seeds hearing before rest = some (path, reached) →
    hearing.advance path = some reached ∧ Path.messages path = rest
  | hearing, before, [], path, reached, found => by
    simp only [Hearing.reach, Option.some.injEq, Prod.mk.injEq] at found
    rw [← found.1, ← found.2]
    exact ⟨Hearing.advance.eq_1 _, rfl⟩
  | hearing, before, message :: rest, path, reached, found => by
    simp only [Hearing.reach] at found
    split at found
    · rename_i coins next settled
      cases inner : Hearing.reach draw seeds (next message) (before ++ [message]) rest with
      | none => simp [inner] at found
      | some tail =>
        obtain ⟨tailPath, tailReached⟩ := tail
        simp only [inner, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
        rw [← found.1, ← found.2]
        obtain ⟨advanced, heard⟩ :=
          Hearing.reach_spec draw seeds (next message) (before ++ [message]) rest inner
        obtain ⟨settledAdvance, settledHeard, _⟩ := settle_id_spec draw seeds settled
        refine ⟨?_, by simp [settledHeard, heard]⟩
        rw [Hearing.advance_append, settledAdvance]
        exact advanced
    · exact absurd found (by simp)

/-- The place reached after one more heard value: the block at the place before it settled,
and the value heard. -/
theorem Hearing.reach_concat (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (seeds : List Message → Seed) (message : Message) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before heard : List Message) →
    Hearing.reach draw seeds hearing before (heard ++ [message]) =
      (Hearing.reach draw seeds hearing before heard).bind fun (path, reached) =>
        match (settle (m := Id) draw seeds reached (before ++ heard)).run with
        | some (coins, .hear next) => some (path ++ coins ++ [.heard message], next message)
        | _ => none
  | hearing, before, [] => by
    simp only [List.nil_append, Hearing.reach, Option.bind_some, List.append_nil, List.nil_append]
    split <;> simp_all
  | hearing, before, first :: heard => by
    simp only [List.cons_append, Hearing.reach]
    split
    · rename_i coins next _
      rw [Hearing.reach_concat draw seeds message (next first) (before ++ [first]) heard]
      cases Hearing.reach draw seeds (next first) (before ++ [first]) heard with
      | none => rfl
      | some tail =>
        simp only [Option.bind_some, Option.map_some, List.append_assoc, List.singleton_append]
        split <;> simp_all
    · rfl

/-- The place reached after heard values reads only the seeds of values heard before each
block: of lists shorter than all the values. -/
theorem Hearing.reach_congr (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    {seeds other : List Message → Seed} :
    (hearing : Hearing Message CoinType Coin Transcript) → (before rest : List Message) →
    (∀ heard : List Message, heard.length < before.length + rest.length →
      seeds heard = other heard) →
    Hearing.reach draw seeds hearing before rest = Hearing.reach draw other hearing before rest
  | _, _, [], _ => rfl
  | hearing, before, message :: rest, agree => by
    have here : (settle (m := Id) draw seeds hearing before).run =
        (settle (m := Id) draw other hearing before).run := by
      rw [settle_id, settle_id, agree before (by simp)]
    simp only [Hearing.reach, here]
    split
    · rename_i next _
      rw [Hearing.reach_congr draw (next message) (before ++ [message]) rest fun heard shorter =>
        agree heard (by
          simp only [List.length_append, List.length_cons, List.length_nil] at shorter ⊢; omega)]
    · rfl

/-- The replay of heard values from seeds given at once: the place reached after them, and
the block that starts there, which has to end the process. -/
theorem replay_id (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (seeds : List Message → Seed) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before rest : List Message) →
    (replay (m := Id) draw seeds hearing before rest).run =
      (Hearing.reach draw seeds hearing before rest).bind fun (path, reached) =>
        match (settle (m := Id) draw seeds reached (before ++ rest)).run with
        | some (coins, .done transcript) => some (path ++ coins, transcript)
        | _ => none
  | hearing, before, [] => by
    rw [replay.eq_1, Id.run_bind]
    simp only [Hearing.reach, Option.bind_some, List.append_nil, List.nil_append]
    generalize (settle (m := Id) draw seeds hearing before).run = settled
    rcases settled with _ | ⟨coins, _ | _ | _ | _⟩ <;> rfl
  | hearing, before, message :: rest => by
    rw [replay.eq_2, Id.run_bind]
    simp only [Hearing.reach]
    generalize (settle (m := Id) draw seeds hearing before).run = settled
    rcases settled with _ | ⟨coins, _ | _ | next | _⟩
    · rfl
    · rfl
    · rfl
    · simp only [Id.run_bind, Id.run_pure,
        replay_id draw seeds (next message) (before ++ [message]) rest]
      cases Hearing.reach draw seeds (next message) (before ++ [message]) rest with
      | none => rfl
      | some tail =>
        obtain ⟨tailPath, reached⟩ := tail
        simp only [Option.bind_some, Option.map_some, List.append_assoc, List.singleton_append]
        generalize (settle (m := Id) draw seeds reached (before ++ message :: rest)).run = last
        rcases last with _ | ⟨_, _ | _ | _ | _⟩ <;> rfl
    · rfl

end

end Demonstrandum
