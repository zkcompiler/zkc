module

public import Demonstrandum.Theory.Provider.Route
public import Demonstrandum.Theory.Line.Route
public import Demonstrandum.Theory.Commitment.Referee
public import Demonstrandum.Theory.Commitment.Players

/-!
# The world of a commitment package with its trace forgotten

The worlds of a commitment package, with what the hash logged and noted forgotten, are the worlds of
the primitive (`CommitmentPackage.logged_run_forget`, `CommitmentPackage.committedWorld_forget`).

The replay of a process that hears, one value at a time, is `replay_hear_nil` and
`replay_hear_cons`. A computation lifted beside the cells of a table asks a class of the oracles
beside them as often as it did (`IsQueryBoundP.liftComp_cells`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

section Logged

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Label : Type} {Com : Label → Type}

/-- The logged world of a primitive, with what it logged and noted forgotten, is the world. -/
theorem CommitmentPackage.logged_run_forget (world : QueryImpl prim (StateT τ ProbComp))
    {α : Type} (computation : OracleComp prim α)
    (trace : CommitmentPackage.Trace τ prim Label Com) :
    Prod.map id (fun trace : CommitmentPackage.Trace τ prim Label Com => trace.1) <$>
        (simulateQ (CommitmentPackage.logged world) computation).run trace =
      (simulateQ world computation).run trace.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ _ (fun asked trace => by
    obtain ⟨state, log, seen⟩ := trace
    simp [CommitmentPackage.logged]) computation trace

end Logged

section Committed

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label : Type} {Com : Label → Type}
  {Claim : Type} [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)]

/-- A step of the world of the package's committed game, with what the hash logged and noted
forgotten, is the step of the world of the committed game beside the primitive. -/
theorem CommitmentPackage.committedWorld_forget {Seed : Type} [SampleableType Seed]
    (world : QueryImpl prim (StateT τ ProbComp)) (messages : Nat)
    (asked : ((ℕ ⊕ ι) ⊕ (Claim × List (Heard Plain Label Com))))
    (state : CommitmentPackage.Trace τ prim Label Com ×
      (Cells Claim (Heard Plain Label Com) Seed).QueryCache) :
    Prod.map id (fun state : CommitmentPackage.Trace τ prim Label Com ×
        (Cells Claim (Heard Plain Label Com) Seed).QueryCache => (state.1.1, state.2)) <$>
        (tableWorld (drawsAnd (CommitmentPackage.logged world)) (CommitmentPackage.notes messages)
          asked).run state =
      (tableWorld (drawsAnd world) (fun _ state => state) asked).run (state.1.1, state.2) := by
  obtain ⟨⟨state, log, seen⟩, table⟩ := state
  rcases asked with (asked | asked) | key
  · simp [tableWorld, drawsAnd]
  · simp [tableWorld, drawsAnd, CommitmentPackage.logged]
  · simp [tableWorld, CommitmentPackage.notes]

end Committed

section Openings

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed : Type}
  {m : Type → Type} [Monad m] [LawfulMonad m]
  (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)

/-- A process that hears, replayed on no more values, gives nothing. -/
theorem replay_hear_nil (next : Message → Hearing Message CoinType Coin Transcript)
    (before : List Message) :
    replay draw cell (.hear next) before [] = pure none := by
  simp [replay, settle]

/-- A process that hears, replayed on a value and more, is the process after the value replayed
on the rest, with the value heard first. -/
theorem replay_hear_cons (next : Message → Hearing Message CoinType Coin Transcript)
    (before : List Message) (message : Message) (rest : List Message) :
    replay draw cell (.hear next) before (message :: rest) =
      Option.map (fun found => (.heard message :: found.1, found.2)) <$>
        replay draw cell (next message) (before ++ [message]) rest := by
  simp only [replay, settle, pure_bind, List.nil_append, map_eq_bind_pure_comp]
  rfl

end Openings

section Cells

variable {κ σ K Seed : Type} {others : OracleSpec.{0, 0} κ} [SampleableType Seed] [DecidableEq K]

omit [SampleableType Seed] [DecidableEq K] in
/-- A computation lifted beside cells asks a class of the oracles beside them as often as it
did a class that agrees with it on the computation's oracles. -/
theorem IsQueryBoundP.liftComp_cells {α : Type} {computation : OracleComp others α}
    {counted : κ → Bool} (lifted : κ ⊕ K → Bool)
    (agrees : ∀ index, lifted (.inl index) = counted index)
    {count : Nat} (held : computation.IsQueryBoundP (fun index => counted index = true) count) :
    (liftComp computation (others + Table K Seed)).IsQueryBoundP
      (fun index => lifted index = true) count := by
  induction computation using OracleComp.inductionOn generalizing count with
  | pure value => simp
  | query_bind asked continuation same =>
    rw [isQueryBoundP_query_bind_iff] at held
    rw [liftComp_bind, liftComp_query]
    change IsQueryBoundP (liftM ((others + Table K Seed).query (.inl asked)) >>=
      fun value => liftComp (continuation value) (others + Table K Seed)) _ count
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨by simpa [agrees] using held.1, fun value => ?_⟩
    have next := same value (held.2 value)
    rcases hit : counted asked <;> simpa [hit, agrees] using next

end Cells

end

end Demonstrandum
