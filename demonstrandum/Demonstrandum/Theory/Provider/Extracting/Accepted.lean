module

public import Demonstrandum.Theory.Provider.Extracting.Players

/-!
# The walk of a game with a table, and events after a computation over a state

The walk to the end of a hearing in a world that keeps another state beside the table of a game is
the walk over the table alone (`splitAtEnd_tableWorld`). An event after a computation over a state
is compared with an event after the computation and a continuation by one comparison at each value
and state that the computation may give (`prEvent_run'_bind_le`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

section Route

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]

section Accepted

omit [DecidableEq Label] [DecidableEq Plain] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)] in
/-- The walk of a game with a table, whose world keeps another state beside the table, is the
walk over the table alone, and keeps the other state. -/
theorem splitAtEnd_tableWorld {Message Transcript Seed κ σ : Type} [DecidableEq Message]
    [SampleableType Seed] {others : OracleSpec.{0, 0} κ}
    (world : QueryImpl others (StateT σ ProbComp))
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (claim : Claim)
    (hearing : Hearing Message CoinType Coin Transcript) (before heard : List Message)
    (state : σ) (cache : (Cells Claim Message Seed).QueryCache) :
    (splitAtEnd draw (fun before => tableWorld world (fun _ (state : σ) => state)
        (.inr (claim, before))) hearing before heard).run (state, cache) =
      (fun result => (result.1, (state, result.2))) <$>
        (splitAtEnd draw (fun before => (Cells Claim Message Seed).randomOracle (claim, before))
          hearing before heard).run cache := by
  let beside : {α : Type} → StateT (Cells Claim Message Seed).QueryCache ProbComp α →
      StateT (σ × (Cells Claim Message Seed).QueryCache) ProbComp α := fun computation =>
    StateT.mk fun state => (fun result => (result.1, (state.1, result.2))) <$>
      computation.run state.2
  have cells : (fun before => tableWorld world (fun _ (state : σ) => state)
      (.inr (claim, before))) = fun before =>
        beside ((Cells Claim Message Seed).randomOracle (claim, before)) := by
    funext before
    refine StateT.ext fun state => ?_
    simp [tableWorld, beside]
  rw [cells, splitAtEnd_of_monad_map (m := StateT (Cells Claim Message Seed).QueryCache ProbComp)
    (n := StateT (σ × (Cells Claim Message Seed).QueryCache) ProbComp) beside ?_ ?_ draw
    (fun before => (Cells Claim Message Seed).randomOracle (claim, before))]
  · simp [beside]
  · intro α value
    refine StateT.ext fun state => ?_
    simp [beside]
  · intro α β first rest
    refine StateT.ext fun state => ?_
    simp [beside]

omit [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)] in
/-- An event after a computation over a state is compared with an event after the computation
and a continuation over the state by one comparison at each value and state that the
computation may give. -/
theorem prEvent_run'_bind_le {σ α : Type} (computation : StateT σ ProbComp α) (state : σ)
    (first : α → ProbComp Bool) (second : α → StateT σ ProbComp Bool)
    (compared : ∀ result ∈ support (computation.run state),
      Pr{let outcome ← first result.1}[outcome = true] ≤
        Pr{let outcome ← (second result.1).run' result.2}[outcome = true]) :
    Pr{let outcome ← computation.run' state >>= first}[outcome = true] ≤
      Pr{let outcome ← (computation >>= second).run' state}[outcome = true] := by
  have left : computation.run' state >>= first =
      computation.run state >>= fun result => first result.1 := by
    simp [StateT.run'_eq]
  have right : (computation >>= second).run' state =
      computation.run state >>= fun result => (second result.1).run' result.2 := by
    simp [StateT.run'_eq]
  rw [left, right]
  exact prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ compared

end Accepted

end Route

end

end Demonstrandum
