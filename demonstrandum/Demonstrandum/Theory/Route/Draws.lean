module

public import Demonstrandum.Game
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# Draws beside other oracles

A player of a game draws coins of its own beside the oracles that the game answers. A computation of
draws alone, lifted beside those oracles, asks none of them (`isQueryBoundP_liftComp_left`), and
under a world that passes draws on it is the draws, with the state of the world as it was
(`run_simulateQ_liftComp`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

/-- Draws lifted beside other oracles, under a world that passes draws on, are the draws and
keep the world's state. -/
theorem run_simulateQ_liftComp {κ ρ : Type} {others : OracleSpec.{0, 0} κ}
    (world : QueryImpl (unifSpec + others) (StateT ρ ProbComp))
    (passes : ∀ (asked : ℕ) (state : ρ), (world (.inl asked)).run state =
      (fun value => (value, state)) <$> (liftM (unifSpec.query asked) : ProbComp (Fin (asked + 1))))
    {α : Type} (computation : ProbComp α) (state : ρ) :
    (simulateQ world (liftComp computation (unifSpec + others))).run state =
      (fun value => (value, state)) <$> computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp
  | query_bind asked continuation same =>
    rw [liftComp_bind, liftComp_query]
    change (simulateQ world (liftM ((unifSpec + others).query (Sum.inl asked)) >>=
      fun value => liftComp (continuation value) (unifSpec + others))).run state = _
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, passes, bind_map_left,
      same, map_bind]

/-- A computation of draws lifted beside other oracles asks none of them. -/
theorem isQueryBoundP_liftComp_left {κ : Type} {others : OracleSpec.{0, 0} κ} {α : Type}
    (counted : ℕ ⊕ κ → Prop) [DecidablePred counted] (free : ∀ n, ¬ counted (.inl n))
    (computation : ProbComp α) :
    IsQueryBoundP (liftComp computation (unifSpec + others)) counted 0 := by
  induction computation using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t mx ih =>
      rw [liftComp_bind, liftComp_query]
      change IsQueryBoundP (liftM ((unifSpec + others).query (Sum.inl t)) >>=
        fun u ↦ liftComp (mx u) (unifSpec + others)) counted 0
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (free t), fun u ↦ by simpa [free t] using ih u⟩

end

end Demonstrandum
