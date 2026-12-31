module

public import Demonstrandum.Game
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# Draws beside other oracles

A player of a game draws coins of its own beside the oracles that the game answers. A computation of
draws alone, lifted beside those oracles, asks none of them (`isQueryBoundP_liftComp_left`), and
under a world that passes draws on it is the draws, with the state of the world as it was
(`run_simulateQ_liftComp`).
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
  refine QueryImpl.Stateful.simulateQ_liftComp_run_of_query world (fun asked state => ?_)
    computation state
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply world ⟨fun n => world (.inl n)⟩ fun _ => rfl,
    simulateQ_spec_query]
  exact passes asked state

/-- A computation of draws lifted beside other oracles asks none of them. -/
theorem isQueryBoundP_liftComp_left {κ : Type} {others : OracleSpec.{0, 0} κ} {α : Type}
    (counted : ℕ ⊕ κ → Prop) [DecidablePred counted] (free : ∀ n, ¬ counted (.inl n))
    (computation : ProbComp α) :
    IsQueryBoundP (liftComp computation (unifSpec + others)) counted 0 :=
  isQueryBoundP_simulateQ_zero computation fun n =>
    (isQueryBoundP_query_iff counted (.inl n) 0).2 fun counts => absurd counts (free n)

end

end Demonstrandum
