module

public import Demonstrandum.Probability
public import Demonstrandum.Semantics.Readings

/-!
# The two readings in distribution

The observations under which the law of the two readings is used: the distribution of a
computation over a signature that has one, and, for a world of a game, the distribution of
what a computation over the world's state returns, from every state.
-/

namespace Demonstrandum

open OracleSpec OracleComp
open Quod.Datum (Exit)

@[expose] public section

/-- A computation over a signature whose answers have a distribution, seen by its
distribution. -/
def Observation.distribution {κ : Type} (out : OracleSpec.{0, 0} κ) [out.UniformAnswerMeasure] :
    Observation (OracleComp out) where
  same first second := first =ᵈ second
  refl _ := EvalDistEq.refl _
  symm same := same.symm
  trans first second := first.trans second
  bind_right computation _ _ same := EvalDistEq.bind_right computation same
  discard computation value := by
    have constant := OracleComp.EvalDistEq.map_const computation value
    rw [map_eq_bind_pure_comp] at constant
    exact constant

/-- A computation over a state, seen by the distribution of what it returns, from every
state. This is the observation of a game: the world's state is not part of an outcome. -/
def Observation.outputs (State : Type) : Observation (StateT State ProbComp) where
  same first second := ∀ state, Prod.fst <$> first.run state =ᵈ Prod.fst <$> second.run state
  refl _ _ := EvalDistEq.refl _
  symm same state := (same state).symm
  trans first second state := (first state).trans (second state)
  bind_right computation _ _ same state := by
    simp only [StateT.run_bind, map_bind]
    exact EvalDistEq.bind_right _ fun outcome => same outcome.1 outcome.2
  discard computation value state := by
    simp only [StateT.run_bind, map_bind, StateT.run_pure, map_pure]
    have constant := OracleComp.EvalDistEq.map_const (computation.run state) value
    rw [map_eq_bind_pure_comp] at constant
    exact constant

end

public section

/-- Under a world, from every state of it, the strict run returns a value exactly as often as
the total run returns it with the verdict true. -/
theorem prEvent_strict_eq_total {ι : Type} {base : OracleSpec.{0, 0} ι} {State α : Type}
    (world : QueryImpl base (StateT State ProbComp)) (body : OracleComp (base + control) α)
    (state : State) (value : α) :
    Pr{let outcome ←
          Prod.fst <$> (Except.toOption <$> (simulateQ (strictWith world) body).run).run state}[
        outcome = some value] =
      Pr{let outcome ←
          Prod.fst <$>
            (accepted <$> ((simulateQ (totalWith world) body).run true).run).run state}[
        outcome = some value] :=
  (strict_accepts_as_total world (Observation.outputs State) body state).prEvent_eq _

end

end Demonstrandum
