module

public import Demonstrandum.Probability
import VCVio.EvalDist.Monad.Disagreement.Measure

/-!
# Bounds of chances

The chance of an event after a first computation is at most the chance that the first result is
bad and a bound on the event after every first result that is not bad
(`prEvent_bind_le_add`): the union bound that adds the errors of two parts in sequence.
-/

namespace Demonstrandum

open OracleSpec OracleComp

public section

/-- The chance of an event after a bind is at most the chance of a bad first result and a
bound on the event after every first result that is not bad. -/
theorem prEvent_bind_le_add {α β : Type} (first : ProbComp α) (after : α → ProbComp β)
    (bad : α → Prop) (event : β → Prop) {before later : ENNReal}
    (badly : Pr{let value ← first}[bad value] ≤ before)
    (then_ : ∀ value ∈ support first, ¬ bad value → Pr{let result ← after value}[event result] ≤
      later) :
    Pr{let result ← first >>= after}[event result] ≤ before + later := by
  classical
  refine (prEvent_bind_le_sum_add_of_support first after event
    (fun (_ : Unit) value => pure (bad value)) later fun value inside => ?_).trans ?_
  · by_cases isBad : bad value
    · simp only [Finset.univ_unique, Finset.sum_singleton, prEvent_pure_prop, isBad, ite_true]
      exact (prEvent_le_one _).trans le_self_add
    · simp only [Finset.univ_unique, Finset.sum_singleton, prEvent_pure_prop, isBad, ite_false,
        zero_add]
      exact then_ value inside isBad
  · simp only [Finset.univ_unique, Finset.sum_singleton, bind_pure_comp]
    exact add_le_add badly le_rfl

end

end Demonstrandum
