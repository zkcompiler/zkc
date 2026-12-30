module

public import Demonstrandum.Probability
import VCVio.EvalDist.Monad.Disagreement.Measure

/-!
# Bounds of chances

The chance of an event after a first computation is at most the chance that the first result is
bad and a bound on the event after every first result that is not bad
(`prEvent_bind_le_add`): the union bound that adds the errors of two parts in sequence. Where after
each value of a draw one event is within another beside an event that reads no value, it is so after
the draw (`prEvent_bind_le_add_const`), and the same is said of booleans returned
(`prEvent_pure_le_add`) and read from a draw (`prEvent_map_le_pure_add_map`).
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

/-- A bound on the event after each value of a draw, by an event after the value and an event
of a computation that reads no value, bounds the event after the draw. -/
theorem prEvent_bind_le_add_const {α : Type} (computation : ProbComp α)
    (first second : α → ProbComp Bool) (third : ProbComp Bool)
    (pointwise : ∀ value ∈ support computation,
      Pr{let outcome ← first value}[outcome = true] ≤
        Pr{let outcome ← second value}[outcome = true] + Pr{let outcome ← third}[outcome = true]) :
    Pr{let outcome ← computation >>= first}[outcome = true] ≤
      Pr{let outcome ← computation >>= second}[outcome = true] +
        Pr{let outcome ← third}[outcome = true] := by
  have bound := prEvent_bind_le_add_of_forall_le_of_support computation first second
    (fun _ => third) (· = true) (· = true) (· = true) pointwise
  rwa [map_bind (f := (· = true)) (x := computation) (g := fun _ => third),
    OracleComp.prEvent_bind_const]
    at bound

/-- Three returned booleans: where the first holds, the second or the third does. -/
theorem prEvent_pure_le_add {first second third : Bool}
    (implied : first = true → second = true ∨ third = true) :
    Pr{let outcome ← (pure first : ProbComp Bool)}[outcome = true] ≤
      Pr{let outcome ← (pure second : ProbComp Bool)}[outcome = true] +
        Pr{let outcome ← (pure third : ProbComp Bool)}[outcome = true] := by
  rw [prEvent_pure, prEvent_pure, prEvent_pure]
  cases first <;> cases second <;> cases third <;> simp_all

/-- A returned `false` says yes with no probability. -/
theorem prEvent_pure_false_le (bound : ENNReal) :
    Pr{let outcome ← (pure false : ProbComp Bool)}[outcome = true] ≤ bound := by
  rw [prEvent_pure]
  simp

/-- A draw, and two booleans read from it with a third returned: where the first holds, the
returned one or the third does. -/
theorem prEvent_map_le_pure_add_map {α : Type} (computation : ProbComp α)
    (first third : α → Bool) (second : Bool)
    (implied : ∀ value ∈ support computation,
      first value = true → second = true ∨ third value = true) :
    Pr{let value ← computation}[first value = true] ≤
      Pr{let outcome ← (pure second : ProbComp Bool)}[outcome = true] +
        Pr{let value ← computation}[third value = true] := by
  rw [add_comm]
  have bound := prEvent_bind_le_add_const computation (fun value => pure (first value))
    (fun value => pure (third value)) (pure second) fun value member =>
      prEvent_pure_le_add fun holds => (implied value member holds).symm
  simp only [bind_pure_comp, Functor.map_map] at bound
  exact bound

end

end Demonstrandum
