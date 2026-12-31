module

public import Demonstrandum.Probability

/-!
# Bounds of chances

Where after each value of a draw one event is within another beside an event that reads no value,
it is so after the draw (`prEvent_bind_le_add_const`), and the same is said of booleans returned
(`prEvent_pure_le_add`) and read from a draw (`prEvent_map_le_pure_add_map`).
-/

namespace Demonstrandum

open OracleSpec OracleComp

public section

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
  simpa using prEvent_bind_le_add_of_forall_le_of_support computation first second
    (fun _ => third) (· = true) (· = true) (· = true) pointwise

/-- Three returned booleans: where the first holds, the second or the third does. -/
theorem prEvent_pure_le_add {first second third : Bool}
    (implied : first = true → second = true ∨ third = true) :
    Pr{let outcome ← (pure first : ProbComp Bool)}[outcome = true] ≤
      Pr{let outcome ← (pure second : ProbComp Bool)}[outcome = true] +
        Pr{let outcome ← (pure third : ProbComp Bool)}[outcome = true] := by
  cases first <;> cases second <;> cases third <;> simp_all

/-- A returned `false` says yes with no probability. -/
theorem prEvent_pure_false_le (bound : ENNReal) :
    Pr{let outcome ← (pure false : ProbComp Bool)}[outcome = true] ≤ bound := by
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
  simpa [add_comm] using prEvent_bind_le_add_const computation (fun value => pure (first value))
    (fun value => pure (third value)) (pure second) fun value member =>
      prEvent_pure_le_add fun holds => (implied value member holds).symm

end

end Demonstrandum
