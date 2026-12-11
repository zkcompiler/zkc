module

public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Instantiate

/-!
# A natural that code gives, written in scope

Code gives a natural to an operation, a function, a call, a package and the bound of a loop,
and the interpreter evaluates it strictly. Where the check found it written in scope, the
run stops where it has no value, which is no fault, and its value is that of the total
evaluation, which is what a written type is evaluated with.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-- The strict value of a natural that is written in scope: where it has none the run stops,
and where it has one it is the value of the total evaluation. -/
theorem strict_of_wellScoped (naturals indices : List Nat) (value : NatExpr)
    (within : value.wellScoped naturals.length indices.length = true) :
    (∀ which, strict naturals indices value = .error which → which = .stop) ∧
    ∀ size, strict naturals indices value = .ok size → size = value.eval naturals indices := by
  unfold strict
  cases found : value.eval? naturals indices with
  | none => simp [within]
  | some size =>
    refine ⟨fun which ends => by simp at ends, fun given gives => ?_⟩
    simp only [Except.ok.injEq] at gives
    rw [← gives]
    exact (NatExpr.eval_of_eval? naturals indices value size found).symm

/-- The strict values of naturals that are written in scope: where one has none the run stops,
and where all have one they are the values of the total evaluation. -/
theorem mapM_strict_of_wellScoped (naturals indices : List Nat) :
    (values : List NatExpr) → values.all (·.wellScoped naturals.length indices.length) = true →
    (∀ which, values.mapM (strict naturals indices) = .error which → which = .stop) ∧
    ∀ sizes, values.mapM (strict naturals indices) = .ok sizes →
      sizes = values.map (·.eval naturals indices)
  | [], _ => by simp [pure, Except.pure]
  | value :: rest, within => by
    simp only [List.all_cons, Bool.and_eq_true] at within
    obtain ⟨firstStops, firstValue⟩ := strict_of_wellScoped naturals indices value within.1
    obtain ⟨restStops, restValues⟩ := mapM_strict_of_wellScoped naturals indices rest within.2
    rw [List.mapM_cons]
    cases first : strict naturals indices value with
    | error which =>
      simp only [bind, Except.bind]
      exact ⟨fun found ends => (Except.error.inj ends) ▸ firstStops _ first,
        fun _ gives => nomatch gives⟩
    | ok size =>
      cases others : rest.mapM (strict naturals indices) with
      | error which =>
        simp only [bind, Except.bind]
        exact ⟨fun found ends => (Except.error.inj ends) ▸ restStops _ others,
          fun _ gives => nomatch gives⟩
      | ok sizes =>
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
        refine ⟨fun _ ends => (nomatch ends), fun found gives => ?_⟩
        rw [← gives, firstValue size first, restValues sizes others, List.map_cons]

end

end Demonstrandum
